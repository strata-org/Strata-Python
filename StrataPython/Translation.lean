/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataLaurel.Implementation.LaurelAST
public import StrataPython.PythonDialect
public import StrataPython.Resolution
import StrataDDM.Util.SourceRange

/-!
# Pass 2: Translation

Structural recursion over the resolved Python AST. Pattern matches on
NodeInfo and emits Laurel constructs. Never constructs Laurel.Identifier
from strings — only forwards what Resolution provided.

Input:  ResolvedPythonProgram
Output: Laurel.LaurelProgram
-/

namespace StrataPython.Translation

open Strata (Uri FileRange)
open Strata.Laurel
open StrataDDM
open StrataPython
open StrataPython.Resolution

public section

-- ═══════════════════════════════════════════════════════════════════════════════
-- Error
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Errors that can occur during translation. -/
inductive TransError where
  /-- A Python construct with no Laurel equivalent. -/
  | unsupportedConstruct (msg : String)
  /-- A bug in the translator (should never occur on well-resolved input). -/
  | internalError (msg : String)
  /-- An error in the user's Python code detected during translation. -/
  | userError (range : SourceRange) (msg : String)
  deriving Repr

instance : ToString TransError where
  toString
    | .unsupportedConstruct msg => s!"Translation: unsupported construct: {msg}"
    | .internalError msg => s!"Translation: internal error: {msg}"
    | .userError _range msg => s!"User code error: {msg}"

-- ═══════════════════════════════════════════════════════════════════════════════
-- Monad (State for fresh counter + loop labels)
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Emitted Laurel target for one lexically nested Python declaration. -/
structure NestedFunctionTarget where
  pythonName : String
  definitionRange : SourceRange
  callee : Identifier
  /-- Read-only value captures, in declaration order: each call site appends
      these variables (by name, read at call time — Python's late binding) after
      the arguments `matchArgs` produced for the user-declared parameters. -/
  captureArgs : List Identifier := []

/-- Mutable state threaded through translation: fresh name counter, source file path,
    and a stack of loop break/continue labels for translating `break`/`continue`. -/
structure TransState where
  /-- Counter for generating unique temporary names. -/
  freshCounter : Nat := 0
  /-- Path of the source file being translated (used for metadata). -/
  filePath : System.FilePath := ""
  /-- Stack of (break_label, continue_label) pairs for enclosing loops. -/
  loopLabels : List (Identifier × Identifier) := []
  /-- Module-level assignment type-aliases (`MyInt = int`), consulted by
      `pythonTypeToHighType` so annotations referring to an alias resolve to the
      aliased type rather than a phantom composite. Set once in `translateModule`. -/
  typeAliases : Std.HashMap String HighType := {}
  /-- Nested-function declarations, innermost lexical scope first. Calls are
      matched by declaration identity; names are retained only for rejecting
      ambiguous pre-definition calls and unsupported function-value uses. -/
  nestedFunctionTargets : List (List NestedFunctionTarget) := []
  /-- Names bound in the procedure currently being translated (inputs + locals),
      innermost first. -/
  scopeBindings : List (List String) := []
  /-- Value-capture input names of the procedure currently being translated,
      innermost first (parallel to `scopeBindings`). Consulted by
      `requireCapturesInScope`, whose docstring states the forwarding rule. -/
  captureInputNames : List (List String) := []
  /-- Procedures lifted while recursively translating function bodies. -/
  liftedProcedures : List Procedure := []
  deriving Inhabited

abbrev BaseM := StateT TransState (Except TransError)

/-- Writer monad for translation. Produces a value plus a list of emitted Laurel statements.
    Allows expressions that need prefix statements (e.g., `classNew` emits `New` + `__init__`)
    to `tell` those statements and return just the expression value. -/
structure TransM (α : Type) where
  /-- Run the writer, producing the value and accumulated statement list. -/
  run : BaseM (α × List StmtExprMd)

instance : Monad TransM where
  pure a := ⟨pure (a, [])⟩
  bind ma f := ⟨do
    let (a, w1) ← ma.run
    let (b, w2) ← (f a).run
    pure (b, w1 ++ w2)⟩

instance [Nonempty α] : Nonempty (TransM α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨pure a⟩

private instance : Nonempty Procedure := ⟨{
  name := default, inputs := [], outputs := [], preconditions := [],
  decreases := none, body := .External }⟩

instance : MonadLift BaseM TransM where
  monadLift ma := ⟨do let a ← ma; pure (a, [])⟩

instance : MonadExceptOf TransError TransM where
  throw e := ⟨throw e⟩
  tryCatch ma f := ⟨tryCatch ma.run (fun e => (f e).run)⟩

def tell (stmts : List StmtExprMd) : TransM Unit := ⟨pure ((), stmts)⟩

def listen (ma : TransM α) : TransM (α × List StmtExprMd) := ⟨do
  let (a, stmts) ← ma.run
  pure ((a, stmts), stmts)⟩

def pass (ma : TransM (α × (List StmtExprMd → List StmtExprMd))) : TransM α := ⟨do
  let ((a, f), stmts) ← ma.run
  pure (a, f stmts)⟩

def collect (ma : TransM α) : TransM (α × List StmtExprMd) :=
  liftM (α := α × List StmtExprMd) ma.run

-- ═══════════════════════════════════════════════════════════════════════════════
-- Smart Constructors
-- ═══════════════════════════════════════════════════════════════════════════════

private def sourceRangeToMd (filePath : System.FilePath) (sr : SourceRange) : FileRange :=
  { file := .file filePath.toString, range := sr }

def mkExpr (sr : SourceRange) (expr : StmtExpr) : TransM StmtExprMd := do
  pure { val := expr, source := sourceRangeToMd (← get).filePath sr }

private def defaultMd : FileRange := .unknown
def mkExprDefault (expr : StmtExpr) : StmtExprMd := { val := expr, source := defaultMd }
def mkTypeDefault (ty : HighType) : HighTypeMd := { val := ty, source := defaultMd }

/-- Default-source local-variable declaration (see `mkLocalDecl`). -/
def mkLocalDeclDefault (id : Identifier) (ty : HighTypeMd) (init : Option StmtExprMd) : StmtExprMd :=
  match init with
  | some v => mkExprDefault (.Assign [{ val := .Declare { name := id, type := ty }, source := defaultMd }] v)
  | none => mkExprDefault (.Var (.Declare { name := id, type := ty }))

/-- Wrap a `Variable` as a `.Var` statement-expression with source location. -/
def mkVar (sr : SourceRange) (v : Variable) : TransM StmtExprMd := mkExpr sr (.Var v)

/-- Extract the `Variable` from a `.Var` statement-expression (assignment targets are
    always translated to `.Var` nodes). Preserves the source location. -/
def toVarTarget (e : StmtExprMd) : VariableMd :=
  match e.val with
  | .Var v => { val := v, source := e.source }
  | _ => { val := .Local default, source := e.source }

/-- Build a local-variable declaration. With an initializer this lowers to an
    `Assign` to a `Declare` target (the canonical "declare + initialize" form
    consumed by `LaurelToCoreSchemaPass`); without one it is a bare `Var (Declare …)`. -/
def mkLocalDecl (sr : SourceRange) (id : Identifier) (ty : HighTypeMd)
    (init : Option StmtExprMd) : TransM StmtExprMd := do
  match init with
  | some v => do
    let target : VariableMd := { val := .Declare { name := id, type := ty }, source := sourceRangeToMd (← get).filePath sr }
    mkExpr sr (.Assign [target] v)
  | none => mkExpr sr (.Var (.Declare { name := id, type := ty }))

def freshId (pfx : String) : TransM Identifier := do
  let s ← get; set { s with freshCounter := s.freshCounter + 1 }
  pure { text := s!"{pfx}_{s.freshCounter}", uniqueId := none }

private def nestedFunctionTarget? (sig : FuncSig) : TransM (Option NestedFunctionTarget) := do
  match sig.definitionRange with
  | some definitionRange =>
    pure ((← get).nestedFunctionTargets.findSome? fun scope =>
      scope.find? fun target =>
        target.pythonName == sig.laurelName.text && target.definitionRange == definitionRange)
  | none => pure none

private def nestedFunctionTargetNamed? (name : String) : TransM (Option NestedFunctionTarget) := do
  pure ((← get).nestedFunctionTargets.findSome? fun scope =>
    scope.find? fun target => target.pythonName == name)

private def pushNestedFunctionTargets (targets : List NestedFunctionTarget) : TransM Unit :=
  modify fun s => { s with nestedFunctionTargets := targets :: s.nestedFunctionTargets }

private def popNestedFunctionTargets : TransM Unit :=
  modify fun s => { s with nestedFunctionTargets := s.nestedFunctionTargets.tail! }

private def pushScopeBindings (names captureNames : List String) : TransM Unit :=
  modify fun s => { s with
    scopeBindings := names :: s.scopeBindings
    captureInputNames := captureNames :: s.captureInputNames }

private def popScopeBindings : TransM Unit :=
  modify fun s => { s with
    scopeBindings := s.scopeBindings.tail!
    captureInputNames := s.captureInputNames.tail! }

/-- Reject a call that would forward a value capture to the wrong binding.
    Forwarding is sound only when the caller OWNS the captured binding — it is
    the target's immediate enclosing function, so the target sits in the current
    (head) target frame — or when the caller itself received the captured name as
    one of its OWN value-capture inputs and merely threads it on. Anywhere else,
    the captured name in the caller's scope is a DIFFERENT binding (a sibling's or
    descendant's same-named local), and forwarding it by name would bind the wrong
    value, so the call rejects. -/
private def requireCapturesInScope (target : NestedFunctionTarget) : TransM Unit := do
  unless target.captureArgs.isEmpty do
    let s ← get
    let ownedHere := (s.nestedFunctionTargets.head?.getD []).any fun t =>
      t.pythonName == target.pythonName && t.definitionRange == target.definitionRange
    unless ownedHere do
      let forwardable := (s.captureInputNames.head?).getD []
      let missing := target.captureArgs.filter fun cid => !forwardable.contains cid.text
      unless missing.isEmpty do
        throw (.unsupportedConstruct
          s!"nested function '{target.pythonName}' captures binding(s) not forwardable from this call site: {", ".intercalate (missing.map (·.text))}; the call is outside the defining function and does not itself capture them (a same-named local here would be a different binding), so transitive capture propagation is not yet supported")

def pushLoopLabel (pfx : String) : TransM (Identifier × Identifier) := do
  let s ← get
  let bk : Identifier := { text := s!"{pfx}_break_{s.freshCounter}", uniqueId := none }
  let ct : Identifier := { text := s!"{pfx}_continue_{s.freshCounter}", uniqueId := none }
  set { s with freshCounter := s.freshCounter + 1, loopLabels := (bk, ct) :: s.loopLabels }
  pure (bk, ct)

def popLoopLabel : TransM Unit := modify fun s => { s with loopLabels := s.loopLabels.tail! }
def currentBreakLabel : TransM (Option Identifier) := do return (← get).loopLabels.head?.map (·.1)
def currentContinueLabel : TransM (Option Identifier) := do return (← get).loopLabels.head?.map (·.2)

-- ═══════════════════════════════════════════════════════════════════════════════
-- PythonType → HighType
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Map a resolved Python type annotation to a Laurel `HighType`.

Base names map to Core types: `int`/`bool`/`str`/`float`/`None` to their
scalars, `Any`/`object` to `Any`, and the container names `dict`/`list` to the
homogeneous Core encodings `DictStrAny`/`ListAny`. A bare name that matches none
of these is a user-defined class (`.UserDefined`), which Translation emits as a
`Composite`.

Subscripted generics carry the same meaning as their base: the parameterized
containers (`dict[...]`, `list[...]`, and the `typing` aliases `Dict`/`List`/
`Tuple`/`Set`) map to the container encodings, and the type-level operators
(`Optional`/`Union`/`Literal`/`Unpack`/`NotRequired`/`Required`/`Type`) erase to
`Any`. A subscripted name with no concrete encoding is a user-defined generic
class (`.UserDefined`). The lowercase `dict`/`list` subscript cases must agree
with the bare-name cases — otherwise `body: dict[str, Any]` is typed `Composite`
while its dict-literal value is `DictStrAny`, and Core fails to unify the two. -/
def pythonTypeToHighType (aliases : Std.HashMap String HighType := {}) : PythonType → HighType
  | .Name _ n _ => match n.val with
    | "int" => .TInt
    | "bool" => .TBool
    | "str" => .TString
    -- Python `float` is a real: a float literal lowers to `LiteralDecimal : TReal`
    -- and the prelude boxes via `from_float : real`. Annotating `float` as `TReal`
    -- keeps annotation and literal in one domain (no `real`↔`float64` reconciliation).
    | "float" => .TReal
    | "None" => .TVoid
    | "Any" | "object" => .UserDefined { text := "Any" }
    -- `bytes` is a string-backed dynamic value (runtime `Any.from_bytes (as_bytes : string)`),
    -- not a user class — type it `Any` to match its boxed runtime form.
    | "bytes" => .UserDefined { text := "Any" }
    | "dict" | "Dict" => .UserDefined { text := "DictStrAny" }
    | "list" | "List" | "tuple" | "Tuple" | "set" | "Set" | "frozenset" => .UserDefined { text := "ListAny" }
    -- The bare (un-subscripted) `typing` collection aliases (`Dict`/`List`/`Tuple`/`Set`) must map to
    -- the SAME Core encodings as their subscripted forms, so a bare annotation and a collection
    -- literal share one type and Core can unify them. Mirrors the `.Subscript` arm below.
    -- Module-level assignment type-alias (`MyInt = int`): resolve the name to the
    -- aliased type instead of a phantom `UserDefined` composite.
    | name => match aliases[name]? with
      | some ty => ty
      | none => .UserDefined { text := name, uniqueId := none }
  | .Constant _ (.ConNone _) _ => .TVoid
  | .BinOp _ _ (.BitOr _) _ => .UserDefined { text := "Any" }
  | .Subscript _ (.Name _ n _) _ _ => match n.val with
    | "dict" | "Dict" => .UserDefined { text := "DictStrAny" }
    | "list" | "List" | "tuple" | "Tuple" | "set" | "Set" | "frozenset" => .UserDefined { text := "ListAny" }
    | "Optional" | "Union" | "Type"
    | "Literal" | "Unpack" | "NotRequired" | "Required" => .UserDefined { text := "Any" }
    | other => .UserDefined { text := other, uniqueId := none }
  | _ => .UserDefined { text := "Any" }

-- ═══════════════════════════════════════════════════════════════════════════════
-- Runtime Constants (extracted from runtime program interface)
-- ═══════════════════════════════════════════════════════════════════════════════

private def rt (name : String) : Identifier := { text := name, uniqueId := none }

private def rtListAnyCons := rt "ListAny_cons"
private def rtListAnyNil := rt "ListAny_nil"
private def rtFromListAny := rt "from_ListAny"
private def rtDictStrAnyCons := rt "DictStrAny_cons"
private def rtDictStrAnyEmpty := rt "DictStrAny_empty"

private def mkKwargDict (sr : SourceRange) (pairs : List (String × StmtExprMd)) : TransM StmtExprMd := do
  let empty ← mkExpr sr (.Call none rtDictStrAnyEmpty [] [])
  pairs.foldrM (fun (k, v) acc => do
    let key ← mkExpr sr (.LiteralString k)
    mkExpr sr (.Call none rtDictStrAnyCons [key, v, acc] [])) empty
private def rtFromDictStrAny := rt "from_DictStrAny"
private def rtFromNone := rt "from_None"
private def rtAnyGet := rt "Any_get"
-- `Any_sets!` is in `AnyMaybeExceptionList`, so the elaborator grades it `.err`
-- and lowers a subscript assignment as a checked call that emits the
-- subscript-type/bounds exception obligation.
private def rtAnySets := rt "Any_sets!"
private def rtFromSlice := rt "from_Slice"
private def rtAnyAsInt := rt "Any..as_int!"
private def rtOptSome := rt "OptSome"
private def rtOptNone := rt "OptNone"
private def rtPAdd := rt "PAdd"
private def rtPIn := rt "PIn"
private def rtIsError := rt "isError"
private def rtToStringAny := rt "to_string_any"
private def rtLaurelResult := rt "LaurelResult"
private def rtMaybeExcept := rt "maybe_except"

-- ═══════════════════════════════════════════════════════════════════════════════
-- ═══════════════════════════════════════════════════════════════════════════════
-- The Structural Recursion
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Runtime comparison-operator function name for a resolved cmpop, given its RHS operand.
    `is`/`is not` are UNINTERPRETED (`PIs`/`PIsNot` have no model) EXCEPT against `None`:
    Python's `is None`/`is not None` are identity checks, but in the `Any` value model None
    is a singleton so identity coincides with equality — so we lower them to the MODELED
    `PEq`/`PNEq` (which handle None via `isfrom_None`). Without this, `if x is None` is
    inconclusive. Non-None `is` stays `PIs` (uninterpreted, sound-but-inconclusive — NOT an
    error: matches the elaborator's tolerance and keeps unusual `is` usages analyzable). -/
private def cmpopResolvedToLaurel (op : StrataPython.cmpop ResolvedAnn) (rhs : StrataPython.expr ResolvedAnn) : String :=
  let rhsIsNone := match rhs with | .Constant _ (.ConNone _) _ => true | _ => false
  match op with
  | .Eq _ => "PEq" | .NotEq _ => "PNEq" | .Lt _ => "PLt" | .LtE _ => "PLe"
  | .Gt _ => "PGt" | .GtE _ => "PGe" | .In _ => "PIn" | .NotIn _ => "PNotIn"
  | .Is _ => if rhsIsNone then "PEq" else "PIs"
  | .IsNot _ => if rhsIsNone then "PNEq" else "PIsNot"

/-- Parse a Python float literal string (e.g. "0.0", "1.5", "1e10", "1_000.5") into a
    `Decimal { mantissa, exponent }`. Returns `none` for inf/nan (unrepresentable). A Python
    float becomes a `LiteralDecimal` (which types as `TReal`, matching `from_float : real`),
    not a `LiteralString`, so the literal and its annotation stay in one domain. -/
private def parseFloatString (s : String) : Option Decimal := do
  let lower := s.toLower
  if lower == "inf" || lower == "-inf" || lower == "nan" then none
  else
  let s := s.replace "_" ""
  let (coeffStr, expPart) :=
    match s.splitOn "e" with
    | [c, e] => (c, (if e.startsWith "+" then e.drop 1 else e).toInt?)
    | _ => match s.splitOn "E" with
      | [c, e] => (c, (if e.startsWith "+" then e.drop 1 else e).toInt?)
      | _ => (s, some 0)
  let sciExp ← expPart
  match coeffStr.splitOn "." with
  | [intPart, fracPart] =>
    let digits := intPart ++ fracPart
    let mantissa ← digits.toInt?
    some { mantissa, exponent := sciExp - fracPart.length }
  | [intPart] =>
    let mantissa ← intPart.toInt?
    some { mantissa, exponent := sciExp }
  | _ => none

/-- The `except` shapes the current v2 encoding translates faithfully: exactly one
    catch-all handler. Today's translation enters the handler for ANY in-flight
    exception — there is no type dispatch — so a type-selective handler
    (`except ValueError:`), several handlers, or a computed exception spec would be
    silently mistranslated (a `KeyError` running a `ValueError` handler): a
    potential false pass. Reject those shapes loudly until native Laurel exception
    dispatch lands. `except Exception:` / `except BaseException:` are accepted as
    catch-alls — indistinguishable from a bare `except:` for everything the
    runtime prelude raises. The `as <name>` binding is rejected too: the caught
    value is not reconstructible under the current encoding, so binding it would
    hand the handler a fabricated value. -/
private def validateExceptHandlers
    (handlers : List (StrataPython.excepthandler ResolvedAnn)) : TransM Unit := do
  match handlers with
  | [.ExceptHandler _ ty name _] => do
    if name.val.isSome then
      throw (.unsupportedConstruct
        "`except … as <name>` is not yet modeled in --v2; drop the binding")
    match ty.val with
    | none => pure ()
    | some (.Name _ n _) =>
      if n.val == "Exception" || n.val == "BaseException" then pure ()
      else throw (.unsupportedConstruct
        s!"type-selective `except {n.val}:` is not yet modeled in --v2; only a catch-all handler (`except:` or `except Exception:`) is supported")
    | some _ =>
      throw (.unsupportedConstruct
        "this `except` clause's exception specification is not yet modeled in --v2; only a literal catch-all (`except:` or `except Exception:`) is supported")
  | _ =>
    throw (.unsupportedConstruct
      "multiple `except` handlers are not yet modeled in --v2; merge them into a single catch-all handler")

mutual

partial def translateExpr (e : StrataPython.expr ResolvedAnn) : TransM StmtExprMd := do
  let sr := e.ann.sr
  match e with
  | .Constant _ (.ConPos _ n) _ => mkExpr sr (.LiteralInt n.val)
  | .Constant _ (.ConNeg _ n) _ => mkExpr sr (.LiteralInt (-n.val))
  | .Constant _ (.ConString _ s) _ => mkExpr sr (.LiteralString s.val)
  | .Constant _ (.ConStringCp _ _) _ =>
    throw (.unsupportedConstruct "a string literal with a lone surrogate: Laurel's string literals are Lean strings, which hold no lone surrogate")
  | .Constant _ (.ConTrue _) _ => mkExpr sr (.LiteralBool true)
  | .Constant _ (.ConFalse _) _ => mkExpr sr (.LiteralBool false)
  | .Constant _ (.ConNone _) _ => mkExpr sr (.Call none rtFromNone [] [])
  | .Constant _ (.ConFloat _ f) _ =>
    match parseFloatString f.val with
    | some d => mkExpr sr (.LiteralDecimal d)
    | none => mkExpr sr .Hole  -- inf/nan: unrepresentable as Decimal → sound hole

  | .Constant _ _ _ => mkExpr sr .Hole
  | .Name ann n _ => match ann.info with
    | .variable name => mkExpr sr (.Var (.Local name.toLaurel))
    | .unresolved =>
      if (← nestedFunctionTargetNamed? n.val).isSome then
        throw (.unsupportedConstruct
          s!"nested function '{n.val}' is used as a value; only direct static calls are supported")
      else mkExpr sr (.Hole (deterministic := false))
    | .irrelevant => mkExpr sr (.Hole (deterministic := false))
    | _ => panic! "Resolution bug: invalid NodeInfo on Name node"
  | .Call ann func args kwargs => match ann.info with
    | .funcCall sig => do
        -- Prepend the receiver ONLY for instance methods (sig has a receiver slot).
        -- A `.static` sig is a module/free function: its `.Attribute` base is the module
        -- being called through, not an argument, so it must be dropped.
        let receiver ← match sig.params, func with
          | .instance _ _, .Attribute _ obj _ _ => pure [← translateExpr obj]
          | _, _ => pure []
        let posArgs ← args.val.toList.mapM translateExpr
        let kwargPairs ← kwargs.val.toList.filterMapM fun kw => match kw with
          | .mk_keyword _ kwName kwExpr => do
            let val ← translateExpr kwExpr
            match kwName.val with | some n => pure (some (n.val, val)) | none => pure none
        let nestedTarget ← nestedFunctionTarget? sig
        let (callee, captureArgs) ← match nestedTarget with
          | some target => do
            requireCapturesInScope target
            pure (target.callee, target.captureArgs)
          | none =>
            if (← nestedFunctionTargetNamed? sig.laurelName.text).isSome then
              throw (.unsupportedConstruct
                s!"nested function '{sig.laurelName.text}' is called before its declaration or cannot be resolved statically")
            else
              pure (sig.laurelName, [])
        let matchedArgs ← sig.matchArgs (receiver ++ posArgs) kwargPairs translateExpr (mkKwargs := (do return some (← mkKwargDict sr kwargPairs)))
        -- Captured variables are read at the CALL, matching Python's late binding:
        -- the nested function observes the enclosing binding's current value.
        let captureVals ← captureArgs.mapM fun cid => mkExpr sr (.Var (.Local cid))
        mkExpr sr (.Call none callee (matchedArgs ++ captureVals) [])
    | .dispatchNew cls _ => do
        tellDispatchArgEffects sr args.val kwargs.val
        -- Bind the New to a temp (as `.classNew` does): a bare `.New` value statement is
        -- rejected by elaboration when the result is discarded (`connect(...)` on its own line).
        -- EAGER ALLOCATION invariant: inside an IfExp/BoolOp the temp decl is told into the
        -- ENCLOSING scope, so the `new` runs on every path. Sound only because a dispatch
        -- `New` carries no preconditions and an unused empty allocation is unobservable.
        let tmp ← freshId "new"
        tell [← mkLocalDecl sr tmp (mkTypeDefault (.UserDefined cls.toLaurel)) (some (← mkExpr sr (.New cls.toLaurel)))]
        mkExpr sr (.Var (.Local tmp))
    | .classNew cls initSig => do
        let tmp ← freshId "new"
        let tmpRef ← mkExpr sr (.Var (.Local tmp))
        -- Declare the synthetic temp via mkLocalDecl (`var tmp : <cls> := New cls`), not a bare
        -- assign: the elaborator binds a local at its declaration, so an undeclared first-assign
        -- has no binding site.
        let assignNew ← mkLocalDecl sr tmp (mkTypeDefault (.UserDefined cls.toLaurel)) (some (← mkExpr sr (.New cls.toLaurel)))
        let posArgs ← args.val.toList.mapM translateExpr
        let kwargPairs ← kwargs.val.toList.filterMapM fun kw => match kw with
          | .mk_keyword _ kwName kwExpr => do
            let val ← translateExpr kwExpr
            match kwName.val with | some n => pure (some (n.val, val)) | none => pure none
        let initCall ← mkExpr sr (.Call none initSig.laurelName (← initSig.matchArgs ([tmpRef] ++ posArgs) kwargPairs translateExpr (mkKwargs := (do return some (← mkKwargDict sr kwargPairs)))) [])
        tell [assignNew, initCall]
        pure tmpRef
    | .unresolved =>
      match func with
      | .Name _ name _ =>
        if (← nestedFunctionTargetNamed? name.val).isSome then
          throw (.unsupportedConstruct
            s!"nested function '{name.val}' is called before its declaration or cannot be resolved statically")
        else
          mkExpr sr (.Hole (deterministic := false))
      | _ => mkExpr sr (.Hole (deterministic := false))
    | _ => mkExpr sr (.Hole (deterministic := false))
  | .BinOp ann left _ right => match ann.info with
    | .funcCall sig => do
        let l ← translateExpr left; let r ← translateExpr right
        mkExpr sr (.Call none sig.laurelName (← sig.matchArgs [l, r] [] translateExpr) [])
    | _ => mkExpr sr .Hole
  | .BoolOp ann _ operands => match ann.info with
    | .funcCall sig => do
        let exprs ← operands.val.toList.mapM translateExpr
        match exprs with
        | [] => mkExpr sr .Hole
        | first :: rest => rest.foldlM (fun acc e => do
            let args ← sig.matchArgs [acc, e] [] translateExpr
            mkExpr sr (.Call none sig.laurelName args [])) first
    | _ => mkExpr sr .Hole
  | .UnaryOp ann _ operand => match ann.info with
    | .funcCall sig => do
        mkExpr sr (.Call none sig.laurelName (← sig.matchArgs [← translateExpr operand] [] translateExpr) [])
    | _ => mkExpr sr .Hole
  | .Compare ann left ops comparators => match ann.info with
    | .funcCall sig => do
        if comparators.val.size == 1 then
          -- Use the None-aware op name (`is None`→PEq), NOT sig.laurelName (which is the
          -- uninterpreted PIs/PIsNot for `is`/`is not`). matchArgs still wraps the operands.
          let opName := cmpopResolvedToLaurel (ops.val[0]!) (comparators.val[0]!)
          let l ← translateExpr left; let r ← translateExpr comparators.val[0]!
          mkExpr sr (.Call none (rt opName) (← sig.matchArgs [l, r] [] translateExpr) [])
        else do
          -- Chained comparison `e0 op0 e1 op1 e2 ...` lowers to
          -- `(e0 op0 e1) and (e1 op1 e2) and ...`. Each operand is translated once;
          -- each pairwise op uses its own runtime fn (PLt/PLe/PEq/...) named by the
          -- resolved cmpop (None-aware). The conjunction uses `PAnd`. Operands are
          -- Any-valued; the elaborator coerces them to the op params.
          let operandExprs := #[left] ++ comparators.val
          -- build operand translations once
          let mut translated : Array StmtExprMd := #[]
          for e in operandExprs do translated := translated.push (← translateExpr e)
          -- fold pairwise comparisons joined by PAnd
          let mut acc : Option StmtExprMd := none
          for i in [0:ops.val.size] do
            let opName := cmpopResolvedToLaurel (ops.val[i]!) (comparators.val[i]!)
            let li := translated[i]!
            let ri := translated[i+1]!
            let cmp ← mkExpr sr (.Call none (rt opName) [li, ri] [])
            acc := some (← match acc with
              | none => pure cmp
              | some prev => mkExpr sr (.Call none (rt "PAnd") [prev, cmp] []))
          match acc with
          | some result => pure result
          | none => mkExpr sr .Hole  -- unreachable: comparators non-empty
    | _ => mkExpr sr .Hole
  | .Attribute ann obj _ _ => match ann.info with
    | .attribute name => do mkExpr sr (.Var (.Field (← translateExpr obj) name.toLaurel))
    | _ => mkExpr sr .Hole
  | .Subscript _ container slice _ => do
      let c ← translateExpr container
      let idx ← match slice with
        | .Slice _ start stop _ => do
          let s ← match start.val with
            | some e => translateExpr e
            | none => mkExpr sr (.LiteralInt 0)
          let e ← match stop.val with
            | some e => mkExpr sr (.Call none rtOptSome [← translateExpr e] [])
            | none => mkExpr sr (.Call none rtOptNone [] [])
          mkExpr sr (.Call none rtFromSlice [s, e] [])
        | _ => translateExpr slice
      mkExpr sr (.Call none rtAnyGet [c, idx] [])
  | .List _ elts _ => do
      let es ← elts.val.toList.mapM translateExpr
      let nil ← mkExpr sr (.Call none rtListAnyNil [] [])
      es.foldrM (fun e acc => mkExpr sr (.Call none rtListAnyCons [e, acc] [])) nil
  | .Tuple _ elts _ => do
      let es ← elts.val.toList.mapM translateExpr
      let nil ← mkExpr sr (.Call none rtListAnyNil [] [])
      es.foldrM (fun e acc => mkExpr sr (.Call none rtListAnyCons [e, acc] [])) nil
  | .Dict _ keys vals => do
      let ks ← keys.val.toList.mapM (fun k => match k with
        | .some_expr _ e => translateExpr e | .missing_expr _ => mkExpr sr .Hole)
      let vs ← vals.val.toList.mapM translateExpr
      let empty ← mkExpr sr (.Call none rtDictStrAnyEmpty [] [])
      (List.zip ks vs).foldrM (fun (k, v) acc =>
        mkExpr sr (.Call none rtDictStrAnyCons [k, v, acc] [])) empty
  | .IfExp _ test body orelse => do
      mkExpr sr (.IfThenElse (← translateExpr test) (← translateExpr body) (some (← translateExpr orelse)))
  | .JoinedStr _ values => do
      if values.val.isEmpty then mkExpr sr (.LiteralString "")
      else do
        let parts ← values.val.toList.mapM translateExpr
        let init ← mkExpr sr (.LiteralString "")
        parts.foldlM (fun acc p => mkExpr sr (.Call none rtPAdd [acc, p] [])) init
  | .FormattedValue _ value _ _ => do
      mkExpr sr (.Call none rtToStringAny [← translateExpr value] [])
  | _ => mkExpr sr .Hole

where
  ann (e : StrataPython.expr ResolvedAnn) : ResolvedAnn := match e with
    | .Name a .. => a | .Constant a .. => a | .BinOp a .. => a | .Compare a .. => a
    | .BoolOp a .. => a | .UnaryOp a .. => a | .Call a .. => a | .Attribute a .. => a
    | .Subscript a .. => a | .List a .. => a | .Tuple a .. => a | .Dict a .. => a
    | .Set a .. => a | .IfExp a .. => a | .JoinedStr a .. => a | .FormattedValue a .. => a
    | .Lambda a .. => a | .ListComp a .. => a | .SetComp a .. => a | .DictComp a .. => a
    | .GeneratorExp a .. => a | .NamedExpr a .. => a | .Slice a .. => a | .Starred a .. => a
    | .Await a .. => a | .Yield a .. => a | .YieldFrom a .. => a | .TemplateStr a .. => a
    | .Interpolation a .. => a

-- ═══════════════════════════════════════════════════════════════════════════════
-- Statement Translation
-- ═══════════════════════════════════════════════════════════════════════════════

partial def translateStmtList (stmts : List (StrataPython.stmt ResolvedAnn)) : TransM Unit :=
  stmts.forM translateStmt

partial def execWriter (stmts : List (StrataPython.stmt ResolvedAnn)) : TransM (List StmtExprMd) := do
  let (_, s) ← collect (translateStmtList stmts)
  pure s

/-- Emit side effects of dispatch-factory arguments that are discarded by the
    `New` lowering. Non-trivial expressions are bound to discard locals because
    elaboration rejects bare value statements. Caveat: an argument the pipeline
    already lowers to a `.Hole` (comprehensions, lambdas) loses calls evaluated
    inside it; that is V2's general comprehension lowering, not specific to
    dispatch arguments. -/
partial def tellDispatchArgEffects (sr : SourceRange)
    (args : Array (StrataPython.expr ResolvedAnn))
    (kwargs : Array (StrataPython.keyword ResolvedAnn)) : TransM Unit := do
  let tellEffects (e : StrataPython.expr ResolvedAnn) : TransM Unit := do
    let v ← translateExpr e
    match v.val with
    -- effects, if any, were already told by translateExpr (e.g. classNew returns its temp)
    | .LiteralInt _ | .LiteralBool _ | .LiteralString _ | .LiteralDecimal _
    | .Var _ | .Hole .. => pure ()
    | _ => do
      let tmp ← freshId "dispatchArg"
      tell [← mkLocalDecl sr tmp (mkTypeDefault (.UserDefined { text := "Any" })) (some v)]
  for arg in args do
    tellEffects arg
  for kw in kwargs do
    match kw with
    | .mk_keyword _ _ value => tellEffects value

partial def translateAssign (sr : SourceRange) (target : StrataPython.expr ResolvedAnn)
    (value : StrataPython.expr ResolvedAnn) : TransM Unit := do
  match value with
  | .Call ann _ args kwargs => match ann.info with
    | .dispatchNew cls _ => do
        tellDispatchArgEffects sr args.val kwargs.val
        let targetExpr ← translateExpr target
        tell [← mkExpr sr (.Assign [toVarTarget targetExpr] (← mkExpr sr (.New cls.toLaurel)))]
    | .classNew cls initSig => do
        let targetExpr ← translateExpr target
        let assignNew ← mkExpr sr (.Assign [toVarTarget targetExpr] (← mkExpr sr (.New cls.toLaurel)))
        let posArgs ← args.val.toList.mapM translateExpr
        let kwargPairs ← kwargs.val.toList.filterMapM fun kw => match kw with
          | .mk_keyword _ kwName kwExpr => do
            let val ← translateExpr kwExpr
            match kwName.val with | some n => pure (some (n.val, val)) | none => pure none
        let initCall ← mkExpr sr (.Call none initSig.laurelName (← initSig.matchArgs ([targetExpr] ++ posArgs) kwargPairs translateExpr (mkKwargs := (do return some (← mkKwargDict sr kwargPairs)))) [])
        tell [assignNew, initCall]
    | _ => tell [← mkExpr sr (.Assign [toVarTarget (← translateExpr target)] (← translateExpr value))]
  | _ => tell [← mkExpr sr (.Assign [toVarTarget (← translateExpr target)] (← translateExpr value))]

partial def translateStmt (s : StrataPython.stmt ResolvedAnn) : TransM Unit := do
  let sr := s.ann.sr
  match s with
  | .Assign _ targets value _ => do
      if targets.val.size != 1 then
        -- Multiple assignment targets: translate each target as a separate assign
        -- (sound: Python chained assignment `a = b = expr` assigns the same value to all targets)
        let rhsExpr ← translateExpr value
        for target in targets.val.toList do
          tell [← mkExpr sr (.Assign [toVarTarget (← translateExpr target)] rhsExpr)]
      else
      let target := targets.val[0]!
      match target with
      | .Tuple _ elts _ => do
          let rhsExpr ← translateExpr value
          let tmp ← freshId "unpack"
          let tmpDecl ← mkLocalDecl sr tmp (mkTypeDefault (.UserDefined { text := "Any" })) (some rhsExpr)
          let tmpRef ← mkExpr sr (.Var (.Local tmp))
          tell [tmpDecl]
          unpackTargets sr elts.val.toList tmpRef
      | .Subscript .. => do
          subscriptWriteBack sr target (← translateExpr value)
      | _ => translateAssign sr target value

  | .AnnAssign _ target _ value _ => do
      match value.val with
      | some val => translateAssign sr target val
      | none => pure ()

  | .AugAssign ann target _ value => match ann.info with
    | .funcCall sig => do
        let t ← translateExpr target; let v ← translateExpr value
        let newVal ← mkExpr sr (.Call none sig.laurelName (← sig.matchArgs [t, v] [] translateExpr) [])
        match target with
        | .Subscript .. => subscriptWriteBack sr target newVal
        | _ => tell [← mkExpr sr (.Assign [toVarTarget t] newVal)]
    | _ => tell [← mkExpr sr .Hole]

  | .If _ test body orelse => do
      let cond ← translateExpr test
      let thn ← mkExpr sr (.Block (← execWriter body.val.toList) none [] none)
      let els ← if orelse.val.isEmpty then pure none
        else pure (some (← mkExpr sr (.Block (← execWriter orelse.val.toList) none [] none)))
      tell [← mkExpr sr (.IfThenElse cond thn els)]

  | .While _ test body _ => do
      let (bk, ct) ← pushLoopLabel "loop"
      let cond ← translateExpr test
      let inner ← mkExpr sr (.Block (← execWriter body.val.toList) (some ct.text) [] none)
      let outer ← mkExpr sr (.Block [← mkExpr sr (.While cond [] none inner false)] (some bk.text) [] none)
      popLoopLabel; tell [outer]

  | .For _ target iter body _ _ => do
      let (bk, ct) ← pushLoopLabel "for"
      let iterExpr ← translateExpr iter
      let bodyStmts ← execWriter body.val.toList
      let (havocStmts, assumeTarget) ← match target with
        | .Tuple _ elts _ => do
          let tmp ← freshId "for_iter"
          let tmpRef ← mkExpr sr (.Var (.Local tmp))
          let decl ← mkLocalDecl sr tmp (mkTypeDefault (.UserDefined { text := "Any" })) none
          let havoc ← mkExpr sr (.Assign [toVarTarget tmpRef] (← mkExpr sr (.Hole (deterministic := false))))
          let (_, unpacks) ← collect (unpackTargets sr elts.val.toList tmpRef)
          pure ([decl, havoc] ++ unpacks, tmpRef)
        | _ => do
          let tgt ← translateExpr target
          let havoc ← mkExpr sr (.Assign [toVarTarget tgt] (← mkExpr sr (.Hole (deterministic := false))))
          pure ([havoc], tgt)
      let assume ← mkExpr sr (.Assume (← mkExpr sr (.Call none rtPIn [assumeTarget, iterExpr] [])))
      let inner ← mkExpr sr (.Block (havocStmts ++ [assume] ++ bodyStmts) (some ct.text) [] none)
      let outer ← mkExpr sr (.Block [inner] (some bk.text) [] none)
      popLoopLabel; tell [outer]

  | .Return _ value => do
      match value.val with
      | some expr => do
        let e ← translateExpr expr
        tell [← mkExpr sr (.Assign [{ val := .Local rtLaurelResult, source := sourceRangeToMd (← get).filePath sr }] e), ← mkExpr sr (.Goto bodyLabel .blockEnd)]
      | none => tell [← mkExpr sr (.Goto bodyLabel .blockEnd)]

  | .Assert _ test _ => tell [← mkExpr sr (.Assert (← translateExpr test) none true)]
  | .Expr _ (.Constant _ (.ConString _ _) _) | .Expr _ (.Constant _ (.ConStringCp _ _) _) => pure ()
  | .Expr _ value => do
      let v ← translateExpr value
      -- Any effects (factory allocations, init calls) were told during translation. A
      -- remaining bare variable or field read (a factory temp, `x` or `obj.attr` on its
      -- own line) carries nothing further and would be rejected by elaboration as a
      -- non-final value statement, so it is dropped.
      match v.val with
      | .Var _ => pure ()
      | _ => tell [v]
  | .Pass _ => pure ()
  | .Break _ => tell [← mkExpr sr (.Goto ((← currentBreakLabel).map (·.text) |>.getD "break") .blockEnd)]
  | .Continue _ => tell [← mkExpr sr (.Goto ((← currentContinueLabel).map (·.text) |>.getD "continue") .blockEnd)]

  -- `else:`/`finally:` are not yet modeled. Dropping them would verify a SMALLER program than the
  -- real Python (`finally` always runs; `else` runs on the success path) — a potential false pass.
  -- Fail loud instead of silently dropping, so an unmodeled construct is never silently mis-verified.
  | .Try _ body handlers orelse finalbody => do
      unless orelse.val.isEmpty && finalbody.val.isEmpty do
        throw (.unsupportedConstruct "try/else/finally not yet modeled")
      validateExceptHandlers handlers.val.toList
      translateTryExcept sr body handlers
  -- `except*` matches SUBGROUPS of an ExceptionGroup (each handler can fire, the
  -- rest re-raises as a residual group) — semantics with no counterpart in the
  -- current encoding or in native Laurel catch clauses. Permanently out of the
  -- supported subset, alongside the other dynamic exception features.
  | .TryStar _ _ _ _ _ =>
      throw (.unsupportedConstruct "`except*` (exception groups) is not supported")

  | .With _ items body _ => do
      let (pre, post) ← items.val.toList.foldlM (fun acc item => do
        let (pre, post) := acc
        match item with
        | .mk_withitem ann ctxExpr optVars => do
          let mgr ← translateExpr ctxExpr
          match ann.info with
          | .withCtx enterSig exitSig =>
            let enterCall ← mkExpr sr (.Call none enterSig.laurelName [mgr] [])
            let exitCall ← mkExpr sr (.Call none exitSig.laurelName [mgr] [])
            match optVars.val with
            | some varExpr =>
              pure (pre ++ [← mkExpr sr (.Assign [toVarTarget (← translateExpr varExpr)] enterCall)], post ++ [exitCall])
            | none => pure (pre ++ [enterCall], post ++ [exitCall])
          | _ =>
            let enter ← mkExpr sr (.Hole (deterministic := false))
            let exit ← mkExpr sr (.Hole (deterministic := false))
            match optVars.val with
            | some varExpr =>
              pure (pre ++ [← mkExpr sr (.Assign [toVarTarget (← translateExpr varExpr)] enter)], post ++ [exit])
            | none => pure (pre ++ [enter], post ++ [exit])
      ) (([] : List StmtExprMd), ([] : List StmtExprMd))
      let bodyStmts ← execWriter body.val.toList
      tell (pre ++ bodyStmts ++ post)

  | .Raise _ exc cause => do
      -- `raise` assigns the exception to `maybe_except` AND terminates the current function body,
      -- exactly as `Return` does (see the `.Return` case: assign then `Exit bodyLabel`). Without the
      -- exit, statements following a `raise` outside a `try` keep executing at the Laurel level,
      -- diverging from Python. (Inside a `try`, `wrapBodyWithErrorChecks` masks it, but the exit is
      -- the correct general behavior on both paths.)
      --
      -- Two `raise` forms are permanently outside the supported subset (dynamic
      -- exception features, rejected rather than approximated):
      --  * `raise … from …` — exception chaining mutates `__cause__` at runtime;
      --  * bare `raise` — re-raises the exception "currently being handled", an
      --    implicit dynamic lookup (previously mistranslated as a `Hole`, silently
      --    re-raising an ARBITRARY value: a potential false pass).
      if cause.val.isSome then
        throw (.unsupportedConstruct
          "`raise … from …` (exception chaining) is not supported")
      match exc.val with
      | some excExpr => do
        let errorExpr ← translateExpr excExpr
        tell [← mkExpr sr (.Assign [{ val := .Local rtMaybeExcept, source := sourceRangeToMd (← get).filePath sr }] errorExpr),
              ← mkExpr sr (.Goto bodyLabel .blockEnd)]
      | none =>
        throw (.unsupportedConstruct
          "bare `raise` (re-raise) is not supported; raise a new exception instance instead")

  | .Import _ _ => pure ()
  | .ImportFrom _ _ _ _ => pure ()
  | .Global _ _ => pure ()
  | .Nonlocal _ _ => pure ()
  | .Delete _ _ => pure ()
  | .AsyncFor _ _ _ _ _ _ => tell [← mkExpr sr .Hole]
  | .AsyncWith _ _ _ _ => tell [← mkExpr sr .Hole]
  | .Match _ _ _ => tell [← mkExpr sr .Hole]
  | .TypeAlias _ _ _ _ => pure ()
  | .FunctionDef _ _ _ _ _ _ _ _ => pure ()
  | .AsyncFunctionDef _ _ _ _ _ _ _ _ => pure ()
  | .ClassDef _ _ _ _ _ _ _ => pure ()

where
  ann (s : StrataPython.stmt ResolvedAnn) : ResolvedAnn := match s with
    | .FunctionDef a .. => a | .AsyncFunctionDef a .. => a | .ClassDef a .. => a
    | .Return a .. => a | .Delete a .. => a | .Assign a .. => a | .AugAssign a .. => a
    | .AnnAssign a .. => a | .For a .. => a | .AsyncFor a .. => a | .While a .. => a
    | .If a .. => a | .With a .. => a | .AsyncWith a .. => a | .Raise a .. => a
    | .Try a .. => a | .TryStar a .. => a | .Assert a .. => a | .Import a .. => a
    | .ImportFrom a .. => a | .Global a .. => a | .Nonlocal a .. => a | .Expr a .. => a
    | .Pass a => { sr := a.sr, info := .irrelevant } | .Break a => { sr := a.sr, info := .irrelevant }
    | .Continue a => { sr := a.sr, info := .irrelevant } | .Match a .. => a | .TypeAlias a .. => a

partial def unpackTargets (sr : SourceRange) (elts : List (StrataPython.expr ResolvedAnn))
    (sourceRef : StmtExprMd) : TransM Unit := do
  for (elt, idx) in elts.zipIdx do
    let getExpr ← mkExpr sr (.Call none rtAnyGet [sourceRef, ← mkExpr sr (.LiteralInt ↑idx)] [])
    match elt with
    | .Tuple _ innerElts _ => do
      let innerTmp ← freshId "unpack"
      let innerRef ← mkExpr sr (.Var (.Local innerTmp))
      let innerDecl ← mkLocalDecl sr innerTmp (mkTypeDefault (.UserDefined { text := "Any" })) (some getExpr)
      tell [innerDecl]
      unpackTargets sr innerElts.val.toList innerRef
    | _ => do
      let tgt ← translateExpr elt
      tell [← mkExpr sr (.Assign [toVarTarget tgt] getExpr)]

partial def collectSubscriptChain (expr : StrataPython.expr ResolvedAnn) : TransM (StrataPython.expr ResolvedAnn × List (StrataPython.expr ResolvedAnn)) := do
  match expr with
  | .Subscript _ container slice _ =>
    let (root, innerIndices) ← collectSubscriptChain container
    pure (root, innerIndices ++ [slice])
  | other => pure (other, [])

/-- Write `rhs` back into the subscript target `a[i]...[j]` via `Any_sets`, then
    assign the updated container to its root. Used by both plain and augmented
    subscript assignment — a subscript is not an lvalue identifier. -/
partial def subscriptWriteBack (sr : SourceRange) (target : StrataPython.expr ResolvedAnn)
    (rhs : StmtExprMd) : TransM Unit := do
  let (root, indices) ← collectSubscriptChain target
  let rootExpr ← translateExpr root
  let idxList ← indices.foldrM (fun idx acc => do
    let idxExpr ← match idx with
      | .Slice _ start stop _ => do
        let s' ← match start.val with
          | some e => mkExpr sr (.Call none rtAnyAsInt [← translateExpr e] [])
          | none => mkExpr sr (.LiteralInt 0)
        let e' ← match stop.val with
          | some e => mkExpr sr (.Call none rtOptSome [← mkExpr sr (.Call none rtAnyAsInt [← translateExpr e] [])] [])
          | none => mkExpr sr (.Call none rtOptNone [] [])
        mkExpr sr (.Call none rtFromSlice [s', e'] [])
      | _ => translateExpr idx
    mkExpr sr (.Call none rtListAnyCons [idxExpr, acc] [])
  ) (← mkExpr sr (.Call none rtListAnyNil [] []))
  let setsCall ← mkExpr sr (.Call none rtAnySets [idxList, rootExpr, rhs] [])
  -- Write the updated container back to its root — but ONLY when the root is a real lvalue
  -- (a `.Var`). When the root is not a `.Var` (e.g. an unmodeled-module attribute that lowers to
  -- a `.Hole`), there is no name to assign to, so emit the `Any_sets` call for its effect and skip
  -- the write-back; the write into such a dynamic container is unobservable.
  match rootExpr.val with
  | .Var _ => tell [← mkExpr sr (.Assign [toVarTarget rootExpr] setsCall)]
  | _ => tell [setsCall]

/-- Wrap each body statement with an isError check that exits to the catcher block. -/
private partial def wrapBodyWithErrorChecks (sr : SourceRange) (catchersLabel : String)
    (bodyStmts : List StmtExprMd) : TransM (List StmtExprMd) :=
  bodyStmts.foldlM (fun acc stmt => do
    let ref ← mkExpr sr (.Var (.Local rtMaybeExcept))
    let check ← mkExpr sr (.Call none rtIsError [ref] [])
    let ifCheck ← mkExpr sr (.IfThenElse check (← mkExpr sr (.Goto catchersLabel .blockEnd)) none)
    pure (acc ++ [stmt, ifCheck])) []

/-- Translate exception handlers to their statement lists. -/
private partial def translateHandlers (handlers : List (StrataPython.excepthandler ResolvedAnn))
    : TransM (List StmtExprMd) := do
  let lists ← handlers.mapM fun handler => match handler with
    | .ExceptHandler _ _ _ handlerBody => execWriter handlerBody.val.toList
  pure lists.flatten

partial def translateTryExcept (sr : SourceRange)
    (body : Ann (Array (StrataPython.stmt ResolvedAnn)) ResolvedAnn)
    (handlers : Ann (Array (StrataPython.excepthandler ResolvedAnn)) ResolvedAnn) : TransM Unit := do
  let tryLabel     := s!"try_end_{sr.start.byteIdx}"
  let catchersLabel := s!"exception_handlers_{sr.start.byteIdx}"
  let bodyStmts   ← execWriter body.val.toList
  let withChecks  ← wrapBodyWithErrorChecks sr catchersLabel bodyStmts
  let exitTry     ← mkExpr sr (.Goto tryLabel .blockEnd)
  let catchers    ← mkExpr sr (.Block (withChecks ++ [exitTry]) (some catchersLabel) [] none)
  let handlerStmts ← translateHandlers handlers.val.toList
  tell [← mkExpr sr (.Block ([catchers] ++ handlerStmts) (some tryLabel) [] none)]

-- ═══════════════════════════════════════════════════════════════════════════════
-- Function / Class / Module — reads NodeInfo directly
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Rewrite identifiers in a precondition expression: each declared parameter name
    `x` becomes the input name `$in_x`. Laurel `requires` clauses are evaluated in
    the procedure's INPUT scope (where params are named `$in_x`), not the body scope
    (where they are copied to locals `x`). -/
partial def renameParamsToInputs (paramNames : List String) (e : StmtExprMd) : StmtExprMd :=
  let rw := renameParamsToInputs paramNames
  let rwOpt := fun (o : Option StmtExprMd) => o.map rw
  let rwList := fun (l : List StmtExprMd) => l.map rw
  let rwVar := fun (v : VariableMd) => match v.val with
    | .Local name =>
      if paramNames.contains name.text then { v with val := .Local { name with text := s!"{pythonGeneratedPrefix}in_{name.text}" } } else v
    | .Field t fn => { v with val := .Field (rw t) fn }
    | .ArrayElement a i => { v with val := .ArrayElement (rw a) (rw i) }
    | .Declare _ | .Stack _ => v
  let rwVarList := fun (l : List VariableMd) => l.map rwVar
  let val := match e.val with
    | .Var v => .Var (rwVar { val := v, source := e.source }).val
    | .IfThenElse c t el => .IfThenElse (rw c) (rw t) (rwOpt el)
    | .Block ss l invs dec => .Block (rwList ss) l (rwList invs) (rwOpt dec)
    | .Assign ts v => .Assign (rwVarList ts) (rw v)
    | .PureFieldUpdate t fn nv => .PureFieldUpdate (rw t) fn (rw nv)
    -- `typeArgs` preserved: they are a resolution output on the Laurel side, and this
    -- rewriter only rebuilds the argument list.
    | .Call r c args tyArgs => .Call (rwOpt r) c (rwList args) tyArgs
    | .ReferenceEquals l r => .ReferenceEquals (rw l) (rw r)
    | .AsType t ty => .AsType (rw t) ty
    | .IsType t ty => .IsType (rw t) ty
    | .Old v => .Old (rw v)
    | .Fresh v => .Fresh (rw v)
    | .Assert c s co => .Assert (rw c) s co
    | .Assume c => .Assume (rw c)
    | .Return v => .Return (rwList v)
    | other => other
  { e with val }

private partial def buildProcInputs (aliases : Std.HashMap String HighType) (sig : FuncSig) : List Parameter :=
  sig.laurelDeclInputs.map fun (lId, pTy) =>
    { name := { text := s!"{pythonGeneratedPrefix}in_{lId.text}", uniqueId := none }, type := mkTypeDefault (pythonTypeToHighType aliases pTy) }

private partial def buildProcOutputs (aliases : Std.HashMap String HighType) (sig : FuncSig) : List Parameter :=
  -- LaurelResult is typed by the user-declared return type: the frontend trusts the
  -- annotation and the coercion mechanism reconciles the body's Any-valued expressions
  -- with it at the `return e` assignment.
  -- Exception: a `-> None` return maps to `.TVoid`, which Laurel→Core renders as a `bool`
  -- placeholder; but `return None` assigns `from_None : Any` to LaurelResult, and `bool := Any`
  -- fails the Core type-checker. Since `None` is a value (`from_None`) in the Any model, type
  -- the result `Any`.
  let retHigh := pythonTypeToHighType aliases sig.returnType
  let resultTy := match retHigh with | .TVoid => HighType.UserDefined { text := "Any" } | t => t
  [{ name := rtLaurelResult, type := mkTypeDefault resultTy },
   { name := rtMaybeExcept, type := mkTypeDefault (.UserDefined { text := "Error" }) }]

private partial def buildParamCopies (aliases : Std.HashMap String HighType) (sig : FuncSig) : List StmtExprMd :=
  sig.laurelDeclInputs.map fun (lId, pTy) =>
    mkLocalDeclDefault lId (mkTypeDefault (pythonTypeToHighType aliases pTy))
      (some (mkExprDefault (.Var (.Local { text := s!"{pythonGeneratedPrefix}in_{lId.text}", uniqueId := none }))))

private partial def buildLocalDecls (aliases : Std.HashMap String HighType) (sig : FuncSig) : List StmtExprMd :=
  sig.laurelLocals.map fun (lId, lTy) =>
    mkLocalDeclDefault lId (mkTypeDefault (pythonTypeToHighType aliases lTy)) none

private partial def nestedCaptures (outer nested : FuncSig) : List String :=
  let outerOwned := (outer.laurelDeclInputs.map (·.1.text) ++
    outer.laurelOwnLocals.map (·.1.text)).eraseDups
  let nestedOwned := (nested.laurelDeclInputs.map (·.1.text) ++
    nested.laurelOwnLocals.map (·.1.text)).eraseDups
  let nestedReads := (nested.laurelLocals.map (·.1.text) ++
    nested.laurelDefaultConstReads.map (·.text)).eraseDups
  nestedReads.filter fun name => outerOwned.contains name && !nestedOwned.contains name

private partial def definitionsUnderControlFlow
    (stmts : List (StrataPython.stmt ResolvedAnn)) (insideControl : Bool := false) : List String :=
  stmts.flatMap fun stmt => match stmt with
    | .FunctionDef _ name _ _ _ _ _ _ | .AsyncFunctionDef _ name _ _ _ _ _ _ =>
      if insideControl then [name.val] else []
    | .If _ _ body orelse | .While _ _ body orelse =>
      definitionsUnderControlFlow body.val.toList true ++
        definitionsUnderControlFlow orelse.val.toList true
    | .For _ _ _ body orelse _ | .AsyncFor _ _ _ body orelse _ =>
      definitionsUnderControlFlow body.val.toList true ++
        definitionsUnderControlFlow orelse.val.toList true
    | .Try _ body handlers orelse finalbody | .TryStar _ body handlers orelse finalbody =>
      definitionsUnderControlFlow body.val.toList true ++
        handlers.val.toList.flatMap (fun h => match h with
          | .ExceptHandler _ _ _ hb => definitionsUnderControlFlow hb.val.toList true) ++
        definitionsUnderControlFlow orelse.val.toList true ++
        definitionsUnderControlFlow finalbody.val.toList true
    | .With _ _ body _ | .AsyncWith _ _ body _ =>
      definitionsUnderControlFlow body.val.toList true
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun case => match case with
        | .mk_match_case _ _ _ caseBody =>
          definitionsUnderControlFlow caseBody.val.toList true
    | _ => []

/-- Names declared `nonlocal` anywhere in a statement (recursing into nested
    control-flow blocks, NOT into nested function definitions — their nonlocals
    are checked when they are themselves lifted). -/
private partial def collectNonlocalNames (stmt : StrataPython.stmt ResolvedAnn) : List String :=
  match stmt with
  | .Nonlocal _ names => names.val.toList.map (·.val)
  | .If _ _ body orelse | .While _ _ body orelse =>
    body.val.toList.flatMap collectNonlocalNames ++ orelse.val.toList.flatMap collectNonlocalNames
  | .For _ _ _ body orelse _ | .AsyncFor _ _ _ body orelse _ =>
    body.val.toList.flatMap collectNonlocalNames ++ orelse.val.toList.flatMap collectNonlocalNames
  | .Try _ body handlers orelse finalbody | .TryStar _ body handlers orelse finalbody =>
    body.val.toList.flatMap collectNonlocalNames ++
      handlers.val.toList.flatMap (fun h => match h with
        | .ExceptHandler _ _ _ hb => hb.val.toList.flatMap collectNonlocalNames) ++
      orelse.val.toList.flatMap collectNonlocalNames ++
      finalbody.val.toList.flatMap collectNonlocalNames
  | .With _ _ body _ | .AsyncWith _ _ body _ => body.val.toList.flatMap collectNonlocalNames
  | .Match _ _ cases =>
    cases.val.toList.flatMap fun case => match case with
      | .mk_match_case _ _ _ caseBody => caseBody.val.toList.flatMap collectNonlocalNames
  | _ => []

private partial def splitPreconditions (body : List (StrataPython.stmt ResolvedAnn))
    : List (StrataPython.stmt ResolvedAnn) × List (StrataPython.stmt ResolvedAnn) :=
  body.span fun s => match s with | .Assert _ _ _ => true | _ => false

partial def translateFunction (sig : FuncSig) (body : Array (StrataPython.stmt ResolvedAnn))
    (sr : SourceRange) (enclosingSigs : List FuncSig := []) : TransM Procedure := do
  let nestedDefs := body.toList.filterMap fun stmt => match stmt with
    | .FunctionDef ann _ _ nestedBody decorators _ _ _ => match ann.info with
      | .funcDecl nestedSig => some (nestedSig, nestedBody.val, decorators.val, ann.sr)
      | _ => none
    | .AsyncFunctionDef ann _ _ nestedBody decorators _ _ _ => match ann.info with
      | .funcDecl nestedSig => some (nestedSig, nestedBody.val, decorators.val, ann.sr)
      | _ => none
    | _ => none
  let conditionalDefs := definitionsUnderControlFlow body.toList
  unless conditionalDefs.isEmpty do
    throw (.unsupportedConstruct
      s!"nested function definitions under control flow are not yet supported: {", ".intercalate conditionalDefs.eraseDups}")
  let nestedNames := nestedDefs.map (fun (nestedSig, _, _, _) => nestedSig.laurelName.text)
  let duplicateNames := nestedNames.filter (fun name => nestedNames.count name > 1) |>.eraseDups
  unless duplicateNames.isEmpty do
    throw (.unsupportedConstruct
      s!"redefinition of nested function(s) is not yet supported: {", ".intercalate duplicateNames}")
  -- Classify each nested definition's captures: read-only value captures of the
  -- IMMEDIATE enclosing function lift as synthesized trailing parameters; every
  -- other capture form rejects loudly, each with its own diagnostic below.
  let mut nestedCaptureInputs : List (String × SourceRange × List (Identifier × PythonType)) := []
  for (nestedSig, nestedBody, decorators, nestedSr) in nestedDefs do
    unless decorators.isEmpty do
      throw (.unsupportedConstruct
        s!"decorated nested function '{nestedSig.laurelName.text}' is not yet supported")
    let nonlocalWrites := nestedBody.toList.flatMap collectNonlocalNames
    unless nonlocalWrites.isEmpty do
      throw (.unsupportedConstruct
        s!"nested function '{nestedSig.laurelName.text}' declares nonlocal binding(s): {", ".intercalate nonlocalWrites.eraseDups}; mutable captures are not yet supported")
    let immediateCaptures := nestedCaptures sig nestedSig
    -- `*args` + capture: `laurelDeclInputs` declares a vararg input, but
    -- `FuncSig.matchArgs` emits no positional value for it, so appending the
    -- capture arguments would hand the Core arity check one argument too few
    -- (an internal error instead of a diagnostic). Reject the combination.
    if nestedSig.varargName.isSome && !immediateCaptures.isEmpty then
      throw (.unsupportedConstruct
        s!"nested function '{nestedSig.laurelName.text}' combines *args with enclosing binding capture(s): {", ".intercalate immediateCaptures}; not yet supported")
    let defaultReads := nestedSig.laurelDefaultConstReads.map (·.text)
    let defaultCaptures := immediateCaptures.filter defaultReads.contains
    unless defaultCaptures.isEmpty do
      throw (.unsupportedConstruct
        s!"nested function '{nestedSig.laurelName.text}' reads enclosing binding(s) in default argument(s): {", ".intercalate defaultCaptures}; Python evaluates defaults at definition time, which this lowering cannot preserve")
    let ancestorCaptures := (enclosingSigs.flatMap fun enclosingSig =>
      nestedCaptures enclosingSig nestedSig).eraseDups.filter fun name =>
        !immediateCaptures.contains name
    unless ancestorCaptures.isEmpty do
      throw (.unsupportedConstruct
        s!"nested function '{nestedSig.laurelName.text}' captures enclosing binding(s): {", ".intercalate ancestorCaptures}")
    -- Type each captured name from the immediate enclosing binding.
    let enclosingBindings := sig.laurelDeclInputs ++ sig.laurelLocals
    let capturePairs := immediateCaptures.filterMap fun name =>
      (enclosingBindings.find? fun (bid, _) => bid.text == name).map fun (bid, ty) => (bid, ty)
    nestedCaptureInputs := nestedCaptureInputs ++ [(nestedSig.laurelName.text, nestedSr, capturePairs)]
  let nestedTargets := nestedDefs.map fun (nestedSig, _, _, nestedSr) =>
    let callee : Identifier := {
      text := s!"{sig.laurelName.text}$nested${nestedSr.start.byteIdx}${nestedSig.laurelName.text}"
      uniqueId := none }
    let captureArgs := (nestedCaptureInputs.find? fun (name, defSr, _) =>
      name == nestedSig.laurelName.text && defSr == nestedSr).map (·.2.2.map (·.1)) |>.getD []
    ({ pythonName := nestedSig.laurelName.text, definitionRange := nestedSr, callee, captureArgs } : NestedFunctionTarget)
  pushNestedFunctionTargets nestedTargets
  pushScopeBindings ((sig.laurelDeclInputs.map (·.1.text)) ++ (sig.laurelLocals.map (·.1.text)))
    sig.captureInputNames
  let aliases := (← get).typeAliases
  let inputs := buildProcInputs aliases sig
  let outputs := buildProcOutputs aliases sig
  let paramCopies := buildParamCopies aliases sig
  let localDecls := buildLocalDecls aliases sig
  let (preAsserts, restBody) := splitPreconditions body.toList
  let paramNames := sig.laurelDeclInputs.map (·.1.text)
  let preconditions ← preAsserts.mapM fun s => match s with
    | .Assert _ test _ => do pure ({ condition := renameParamsToInputs paramNames (← translateExpr test) } : Condition)
    | _ => throw (.internalError "non-Assert statement in precondition prefix")
  let bodyStmts ← execWriter restBody
  let bodyBlock ← mkExpr sr (.Block (paramCopies ++ localDecls ++ bodyStmts) (some bodyLabel) [] none)
  -- There is no Procedure metadata field: the source range lives on the proc name's
  -- `.source`. The pass that separates user procs from prelude reads it; without it every
  -- user proc looks like prelude and nothing is verified.
  let procName := { sig.laurelName with source := sourceRangeToMd (← get).filePath sr }
  let proc : Procedure := {
    name := procName
    inputs, outputs, preconditions
    decreases := none
    -- Field-mutating procs need `modifies *` (wildcardModifies) so the modifies-clause pass
    -- emits no frame condition; an empty modifies clause would impose a "heap unchanged"
    -- obligation that contradicts the writes. Postconditions stay empty — the declared return
    -- type lives on the output param.
    body := .Opaque [] (some bodyBlock) (ModifiesGroup.wildcard (sourceRangeToMd (← get).filePath sr))
  }
  popScopeBindings
  for (nestedSig, nestedBody, _, nestedSr) in nestedDefs do
    let some target := nestedTargets.find? (fun target =>
        target.pythonName == nestedSig.laurelName.text && target.definitionRange == nestedSr)
      | throw (.internalError s!"missing lifted target for nested function '{nestedSig.laurelName.text}'")
    let capturePairs := (nestedCaptureInputs.find? fun (name, defSr, _) =>
      name == nestedSig.laurelName.text && defSr == nestedSr).map (·.2.2) |>.getD []
    let liftedSig := { nestedSig.withValueCaptureInputs capturePairs with
      name := PythonIdentifier.builtin target.callee.text
      className := none }
    let nestedProc ← translateFunction liftedSig nestedBody nestedSr (sig :: enclosingSigs)
    modify fun s => { s with liftedProcedures := s.liftedProcedures ++ [nestedProc] }
  popNestedFunctionTargets
  pure proc

partial def translateClass (name : PythonIdentifier) (attributes : List (PythonIdentifier × PythonType))
    (methods : List FuncSig) (body : Array (StrataPython.stmt ResolvedAnn))
    : TransM (TypeDefinition × List Procedure) := do
  let methodNames := methods.map (·.name.toLaurel.text)
  let duplicateMethods := methodNames.filter (fun methodName => methodNames.count methodName > 1) |>.eraseDups
  unless duplicateMethods.isEmpty do
    throw (.unsupportedConstruct
      s!"redefinition of class method(s) is not yet supported: {", ".intercalate duplicateMethods}")
  -- Composite fields keep their USER-DECLARED type. The Python frontend trusts user
  -- annotations; the coercion mechanism handles impedance (e.g. boxing to `Any` where a
  -- value context demands it). The box protocol stores/loads each field at its declared
  -- type (`Box..<T>`), so a field read synthesizes that type — `e ⇒ &{…l:A_l…} ⊢ e.l ⇒ A_l`.
  -- Field annotations resolve through the module-level type aliases, exactly as parameter,
  -- output, and local annotations do in `translateFunction`. An empty map would leave an
  -- aliased field type (`x: MyInt` where `MyInt = int`) as a phantom `UserDefined "MyInt"`.
  let aliases := (← get).typeAliases
  let laurelFields := attributes.map fun (fId, fTy) =>
    ({ name := fId.toLaurel, isMutable := true, type := mkTypeDefault (pythonTypeToHighType aliases fTy) } : Field)
  let procResults ← body.toList.mapM fun stmt => match stmt with
    | .FunctionDef ann _ _ fbody _ _ _ _ => match ann.info with
      | .funcDecl sig => do pure (some (← translateFunction sig fbody.val ann.sr))
      | _ => pure none
    | .AsyncFunctionDef ann _ _ fbody _ _ _ _ => match ann.info with
      | .funcDecl sig => do pure (some (← translateFunction sig fbody.val ann.sr))
      | _ => pure none
    | _ => pure none
  let procs := procResults.filterMap id
  -- Synthesize a default `Class@__init__` if the class defines none. Every `C(...)`
  -- instantiation (classNew) emits a call to `C@__init__`; without a definition that
  -- call fails to elaborate (lookupFuncSig miss) and takes the whole caller down. The
  -- default ctor takes only `self : Class`, has empty body + the standard Any/Error outputs.
  let initName := s!"{name.toLaurel.text}@__init__"
  let hasInit := procs.any (fun p => p.name.text == initName)
  let procs := if hasInit then procs else
    -- The default init takes NO inputs: Resolution's synthesized `initSig` for a class
    -- with no `__init__` has no receiver slot, so `classNew` emits `Class@__init__()`
    -- with zero args. The proc decl must match that arity (a `self` input would make the
    -- Core call-arity check fail: "input length and args length mismatch").
    let defaultInit : Procedure := {
      name := { text := initName, uniqueId := none }
      inputs := []
      outputs := [{ name := rtLaurelResult, type := mkTypeDefault (.UserDefined { text := "Any" }) },
                  { name := rtMaybeExcept, type := mkTypeDefault (.UserDefined { text := "Error" }) }]
      preconditions := []
      decreases := none
      body := .Opaque [] (some (mkExprDefault (.Block [] none [] none))) (ModifiesGroup.wildcard .unknown) }
    procs ++ [defaultInit]
  let ct : CompositeType := { name := name.toLaurel, extending := [], fields := laurelFields, instanceProcedures := [] }
  pure (.Composite ct, procs)

partial def translateModule (program : ResolvedPythonProgram) : TransM Strata.Laurel.LaurelProgram := do
  -- Collect module-level assignment type-aliases: `MyInt = int` where the RHS is a
  -- type-name expression. These resolve annotations like `x: MyInt` to the aliased
  -- type rather than a phantom `UserDefined` composite. (Only bare `Name = <typeExpr>`
  -- at module level; the RHS is interpreted via `pythonTypeToHighType` itself.)
  let aliases : Std.HashMap String HighType := program.stmts.toList.foldl (init := {}) fun m stmt =>
    match stmt with
    | .Assign _ targets value _ =>
      match targets.val.toList with
      | [.Name _ tn _] =>
        -- RHS is a resolved type-name expr (`expr ResolvedAnn`); map its name string
        -- through the same builtin table `pythonTypeToHighType` uses for `.Name`.
        match value with
        | .Name _ rn _ =>
          let ty := pythonTypeToHighType {} (.Name SourceRange.none ⟨SourceRange.none, rn.val⟩ (.Load SourceRange.none))
          m.insert tn.val ty
        | _ => m
      | _ => m
    | _ => m
  -- Seed imported names that resolve to a non-type (function/overload/variable) as opaque
  -- `Unknown`, so a type-annotation use of such a name lowers to `Unknown` (which
  -- `resolveHighType` tolerates) instead of a `.UserDefined` name (which it hard-errors on,
  -- "resolves to variable"). Assignment-aliases above win on key collision (seed `Unknown`
  -- first, then the alias fold result overrides).
  let aliases := program.nonTypeImports.foldl (init := aliases) fun m n =>
    if m.contains n then m else m.insert n HighType.Unknown
  modify fun s => { s with typeAliases := aliases }
  let init : List Procedure × List TypeDefinition × List (StrataPython.stmt ResolvedAnn) := ([], [], [])
  let (procedures, types, otherStmts) ← program.stmts.toList.foldlM (fun (procs, tys, others) stmt => do
    match stmt with
    | .FunctionDef ann _ _ body _ _ _ _ => match ann.info with
      | .funcDecl sig =>
        let proc ← translateFunction sig body.val ann.sr
        pure (procs ++ [proc], tys, others)
      | _ => pure (procs, tys, others)
    | .AsyncFunctionDef ann _ _ body _ _ _ _ => match ann.info with
      | .funcDecl sig =>
        let proc ← translateFunction sig body.val ann.sr
        pure (procs ++ [proc], tys, others)
      | _ => pure (procs, tys, others)
    | .ClassDef ann _ _ _ body _ _ => match ann.info with
      | .classDecl name fields methods =>
        let (td, ms) ← translateClass name fields methods body.val
        pure (procs ++ ms, tys ++ [td], others)
      | _ => pure (procs, tys, others)
    | other => pure (procs, tys, others ++ [other])
  ) init
  let procedures ← if otherStmts.isEmpty then pure procedures
    else do
      let sr : SourceRange := default
      let nameId := rt "__name__"
      let nameDecl ← mkLocalDecl sr nameId (mkTypeDefault .TString) (some (mkExprDefault (.LiteralString "__main__")))
      let localDecls := program.moduleLocals.map fun (lId, lTy) =>
        mkLocalDeclDefault lId.toLaurel (mkTypeDefault (pythonTypeToHighType aliases lTy)) none
      let bodyStmts ← execWriter otherStmts
      let bodyBlock ← mkExpr sr (.Block ([nameDecl] ++ localDecls ++ bodyStmts) (some bodyLabel) [] none)
      let mainOutputs : List Parameter :=
        [{ name := rtLaurelResult, type := mkTypeDefault (.UserDefined { text := "Any" }) },
         { name := rtMaybeExcept, type := mkTypeDefault (.UserDefined { text := "Error" }) }]
      let mainName := { (rt "__main__") with source := sourceRangeToMd (← get).filePath sr }
      -- This synthetic `__main__` wrapper is the program's entry point for concrete
      -- interpretation. The marker decides how GlobalParameterization lowers file-scope
      -- globals: an interpret entry declares them as body-prologue locals initialized
      -- from their declaration initializers, while any other procedure receives them as
      -- parameters. `__main__` has no caller to pass a heap, so it must be the former.
      let mainProc : Procedure := { name := mainName, inputs := [], outputs := mainOutputs, preconditions := [], decreases := none, body := .Opaque [] (some bodyBlock) (ModifiesGroup.wildcard (sourceRangeToMd (← get).filePath sr)), isInterpretEntry := true }
      pure (procedures ++ [mainProc])
  let procedures := procedures ++ (← get).liftedProcedures
  return { staticProcedures := procedures, staticFields := [], types, constants := [] }

end -- mutual

-- ═══════════════════════════════════════════════════════════════════════════════
-- Runner
-- ═══════════════════════════════════════════════════════════════════════════════

/-- Entry point: translates a resolved Python program to a Laurel program.
    Returns the Laurel program and final translator state, or a `TransError`. -/
def runTranslation (program : ResolvedPythonProgram)
    (filePath : String := "")
    : Except TransError (Strata.Laurel.LaurelProgram × TransState) :=
  (translateModule program).run.run { filePath := filePath } |>.map fun ((prog, _stmts), state) => (prog, state)

end -- public section
end StrataPython.Translation
