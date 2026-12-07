/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert
public import Strata.Languages.Core.InterpreterCFG
public import Strata.Languages.Core.InterpreterEval
public import StrataDyn.Exec.Sem
public import Strata.Languages.Core.ProgramEval
import StrataDyn.Env.WF
import Strata.DL.Lambda.LExprTraversal

set_option autoImplicit false

/-!
# Running a converted procedure on Core's CFG interpreter

`Exec.run c f inputs oracle` runs the procedure of the Dyn function `f` of the converted module
`c` (`StrataDyn/Lower/Convert.lean`) on Core's call-aware CFG interpreter
(`Core.runCoreInterpCFG`) under `Exec.TapeM`, the concrete `EvalM` instance following the Dyn
engine's oracle, and reports what the run did: the value of the output parameter when it
finished, the label of the assertion it failed on, that its fuel ran out, or why else it
stopped.

The oracle answers the choices as `Strata.Dyn.Exec.runPrepared`'s does: the `i`th choice of a
primitive draws the number `oracle i`, read as the Dyn vocabulary reads it (`core.chooseBool` is
`pickBelow k 1 == 1`, `core.chooseInt` is `intOfNat k`).  `convert` turns each `chooseInt` and
`chooseBool` into the havoc of a `bool` or `int` local and keeps the instructions in order, so a
run of the converted procedure draws the same tape, draw for draw, as a run of the demoted Dyn
module, and the differential tests compare the two sides on the same tape.  A choice of any
other type, the wrapper's output below, takes `EvalM`'s default and draws nothing.

The inputs are Core expressions, written without type annotations.  Core's evaluator needs every
operator annotated with its instance, so the run goes through a wrapper procedure, `runnerName`:
one block that declares one local per input, initialised with it, one per state local of the
converted module (`Converted.state`), initialised with its initial value unless `state` gives
another, and one for the result, with any value (the procedure's `out` argument must exist before
the call; `Exec.anyValue`, which draws nothing from the tape), then calls the procedure, the state
locals `inout`, and finishes.  The result carries the state locals' final values.  The wrapper is
type checked by Core's own checker as one more procedure of the program, which annotates the
inputs, and runs from an empty store at Core's factory for the program
(`Program.factoryBeforeProcedure`), adjusted so that maps run (`Exec.runFactory`, below).
A false assertion halts the run, and a false assumption stops it as infeasible (`blocked`), as
Dyn's engine's does.

A loop head starts by asserting its invariants on the state it is entered in: the program's own
commands, which the run executes.  Dyn's engine skips a loop invariant (`base.loopInvariant`), so
on an input where every invariant holds the two runs agree, and on one where an invariant is
false only this run stops, there.  The run executes its own view of each procedure
(`Exec.instrumented`): each head's assertions labelled where they are, so that a stop at one is
told from a failed assertion of another procedure with the same label; a procedure without a
body runs as its contract, its outputs chosen, its postconditions assumed.  Core's evaluator decides no quantifier, so the run
makes each universal quantifier over the integers a call of a function of its factory
(`Exec.forallName`), which decides it by finitely many instances where the bound variable is used
only as the threading of the heap uses it: in constructor applications, as the key of a map read, and
compared with `==` or an integer comparison (`forallEval`).  Then the body is the same at two
integers that compare alike with each integer literal of the body, the store's values
substituted, so one integer of each such class decides it.  Another quantifier does not
evaluate, and the run stops there (`halted`), which is no successful check.  And a local the procedure declares
ahead without a value (`Converted.ahead`), which is assigned before it is read, is declared with
the placeholder the program was type checked with, or, if its type has none, `false` or `0` for
a `bool` or an `int`: a choice of it would draw a number from the tape that the Dyn side does
not draw, or be one Core's interpreter cannot make.

## Maps: a workaround in the run's factory

Core's CFG interpreter does not hold a `Map` as a runtime value: `Lambda.LExpr.isValue` admits
constants, closed lambdas and constructor applications, and Core's `mapConst` and `update` are
uninterpreted non-constructors, so the `init` of a map local stops with
`expressionDidNotEvaluate`, and a choice of a map has no default.  Nothing in Strata changes
that yet.  The run therefore uses a factory of its own (`Exec.runFactory`), in which a map is a
term in a canonical form: `mapConst(d)` under writes `$dyn.mapPut(m, k, v)` (`Exec.putName`),
both constructors, the keys in one order, each once, and no value the default.  `update`
evaluates to that form and `select` reads it.  So two equal maps are one term, and Core's
equality, which compares constructor applications as terms, is the maps' equality, wherever it
compares maps: `==`, a key of a map read, membership, a quantifier's instances.  What this buys
and costs:

* a module whose state is maps runs, from the state variables' initial values or those
  `state` gives, and the result carries their final values, each map as `update`s over
  `mapConst` in the canonical order, which Core's type checker takes as another run's input;
* a map's keys are integers, strings, references, the run's sequences and constructors of such:
  the run writes no key that is or holds a map or a literal of a sequence or a map, and stops;
* an `update` is evaluated only where Core decides the new key's equality with each written key
  and the value's with the default, and only of a map whose keys are of a type with infinitely
  many values: of a map keyed by `bool`, two maps that agree at both keys may have different
  defaults, and the form would not be canonical.  Elsewhere the run stops;
* a chosen map is `EvalM`'s default, the constant map, not an arbitrary one;
* the soundness and completeness theorems of Core's interpreter are stated for Core's factory,
  not this one, so a run here is test evidence only;
* the fix that belongs in Strata is to make map spines values (`isValue`), give a map a default,
  and interpret `select` in Core's factory; then `Exec.runFactory` goes;
* a map literal (`LConst.mapConst`) in an input or a state local's value stays a literal: `select`
  reads it by its own evaluator, or as the run's map it denotes, and `update` writes that map.
  Core decides no equality of two literals, nor of a literal and a run's map, and the run stops
  at one;
* sequences are handled as maps are: `Sequence.empty` and `Sequence.build` are constructors,
  and `Sequence.length`, `select`, `update` and `contains` are evaluated on their spines.  A sequence
  literal (`LConst.sequenceConst`) in an input or a state local's value is made the spine that
  builds it, its elements that are sequences too and the others, maps among them, left as they
  are (`Exec.sequenceSpines`): a sequence built in the run and one given compare alike.  A sequence literal inside a map literal, a constant, is read by
  the same operations, and written by rebuilding it as a spine.  Membership,
  `Sequence.contains`, is Core's equality against each element, on either form: Core's run goes
  on where the Dyn side stops, since the Dyn rule of `core.seqContains` is a gap.
-/

namespace Strata.Dyn.Convert

open Lambda Imperative

public section

/-- What a run of a converted procedure did. -/
inductive Exec.Result where
  /-- The procedure finished with this value in its output parameter, and these values in the
  state locals. -/
  | returned (out : Core.Expression.Expr) (state : List (String × Core.Expression.Expr))
  /-- The run halted on the false assertion labelled `label`. -/
  | assertionFailed (label : String)
  /-- The run stopped at the false assumption labelled `label`: the path is infeasible, and the
  run stands for no behaviour, as Dyn's engine's run that blocks there. -/
  | blocked (label : String)
  /-- The run did not finish within its fuel. -/
  | exhausted
  /-- The run stopped otherwise: a stuck command, an unsupported choice. -/
  | halted (why : String)
deriving Repr

/-- `EvalM` following an oracle: the oracle, and the number of choices drawn so far. -/
abbrev Exec.TapeM := ReaderT (Nat → Nat) (StateT Nat Core.EvalM)

/-- The next number of the oracle. -/
def Exec.draw : Exec.TapeM Nat := do
  let oracle ← read
  let drawn ← getModify (· + 1)
  return oracle drawn

/-- The source location of an expression the runner writes. -/
abbrev execLoc : _root_.ExprSourceLoc := _root_.ExprSourceLoc.synthesized "dyn.exec"

/-- `EvalM`'s effects, with a choice of `bool` or `int` answered by the oracle as the Dyn
vocabulary's `chooseBool` and `chooseInt` are. -/
instance : InterpEffects Core.Expression Exec.TapeM where
  choose fac store ty :=
    match Lambda.LTy.toMonoType? ty with
    | some (.tcons "bool" []) => do
      return .boolConst execLoc ((Strata.Dyn.Exec.pickBelow (← Exec.draw) 1).val == 1)
    | some (.tcons "int" []) => do
      return .intConst execLoc (Strata.Dyn.Exec.intOfNat (← Exec.draw))
    | _ => liftM (InterpEffects.choose (m := Core.EvalM) fac store ty)
  emit ev := liftM (InterpEffects.emit (m := Core.EvalM) ev)

private def intE (n : Int) : Core.Expression.Expr := .intConst execLoc n

/-- The operator and the arguments of an application, its annotations aside. -/
private partial def spine (e : Core.Expression.Expr) (args : List Core.Expression.Expr := []) :
    Option (String × List Core.Expression.Expr) :=
  match e with
  | .app _ f a => spine f (a :: args)
  | .op _ o _ => some (o.name, args)
  | _ => none

/-- The elements of a sequence value, a literal or `Sequence.build`s over `Sequence.empty`, then
`rest`. -/
private partial def elements (s : Core.Expression.Expr) (rest : List Core.Expression.Expr := []) :
    Option (List Core.Expression.Expr) :=
  match s with
  | .const m (.sequenceConst _ es) => some (es.toList.map (.const m ·) ++ rest)
  | _ => match spine s with
    | some ("Sequence.empty", []) => some rest
    | some ("Sequence.build", [s', v]) => elements s' (v :: rest)
    | _ => none

/-- The spine of `Sequence.build`s over `Sequence.empty` that makes the sequence literal `c`, its
operators annotated with their types as Core's type checker annotates them, its elements that
are sequences spines too and the others literals; any other constant as it is. -/
private partial def sequenceSpine (c : Lambda.LConst) : Core.Expression.Expr :=
  match c with
  | .sequenceConst a ⟨xs⟩ =>
    let et := a.toMonoTy
    let seq := Core.seqTy et
    let build : Core.Expression.Expr :=
      .op execLoc ⟨"Sequence.build", ()⟩ (some (.arrow seq (.arrow et seq)))
    xs.foldl (init := .op execLoc ⟨"Sequence.empty", ()⟩ (some seq)) fun s x =>
      .app execLoc (.app execLoc build s) (sequenceSpine x)
  | c => .const execLoc c

/-- `e` with each sequence literal made its spine (`sequenceSpine`). -/
def Exec.sequenceSpines (e : Core.Expression.Expr) : Core.Expression.Expr :=
  (Lambda.LExpr.Traversal.applyOnceDFS (ω := List Empty) .preorder (fun
    | .const _ c@(.sequenceConst ..) => (some (sequenceSpine c), [])
    | _ => (none, [])) e).1

/-- The sequence value `s` with `v` as its element `fromEnd` places before the last: the same
applications with one argument replaced, so that the result keeps the annotations Core's
type checker gave `s`, without which the interpreter rejects a value; a literal is made its
spine first. -/
private partial def replaced (s : Core.Expression.Expr) (fromEnd : Nat)
    (v : Core.Expression.Expr) : Option Core.Expression.Expr :=
  match s, fromEnd with
  | .const _ c@(.sequenceConst ..), k => replaced (sequenceSpine c) k v
  | .app m (.app m' build rest) _, 0 => some (.app m (.app m' build rest) v)
  | .app m (.app m' build rest) x, k + 1 =>
    (replaced rest k v).map fun rest => .app m (.app m' build rest) x
  | _, _ => none

/-- The name of the constructor of the run's maps: a map with one key written, over a map. -/
def Exec.putName : String := "$dyn.mapPut"

/-- A map value of the run: its base, `mapConst(d)`, and its writes in key order, each key once
and no value the default `d`; built by `Exec.putName` over the base. -/
private partial def canonical? (m : Core.Expression.Expr)
    (above : List (Core.Expression.Expr × Core.Expression.Expr) := []) :
    Option (Core.Expression.Expr × List (Core.Expression.Expr × Core.Expression.Expr)) :=
  match spine m with
  | some ("mapConst", [_]) => some (m, above)
  | some (n, [m', k, v]) => if n == Exec.putName then canonical? m' ((k, v) :: above) else none
  | _ => none

/-- Whether the key `k` is in the shape the run's maps take, at the factory `F`: an integer, a
string or a Boolean constant, or a constructor applied to such keys: a reference, or a sequence
as the run builds one, `Sequence.build`s over `Sequence.empty`.  Two such keys Core finds equal
are one term, so their order (`keyCompare`) is one; a map, or a literal of a sequence or a map,
has several terms, and a key holding one is not taken. -/
private partial def structuralKey (F : Lambda.Factory Core.CoreLParams) (k : Core.Expression.Expr) :
    Bool :=
  match k with
  | .const _ (.intConst _) | .const _ (.strConst ..) | .const _ (.boolConst _) => true
  | _ => match spine k with
    | some (head, args) =>
      !["mapConst", Exec.putName].contains head &&
        (F.get? head).any (·.isConstr) && args.all (structuralKey F)
    | none => false

/-- The default of a run's map base `mapConst(d)`. -/
private def default? (base : Core.Expression.Expr) : Option Core.Expression.Expr :=
  match spine base with
  | some ("mapConst", [d]) => some d
  | _ => none

/-- The order of a map's writes, on structural keys (`structuralKey`): integers by value, then
strings by carrier and then their elements, then Booleans by value, then constructor applications
by name and then their arguments in turn.  Two keys it finds alike are the same term, which Core
finds equal. -/
private partial def keyCompare (a b : Core.Expression.Expr) : Ordering :=
  let rank : Core.Expression.Expr → Nat
    | .const _ (.intConst _) => 0
    | .const _ (.strConst ..) => 1
    | .const _ (.boolConst _) => 2
    | _ => 3
  match a, b with
  | .const _ (.intConst x), .const _ (.intConst y) => compare x y
  | .const _ (.strConst c x), .const _ (.strConst d y) =>
    if h : c = d then compareOfLessAndEq (h ▸ x) y
    else compare (Strata.Str.Carrier.all.idxOf c) (Strata.Str.Carrier.all.idxOf d)
  | .const _ (.boolConst x), .const _ (.boolConst y) => compare x.toNat y.toNat
  | _, _ => match spine a, spine b with
    | some (f, xs), some (g, ys) =>
      let rec lex : List Core.Expression.Expr → List Core.Expression.Expr → Ordering
        | [], [] => .eq
        | [], _ => .lt
        | _, [] => .gt
        | x :: xs, y :: ys => (keyCompare x y).then (lex xs ys)
      (compare f g).then (lex xs ys)
    | _, _ => compare (rank a) (rank b)

/-- Whether the type `ty` has infinitely many values, as far as `F`'s constructors show: then a
map keyed by it has keys no write covers, so two maps that agree at every key are equal exactly
when their defaults and their writes of other values are.  At most `depth` datatypes deep. -/
private partial def infinite (F : Lambda.Factory Core.CoreLParams) :
    Nat → Lambda.LMonoTy → Bool
  | 0, _ => false
  | depth + 1, ty => match ty with
    | .tcons "int" [] | .tcons "string" [] | .tcons "Sequence" [_] => true
    | .tcons "Map" [k, v] => infinite F depth k && infinite F depth v
    | .tcons name [] => F.toArray.any fun f =>
      f.isConstr && f.typeArgs.isEmpty && f.output == .tcons name [] &&
        f.inputs.any fun (_, t) => t == ty || infinite F depth t
    | _ => false

/-- The run's map with the key `k` written `v` over the run's map `m` (`canonical?`), at the
type `ty` of `update`: the write of `k` dropped from `m`'s, and `(k, v)` placed in key order
unless `v` is the default.  Nothing unless Core decides `k`'s equality with each written key and
`v`'s with the default, `m`'s keys are of a type with infinitely many values, and `k` is a
structural key (`structuralKey`): so two equal maps of the run are the same term, and Core's
equality of map values, which compares them as terms, is the maps' equality. -/
private def put (F : Lambda.Factory Core.CoreLParams) (ty : Lambda.LMonoTy)
    (m k v : Core.Expression.Expr) : Option Core.Expression.Expr := do
  let .tcons "arrow" [_, .tcons "arrow" [keyTy, _]] := ty | none
  guard (infinite F 8 keyTy && structuralKey F k)
  let (base, ws) ← canonical? m
  let d ← default? base
  let rest ← ws.filterM fun (key, _) => (!·) <$> Lambda.LExpr.eql F key k
  let written := if (← Lambda.LExpr.eql F v d) then rest
    else
      let (before, after) := rest.span fun (key, _) => keyCompare key k == .lt
      before ++ (k, v) :: after
  let op : Core.Expression.Expr := .op execLoc ⟨Exec.putName, ()⟩ (some ty)
  return written.foldl (init := base) fun acc (key, val) =>
    .app execLoc (.app execLoc (.app execLoc op acc) key) val

/-- `e` with each run's map written as Core writes a map, `update`s over `mapConst`: a value a
run returns is one Core's type checker takes, as the input of another run. -/
private def asUpdates : Core.Expression.Expr → Core.Expression.Expr
  | .op m o ty => if o.name == Exec.putName then .op m ⟨"update", ()⟩ ty else .op m o ty
  | .app m f a => .app m (asUpdates f) (asUpdates a)
  | .ite m c t f => .ite m (asUpdates c) (asUpdates t) (asUpdates f)
  | .eq m a b => .eq m (asUpdates a) (asUpdates b)
  | .abs m n ty b => .abs m n ty (asUpdates b)
  | .quant m k n ty tr b => .quant m k n ty (asUpdates tr) (asUpdates b)
  | e => e

/-- The map literal `c` as a run's map, at the factory `F`. -/
private def literalMap (F : Lambda.Factory Core.CoreLParams) (c : Lambda.LConst) :
    Option Core.Expression.Expr := do
  let .mapConst ks vs d entries := c | none
  let (kt, vt) := (ks.toMonoTy, vs.toMonoTy)
  let mapTy : Lambda.LMonoTy := .tcons "Map" [kt, vt]
  let base : Core.Expression.Expr :=
    .app execLoc (.op execLoc ⟨"mapConst", ()⟩ (some (.arrow vt mapTy))) (.const execLoc d)
  -- The first entry answers its key: written last.
  entries.foldr (init := some base) fun (k, v) acc => do
    put F (.arrow mapTy (.arrow kt (.arrow vt mapTy))) (← acc) (.const execLoc k) (.const execLoc v)

/-- The value the run's map `m`, or a map literal, holds at `k`: the write of the key Core finds
equal to `k`, or the default where it finds every written key different; nothing where it
decides neither. -/
private def lookup (F : Lambda.Factory Core.CoreLParams) (m k : Core.Expression.Expr) :
    Option Core.Expression.Expr := do
  let m ← match m with
    | .const _ c => literalMap F c
    | m => pure m
  let (base, ws) ← canonical? m
  let d ← default? base
  ws.foldr (init := some d) fun (key, v) rest => do
    if ← Lambda.LExpr.eql F k key then return v else rest

/-- What a sequence operation that is not a constructor gives at sequence values, where it is
defined: an index out of range gives nothing, and the run stops there.  Membership is Core's
equality against each element; the Dyn rule of `core.seqContains` is a gap, so the cased stage
stops where Core's run goes on. -/
private def sequenceEval :
    String → Option (List Core.Expression.Expr → Option Core.Expression.Expr)
  | "Sequence.length" => some fun
    | [s] => (intE ·.length) <$> elements s
    | _ => none
  | "Sequence.select" | "Sequence.select!" => some fun
    | [s, .const _ (.intConst i)] => do if 0 ≤ i then (← elements s)[i.toNat]? else none
    | _ => none
  | "Sequence.update" | "Sequence.update!" => some fun
    | [s, .const _ (.intConst i), v] => do
      let xs ← elements s
      guard (0 ≤ i ∧ i.toNat < xs.length)
      replaced s (xs.length - 1 - i.toNat) v
    | _ => none
  | "Sequence.contains" => some fun
    | [s, x] => (·.foldr (fun e rest => .ite execLoc (.eq execLoc e x) (.boolConst execLoc true) rest)
        (.boolConst execLoc false)) <$> elements s
    | _ => none
  | _ => none

/-- The name of the run's universal quantifier over the integers, a function of the run's
factory (`Exec.runFactory`) applied to the quantifier's body as a function. -/
private def Exec.forallName : String := "$dyn.forallInt"

/-- `e` with each universal quantifier over `int` the application of `Exec.forallName` to its
body as a function, its trigger dropped: Core's evaluator decides no quantifier, but evaluates
the call of a function of its factory. -/
private def Exec.quantifiersAsCalls (e : Core.Expression.Expr) : Core.Expression.Expr :=
  match e with
  | .quant m .all n (some .int) _ b =>
    .app m (.op m ⟨Exec.forallName, ()⟩ (some (.arrow (.arrow .int .bool) .bool)))
      (.abs m n (some .int) (Exec.quantifiersAsCalls b))
  | .quant m k n ty tr b => .quant m k n ty (Exec.quantifiersAsCalls tr) (Exec.quantifiersAsCalls b)
  | .abs m n ty b => .abs m n ty (Exec.quantifiersAsCalls b)
  | .app m f a => .app m (Exec.quantifiersAsCalls f) (Exec.quantifiersAsCalls a)
  | .ite m c t f => .ite m (Exec.quantifiersAsCalls c) (Exec.quantifiersAsCalls t) (Exec.quantifiersAsCalls f)
  | .eq m a b => .eq m (Exec.quantifiersAsCalls a) (Exec.quantifiersAsCalls b)
  | e => e

/-- `e` with each `old x` the identifier under which Core's interpreter keeps the value `x` had
where the call began (`CoreIdent.mkOld`), so that a postcondition the run checks reads it. -/
private def oldAsIdents : Core.Expression.Expr → Core.Expression.Expr
  | e@(.app m f a) => match f, a with
    | .op _ o _, .fvar m' x ty => if o.name == "old" then .fvar m' (Core.CoreIdent.mkOld x.name) ty else e
    | _, _ => .app m (oldAsIdents f) (oldAsIdents a)
  | .ite m c t f => .ite m (oldAsIdents c) (oldAsIdents t) (oldAsIdents f)
  | .eq m a b => .eq m (oldAsIdents a) (oldAsIdents b)
  | .abs m n ty b => .abs m n ty (oldAsIdents b)
  | .quant m k n ty tr b => .quant m k n ty (oldAsIdents tr) (oldAsIdents b)
  | e => e

/-- How a subterm of a quantifier's body depends on its bound variable, `bvar 0`, in the
fragment `forallEval` decides: not at all; the variable itself; a constructor application
holding it; a `select` at such a key; or a formula of those. -/
private inductive Dep where
  | closed | index | ref | selected | formula
  deriving BEq

/-- How the body `e` depends on its bound variable, if it is in the fragment: the variable
occurs only in constructor applications, as the key of a `select` of a map value, and as an
operand of `==` and of the integer comparisons, whose other operands are values or such terms,
under the Boolean connectives and `if`; and no binder occurs.  Then the body's value is the
same at any two integers that compare alike with each integer literal of the body
(`forallPoints`).  An operand that does not depend on the variable must be a value of the
factory `F`, so that the integers it holds are the body's literals. -/
private partial def classify (F : Lambda.Factory Core.CoreLParams) (e : Core.Expression.Expr) :
    Option Dep := do
  let value (d : Dep) (x : Core.Expression.Expr) : Bool :=
    d != .closed || Lambda.LExpr.isValue F x
  match e with
  | .bvar _ 0 => return .index
  | .bvar .. | .abs .. | .quant .. => none
  | .eq _ a b =>
    let (da, db) := (← classify F a, ← classify F b)
    guard ([da, db].all ([.closed, .index, .ref, .selected].contains ·) && value da a && value db b)
    return if da == .closed && db == .closed then .closed else .formula
  | .ite _ c t f =>
    let ds := [← classify F c, ← classify F t, ← classify F f]
    guard (ds.all ([.closed, .selected, .formula].contains ·))
    return if ds.all (· == .closed) then .closed else .formula
  | e =>
    if !Lambda.LExpr.hasBVar e then return .closed
    let some (head, args) := spine e | none
    let ds ← args.mapM (classify F)
    let operands := args.zip ds
    if head == "select" then
      let [(m, .closed), (_, dk)] := operands | none
      guard (Lambda.LExpr.isValue F m && (dk == .index || dk == .ref))
      return .selected
    if ["Int.Le", "Int.Lt", "Int.Ge", "Int.Gt"].contains head then
      guard (operands.all fun (x, d) => [.closed, .index, .selected].contains d && value d x)
      return .formula
    if ["Bool.And", "Bool.Or", "Bool.Implies", "Bool.Not"].contains head then
      guard (ds.all ([.closed, .selected, .formula].contains ·))
      return .formula
    if head == "update" || (F.get? head).any (·.isConstr) then
      guard (operands.all fun (x, d) => [.closed, .index, .ref].contains d && value d x)
      return .ref
    none

/-- The integer literals of `e`, those of map and sequence literals included, added to `acc`. -/
private partial def literals (e : Core.Expression.Expr) (acc : Std.HashSet Int := {}) :
    Std.HashSet Int :=
  let rec ofConst (acc : Std.HashSet Int) : Lambda.LConst → Std.HashSet Int
    | .intConst n => acc.insert n
    | .mapConst _ _ d es => es.foldl (fun acc (k, v) => ofConst (ofConst acc k) v) (ofConst acc d)
    | .sequenceConst _ xs => xs.foldl ofConst acc
    | _ => acc
  match e with
  | .const _ c => ofConst acc c
  | .abs _ _ _ b => literals b acc
  | .quant _ _ _ _ tr b => literals b (literals tr acc)
  | .app _ f a | .eq _ f a => literals a (literals f acc)
  | .ite _ c t f => literals f (literals t (literals c acc))
  | _ => acc

/-- One integer of each class of integers that compare alike with each of `ks`: each of them,
the one after each, and the one before the least; `0` if there are none. -/
private def forallPoints (ks : Std.HashSet Int) : List Int :=
  match ks.toList.mergeSort with
  | [] => [0]
  | k :: rest =>
    -- Sorted, so a repeat is adjacent: `k + 1` is the next literal where they are consecutive.
    let points := (k - 1) :: (k :: rest).flatMap fun k => [k, k + 1]
    points.foldr (init := []) fun p acc => match acc with
      | q :: _ => if p == q then acc else p :: acc
      | [] => [p]

/-- The range `[lo, hi)` a quantifier's body `b` is guarded by, where it reads
`¬(lo ≤ i ∧ i < hi) ∨ P`, `(lo ≤ i ∧ i < hi) → P`, `if lo ≤ i ∧ i < hi then P else true` or
`Q → (if lo ≤ i ∧ i < hi then P else true)` (a free quantifier's form, its definedness `Q` first)
of its bound variable `i`, `lo` and `hi` not mentioning it: outside the range the body holds
whatever `P` and `Q` are. -/
private def rangeGuard? (b : Core.Expression.Expr) : Option (Core.Expression.Expr × Core.Expression.Expr) := do
  let guarded ← match b with
    | .ite _ g _ (.const _ (.boolConst true)) => some g
    | _ => match spine b with
      | some ("Bool.Or", [neg, _]) => match spine neg with
        | some ("Bool.Not", [g]) => some g
        | _ => none
      | some ("Bool.Implies", [_, .ite _ g _ (.const _ (.boolConst true))]) => some g
      | some ("Bool.Implies", [g, _]) => some g
      | _ => none
  let some ("Bool.And", [low, high]) := spine guarded | none
  let some ("Int.Le", [lo, .bvar _ 0]) := spine low | none
  let some ("Int.Lt", [.bvar _ 0, hi]) := spine high | none
  guard (!Lambda.LExpr.hasBVar lo && !Lambda.LExpr.hasBVar hi)
  return (lo, hi)

/-- The name of the run's quantifier over a range of the integers, `$dyn.forallRange(lo, hi, λ i.
b)`: what `Exec.forallName` makes of a body guarded by a range whose bounds are not yet integers,
so that the run evaluates them first. -/
private def Exec.forallRangeName : String := "$dyn.forallRange"

/-- The conjunction of the body `b`'s instances at `points`, which the run then evaluates. -/
private def instances (m : Core.ExpressionMetadata) (b : Core.Expression.Expr) (points : List Int) :
    Core.Expression.Expr :=
  points.foldr (init := .boolConst m true) fun k rest =>
    .ite m (Lambda.LExpr.subst (fun m => .intConst m k) b) rest (.boolConst m false)

/-- The integers from `lo` up to `hi`, at most `limit` of them. -/
private def range (lo hi : Int) (limit : Nat := 100000) : Option (List Int) := do
  guard (hi - lo ≤ limit)
  return (List.range (hi - lo).toNat).map fun (k : Nat) => lo + (k : Int)

/-- `Exec.forallRangeName`'s evaluation: at integer bounds and a closed body, its instances in the
range. -/
private def forallRangeEval : List Core.Expression.Expr → Option Core.Expression.Expr
  | [.const _ (.intConst lo), .const _ (.intConst hi), .abs m _ _ b] => instances m b <$> range lo hi
  | _ => none

/-- The operator and the operands of the call `e`, if it is one. -/
private def callOf : Core.Expression.Expr → List Core.Expression.Expr →
    Option (Core.Expression.Expr × List Core.Expression.Expr)
  | .app _ f a, args => callOf f (a :: args)
  | op@(.op ..), args => some (op, args)
  | _, _ => none

/-- `e` with each call of a function of `F` that the run unfolds at every call (one with a body,
marked `inline`, as `Core.Program.inlineBodiedFunctions` marks each of the program's) replaced by
its body at the call's operands, one level deep: a helper the conversion writes, whose call a
quantifier's body may be, is so read for what it computes. -/
private def unfoldCalls (F : Lambda.Factory Core.CoreLParams) : Core.Expression.Expr → Core.Expression.Expr
  | .abs m n ty b => .abs m n ty (unfoldCalls F b)
  | .quant m k n ty tr b => .quant m k n ty (unfoldCalls F tr) (unfoldCalls F b)
  | .ite m c t f => .ite m (unfoldCalls F c) (unfoldCalls F t) (unfoldCalls F f)
  | .eq m a b => .eq m (unfoldCalls F a) (unfoldCalls F b)
  | .app m f a =>
    let e := .app m (unfoldCalls F f) (unfoldCalls F a)
    let unfolded := do
      let (op@(.op _ name _), args) ← callOf e [] | none
      let fn ← F[name.name]?
      let body ← fn.body
      guard (fn.attr.contains .inline && args.length == fn.inputs.length)
      fn.instantiateBody? body op args
    unfolded.getD e
  | e => e

/-- `Exec.forallName`'s evaluation, at the factory `F`: at a closed body in the fragment of
`classify`, its calls of the program's functions unfolded (`unfoldCalls`), the conjunction of its
instances at `forallPoints` of its literals, and at a body
guarded by an integer range (`rangeGuard?`), of its instances in the range, which the run then
evaluates; at another, nothing, and the run stops
there as at the quantifier.  The run evaluates only the operands an instance demands, so an
operand outside the fragment that does not mention the bound variable, and that a connective
short-circuits, is never evaluated. -/
private def forallEval (F : Lambda.Factory Core.CoreLParams) :
    List Core.Expression.Expr → Option Core.Expression.Expr
  | [.abs m n ty b] => do
    -- The program's functions call no function recursively, so a chain of calls is at most as
    -- deep as there are functions with bodies.
    let b := Nat.repeat (unfoldCalls F) (F.toArray.filter (·.body.isSome)).size b
    let e := .abs m n ty b
    if (classify F b).isSome then return instances m b (forallPoints (literals b))
    let (lo, hi) ← rangeGuard? b
    match lo, hi with
    | .const _ (.intConst lo), .const _ (.intConst hi) => instances m b <$> range lo hi
    | _, _ =>
      let ty : Lambda.LMonoTy := .arrow .int (.arrow .int (.arrow (.arrow .int .bool) .bool))
      return .app m (.app m (.app m (.op m ⟨Exec.forallRangeName, ()⟩ (some ty)) lo) hi) e
  | _ => none

/-- The factory of a run: `F` with the run's maps (`put`): `mapConst` and `Exec.putName` are
constructors, so that a map is a value, `update` writes the run's map, and `select` reads it,
or a literal by `select`'s own evaluator; likewise `Sequence.empty` and `Sequence.build` as
constructors, with `Sequence.length`, `select`, `update` and `contains` evaluated on the
sequence values those make and on sequence literals; and `Exec.forallName`, the universal
quantifier over the integers, decided by finitely many instances where `forallEval` can.  A
workaround: see the module's section on maps. -/
def Exec.runFactory (F : Lambda.Factory Core.CoreLParams) : Lambda.Factory Core.CoreLParams :=
  let putFunc : Lambda.LFunc Core.CoreLParams :=
    let mapTy : Lambda.LMonoTy := .tcons "Map" [.ftvar "k", .ftvar "v"]
    .mk ⟨Exec.putName, ()⟩ (typeArgs := ["k", "v"]) (isConstr := true)
      (inputs := [(⟨"m", ()⟩, mapTy), (⟨"k", ()⟩, .ftvar "k"), (⟨"v", ()⟩, .ftvar "v")])
      (output := mapTy)
  -- The constructors first, so that `put` and `lookup` see them.
  let F := (Lambda.Factory.ofArray <| F.toArray.map fun f =>
    if ["mapConst", "Sequence.empty", "Sequence.build"].contains f.name.name then
      { f with isConstr := true, concreteEval := none }
    else f).pushIfNew putFunc
  let F := Lambda.Factory.ofArray <| F.toArray.map fun f =>
    if f.name.name == "update" then { f with concreteEval := some fun _ ty args =>
      match ty, args with
      | some ty, [m, k, v] => put F ty (match m with | .const _ c => (literalMap F c).getD m | m => m) k v
      | _, _ => none }
    else if f.name.name == "select" then
      { f with concreteEval := some fun md ty args =>
        (f.concreteEval.bind (· md ty args)).orElse fun _ => match args with
          | [m, k] => lookup F m k
          | _ => none }
    else match sequenceEval f.name.name with
      | some eval => { f with concreteEval := some fun _ _ args => eval args }
      | none => f
  let forall_ : Lambda.LFunc Core.CoreLParams :=
    .mk ⟨Exec.forallName, ()⟩ (inputs := [(⟨"body", ()⟩, .arrow .int .bool)]) (output := .bool)
      (concreteEval := some fun _ _ args => forallEval F args)
  let forallRange : Lambda.LFunc Core.CoreLParams :=
    .mk ⟨Exec.forallRangeName, ()⟩
      (inputs := [(⟨"lo", ()⟩, .int), (⟨"hi", ()⟩, .int), (⟨"body", ()⟩, .arrow .int .bool)])
      (output := .bool) (concreteEval := some fun _ _ args => forallRangeEval args)
  (F.pushIfNew forall_).pushIfNew forallRange

/-- The wrapper procedure `Exec.run` type checks and runs. -/
def Exec.runnerName : String := "$dyn.run"

/-- The local of the `i`th input of the wrapper. -/
def Exec.inputName (i : Nat) : String := s!"$dyn.in{i}"

/-- The local the wrapper passes as the procedure's `out` argument. -/
def Exec.outputLocal : String := "$dyn.out"

/-- What a run declares a local of type `ty` with when any value will do: `false` or `0` for a
`bool` or an `int`, which a choice would draw a number from the tape for; of another type, the
interpreter's default, which draws nothing. -/
private def Exec.anyValue (ty : Lambda.LMonoTy) : Imperative.ExprOrNondet Core.Expression :=
  match ty with
  | .tcons "bool" [] => .det (.boolConst execLoc false)
  | .tcons "int" [] => .det (intE 0)
  | _ => .nondet

/-- The declaration `cmd` as a run executes it, if it declares one of `ahead`, the locals of its
procedure declared ahead without a value, each with its placeholder if it has one: with the
placeholder, or else with any value (`Exec.anyValue`). -/
private def Exec.declaredAhead (ahead : Std.HashMap String (Option Core.Expression.Expr))
    (cmd : Core.Command) : Core.Command :=
  match cmd with
  | .cmd (.init x ty .nondet md) =>
    match ahead[x.name]?, Lambda.LTy.toMonoType? ty with
    | some (some e), _ => .cmd (.init x ty (.det e) md)
    | some none, some mono => .cmd (.init x ty (Exec.anyValue mono) md)
    | _, _ => cmd
  | cmd => cmd

/-- The label of a run's check of the invariant labelled `label` at the head `head` of the
procedure `procedure`: a word no other label starts with, then where it is, so that a stop at it
is told from a failed assertion of the program, of any procedure. -/
def Exec.invariantCheck (procedure head label : String) : String :=
  s!"invariant {label} @{procedure} ^{Convert.labelWithin procedure head}"

/-- `p` as a run executes it: each loop head's leading assertions, one for each item of its
metadata (`Convert.procedure`), labelled where they are (`Exec.invariantCheck`); each universal
quantifier over the integers, in a command or the specification, is a call the run's factory evaluates
(`Exec.quantifiersAsCalls`), and `old x` in the specification the value the interpreter keeps of
`x` where the call began (`oldAsIdents`); and no body opaque, so that a call runs its callee's body, which its
callers otherwise know only through its contract.  This view is the run's alone, and never the
verifier's input. -/
def Exec.instrumented (p : Core.Procedure) : Core.Procedure :=
  let p := p.mapExprs (Exec.quantifiersAsCalls ∘ oldAsIdents)
  match p.body with
  | .cfg g _ =>
    let name := p.header.name.name
    { p with body := .cfg { g with blocks := g.blocks.map fun (l, b) =>
      let heads := b.md.loopInvariantValues.length
      let located : Core.Command → Core.Command
        | .cmd (.assert label e md) => .cmd (.assert (Exec.invariantCheck name l label) e md)
        | cmd => cmd
      let cmds := (b.cmds.take heads).map located ++ b.cmds.drop heads
      (l, { b with cmds := cmds.map (·.mapExpr Exec.quantifiersAsCalls) }) } false }
  | .structured .. | .abstract => p

/-- The program of `c` with each local its procedures declare ahead without a value declared as
`Exec.declaredAhead` says, before type checking. -/
private def Exec.withPlaceholders {α : Type} (c : Converted α) : Core.Program :=
  let ahead : Std.HashMap String (Std.HashMap String (Option Core.Expression.Expr)) :=
    c.ahead.foldl (init := {}) fun m (proc, x, e) => m.insert proc ((m.getD proc {}).insert x e)
  { c.program with decls := c.program.decls.map fun
    | .proc p md => match p.body, ahead[p.header.name.name]? with
      | .cfg g o, some here =>
        .proc { p with body := .cfg { g with blocks := g.blocks.map fun (l, b) =>
          (l, { b with cmds := b.cmds.map (Exec.declaredAhead here) }) } o } md
      | _, _ => .proc p md
    | d => d }

/-- The procedures of the type checked `program` as a run executes them (`Exec.instrumented`),
by Core name. -/
private def Exec.procedures (program : Core.Program) :
    String → Option Core.Procedure :=
  let procs := program.decls.filterMap fun
    | .proc p _ => some (Exec.instrumented p)
    | _ => none
  fun n => procs.find? (·.header.name.name == n)

/-- The wrapper procedure calling `proc` on `inputs` with the state locals of `state` that
`proc` takes, each initialised with its initial value or with `override`'s, before type
checking.  A state local `proc` also returns is passed `inout`, another as an input.  A
sequence literal in an input or a value is given as its spine (`Exec.sequenceSpines`). -/
private def wrapper (proc : Core.Procedure) (inputs : List Core.Expression.Expr)
    (state : Array StateParam) (override : String → Option Core.Expression.Expr) :
    Except String Core.Procedure := do
  let md : MetaData Core.Expression := #[]
  let isState (x : Core.CoreIdent) : Bool := state.any (·.ident == x.name)
  let [(_, outTy)] := proc.header.outputs.filter (!isState ·.1)
    | throw s!"{proc.header.name.name} does not have one output parameter"
  let own := proc.header.inputs.filter (!isState ·.1)
  let taken := (proc.header.inputs.filter (isState ·.1)).map (·.1)
  unless inputs.length = own.length do
    throw s!"{proc.header.name.name} takes {own.length} inputs, {inputs.length} given"
  let bind (x : String) (ty : Lambda.LMonoTy) (e : Core.Expression.Expr) : Core.Command :=
    .cmd (.init ⟨x, ()⟩ (.forAll [] ty) (.det (Exec.sequenceSpines e)) md)
  let binds : List Core.Command := (inputs.zip own).mapIdx fun i (e, _, ty) =>
    bind (Exec.inputName i) ty e
  let stateBinds : List Core.Command :=
    (state.toList.filter fun p => taken.any (·.name == p.ident)).map fun p =>
      bind p.ident p.type ((override p.ident).getD p.initial)
  let result : Core.Command :=
    .cmd (.init ⟨Exec.outputLocal, ()⟩ (.forAll [] outTy) (Exec.anyValue outTy) md)
  let args : List (CallArg Core.Expression) :=
    (List.range inputs.length).map fun i =>
      .inArg (.fvar execLoc ⟨Exec.inputName i, ()⟩ none)
  let stateArgs : List (CallArg Core.Expression) := taken.map fun x =>
    if proc.header.outputs.any (·.1.name == x.name) then .inoutArg x else .inArg (.fvar execLoc x none)
  let call : Core.Command :=
    .call proc.header.name.name none (args ++ stateArgs ++ [.outArg ⟨Exec.outputLocal, ()⟩]) md
  return {
    header := { name := ⟨Exec.runnerName, ()⟩, typeArgs := [], inputs := [], outputs := [] }
    spec := { preconditions := [], postconditions := [] }
    body := .cfg { entry := "run", blocks := [("run", {
      cmds := binds ++ stateBinds ++ [result, call], transfer := .finish md })] } false }

/-- Run the procedure of the function `f` of `c` on `inputs`, the choices answered by `oracle`,
with `fuel` interpreter steps, each command, block fetch and transfer one step, the state locals
starting at their initial values unless `state` gives one; or why it could not be run.  Calls
nested deeper than Core's limit, like steps past the fuel, exhaust it.  A module
an approximating fragment went into is not run: it is for verification only. -/
def Exec.run {α : Type} (c : Converted α) (f : Name) (inputs : List Core.Expression.Expr)
    (state : String → Option Core.Expression.Expr := fun _ => none)
    (oracle : Nat → Nat := fun _ => 0) (fuel : Nat := 100000) : Except String Exec.Result := do
  if c.approximate then throw "approximate: not executed"
  let placed := Exec.withPlaceholders c
  let some (.proc proc _) := placed.decls.find? fun
      | .proc p _ => p.header.name.name == procedureName f
      | _ => false
    | throw s!"no procedure for {f.escaped}"
  let runner ← wrapper proc inputs c.state state
  -- Core's checker annotates the wrapper's inputs and the placeholders, checked with the
  -- program, the wrapper one more procedure of it; the run's factory is Core's for the program,
  -- each function with a definition unfolded where it is applied.
  let tenv ← (Core.Factory.typeCheck programContext Lambda.TEnv.default).mapError
    fun f => s!"Core's factory does not type check: {f}"
  let (checked, _) ← (Core.Program.typeCheck programContext tenv
      { placed with decls := placed.decls ++ [.proc runner #[]] }).mapError
    fun msg => s!"the inputs do not type check: {msg}"
  let some (.proc runner _) := checked.decls.getLast? | throw "the wrapper is not checked"
  let .cfg cfg _ := (Exec.instrumented runner).body
    | throw "the wrapper has no CFG body"
  let π := Exec.procedures checked
  let factory := Exec.runFactory
    ((Core.Program.inlineBodiedFunctions checked).factoryBeforeProcedure Exec.runnerName)
  let env0 : IEnv Core.Expression := { store := .ofStore fun _ => none, factory }
  let attempt (fuel : Nat) :=
    let opts : Core.EvalOpts := { Core.EvalOpts.legacy fuel with assumePolicy := .enforce }
    let run : Core.EvalM _ :=
      ((Core.runCoreInterpCFG (m := Exec.TapeM) π fuel (.atBlock cfg cfg.entry env0)).run
        oracle).run' 0
    ((run.run opts).run).run {}
  let (outcome, st) := attempt fuel
  -- Where the run stopped: after its last event's command.
  let stopped (e : Core.EvalHalt) : Exec.Result :=
    let last := st.traceRev.head?.map fun
      | .assert a | .assume a | .cover a => a.label
    .halted s!"{e}{(last.map (s!", after {·}")).getD ""}"
  let result : Exec.Result := match outcome with
    | .ok (.terminal ρ) =>
      match ρ.store.get ⟨Exec.outputLocal, ()⟩ with
      | some v =>
        let finalState := c.state.toList.filterMap fun p =>
          (ρ.store.get ⟨p.ident, ()⟩).map (p.ident, asUpdates ·)
        .returned (asUpdates v) finalState
      | none => .halted "the result is unbound"
    | .ok _ => .halted "the run did not finish"
    | .error (.assertFailed arg) => .assertionFailed arg.label
    | .error (.stuck (.assumptionFalseUnderReplay label)) => .blocked label
    | .error (.stuck .replayFuelExhausted) | .error (.stuck .callDepthExceeded) => .exhausted
    | .error e@(.stuck .expressionDidNotEvaluate) =>
      -- Core's driver evaluates each step's expressions within the fuel the run starts with, so
      -- one that does not evaluate may be one too deep for it: it is, where the run with twice
      -- the fuel goes past it, to another stop or past more events.
      match attempt (2 * fuel) with
      | (.error (.stuck .expressionDidNotEvaluate), st') =>
        if st'.traceRev.length == st.traceRev.length then stopped e else .exhausted
      | _ => .exhausted
    | .error e => stopped e
  return result

end

end Strata.Dyn.Convert
