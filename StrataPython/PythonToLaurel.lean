/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import StrataLaurel.Implementation.LaurelAST
public import StrataPython.OverloadTable
public import StrataPython.PythonDialect
public import StrataPython.UnknownSource
import StrataPython.PythonRuntimeLaurelPart
import StrataPython.Resolution
import StrataLaurel.Implementation.MapStmtExpr
import Std.Tactic.BVDecide.Normalize.Prop
import Strata.Util.Tactics

/-!
# Python to Laurel Translation

This module translates Python AST to Laurel intermediate representation.

## Design Goals
- Support fully type-annotated Python functions
- Start with heap-free programs (no classes/objects initially)
- Incremental feature addition

## Current Limitations
- No heap operations (classes, objects, fields)
- No collections (lists, dicts, sets)
- No exceptions
- No imports
- No function calls (initially)
- Basic control flow only (if/while/return)
-/

open Strata
open StrataDDM
open Laurel

namespace StrataPython.ToLaurel

public section
/-! ## Translation Context

The translation context tracks information needed during translation:
- Variable types (from type annotations)
- Function signatures (for call resolution)
- Current scope information
-/

structure CoreProcedureSignature where
  inputs : List String
  outputs : List String
deriving Inhabited

inductive UnmodeledFunctionBehavior where
  | havocOutputs
  | havocInputsAndOutputs
deriving Inhabited

structure PyArgInfo where
  name : String
  source : FileRange := unknownSource
  laurelType : HighTypeMd
  typeTesters : Array String
  default : Option (expr SourceRange)

structure PyRetInfo where
  source : FileRange := unknownSource
  laurelType : HighTypeMd
  typeTesters : Array String

structure PythonFunctionDecl where
  name : String
  args : List PyArgInfo
  kwargsName: Option String
  ret : Option PyRetInfo
  /-- How many trailing entries of `args` are keyword-only (pyspec kwonly
      plus expanded `**kwargs` fields); V2 uses it to split the signature. -/
  kwonlyCount : Nat := 0
deriving Inhabited

/-- A symbol imported from a PySpec module, carrying its Laurel-internal
    name and enough metadata for the translator to use it directly. -/
inductive ImportedSymbol where
  /-- A composite type (user-defined class from PySpec). -/
  | compositeType (laurelName : String)
  /-- A procedure with its signature and whether it can be inlined. -/
  | procedure (laurelName : String) (sig : CoreProcedureSignature)
      (inlinable : Bool)
  /-- A function (pure, functional callable). -/
  | function (laurelName : String)
deriving Inhabited

structure TranslationContext where
  variableTypes : List (String × String) := []
  /-- Module names lowered to static fields; distinguishes global values from
      package references and local declarations. -/
  moduleGlobals : Std.HashSet String := {}
  /-- Module globals selected by Python name resolution in the current scope. -/
  scopeGlobals : Std.HashSet String := {}
  /-- Names lexically owned by the current function scope. Kept separate from
      `variableTypes` so Python name resolution does not depend on type inference. -/
  scopeLocals : Std.HashSet String := {}
  /-- Module-bound values that cannot be represented as Laurel static fields,
      such as composites and type aliases. -/
  unsupportedModuleGlobals : Std.HashSet String := {}
  /-- Module-bound names represented outside static fields, such as imports. -/
  moduleSymbols : Std.HashSet String := {}
  /-- List of function signatures -/
  functionSignatures : List PythonFunctionDecl := []
  /-- Names of user-defined functions -/
  userFunctions : List String := []
  /-- Function that may return Any of exception -/
  maybeExceptionFunctions : List String := []
  /-- Names of user-defined classes -/
  userClasses : List String := []
  /-- Map ClassName -> (FieldName -> HighType) for field access coercions and type inference -/
  classFieldHighType: Std.HashMap String (Std.HashMap String HighType) := {}
  /-- Names of prelude types -/
  preludeTypes : Std.HashSet String := {}
  /-- Prelude procedure signatures (for multi-output detection) -/
  preludeProcedures : Std.HashMap String CoreProcedureSignature := {}
  preludeFunctions : List String := []
  /-- Overload dispatch table from PySpec: function name → overloads -/
  overloadTable : OverloadTable := {}
  /-- Behavior for unmodeled functions -/
  unmodeledBehavior : UnmodeledFunctionBehavior := .havocOutputs
  /-- File path for source location metadata -/
  filePath : String := ""
  /-- Maps Python-visible names to their structured symbol info. -/
  importedSymbols : Std.HashMap String ImportedSymbol := {}
  /-- Reverse map: laurelName → pythonName for compositeType entries.
      Precomputed from importedSymbols for O(1) reverse lookups. -/
  compositeTypeReverse : Std.HashMap String String := {}
  /-- Classes whose spec is considered exhaustive (lists all methods). -/
  exhaustiveClasses : Std.HashSet String := {}
  /-- Track current class during method translation -/
  currentClassName : Option String := none
  /-- Dispatch-detected field types: ClassName → FieldName → CompositeTypeName.
      Used only by refineFunctionCallExpr for self.field.method() dispatch. -/
  dispatchFieldTypes : Std.HashMap String (Std.HashMap String String) := {}
  /-- Suppress factory dispatch for the current expression (set when translating
      the RHS of a self.field assignment to avoid composite coercion issues). -/
  suppressDispatch : Bool := false
  /-- Classes involved in inheritance (have bases or are subclassed).
      Method calls on these classes may be dynamically dispatched,
      so call sites conservatively emit holes. -/
  classesInHierarchy : Std.HashSet String := {}
  loopBreakLabel : Option String := none
  loopContinueLabel : Option String := none
deriving Inhabited

/-! ## Error Handling -/


/-- Translation errors with context -/
inductive TranslationError where
  | unsupportedConstruct (msg : String) (pyAst : String)
  | typeError (msg : String)
  | nameError (name : String)
  | internalError (msg : String)
  /-- A detected bug in the user's Python code (e.g., missing required arguments,
      unknown method calls, invalid service names). Unlike other errors which indicate
      tool limitations, this means the analysis successfully identified a problem. -/
  | userPythonError (range : SourceRange := .none) (msg : String)
deriving Repr

def TranslationError.toString : TranslationError → String
  | .unsupportedConstruct msg ast => s!"Unsupported construct: {msg}\nAST: {ast}"
  | .typeError msg => s!"Type error: {msg}"
  | .nameError name => s!"Name not found: {name}"
  | .internalError msg => s!"Internal error: {msg}"
  | .userPythonError _ msg => s!"User code error: {msg}"

instance : ToString TranslationError where
  toString := TranslationError.toString

/-- Throw a user code error indicating a detected bug in the Python source. -/
def throwUserError [MonadExceptOf TranslationError m] (range : SourceRange := .none) (msg : String) : m α :=
  throw (.userPythonError range msg)

/-- Runtime assertion that a decidable proposition holds; throws an internal
    error when it does not.  Used to obtain array-size proofs that Lean cannot
    infer through mutable `for`-loop state.
    TODO: This is generically useful — consider moving to `Strata.Util`. -/
private def guardProp {p : Prop} [Decidable p] (msg : String)
    : Except TranslationError (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error (.internalError msg)

/-! ## Helper Functions -/

/-- Create a FileRange from a SourceRange for attaching to Laurel statements. -/
def sourceRangeToFileRange (filePath : String) (sr : SourceRange) : FileRange :=
  let uri : Uri := .file filePath
  ⟨ uri, sr ⟩

/-- Backward-compatible: create source from a SourceRange. -/
def sourceRangeToSource (filePath : String) (sr : SourceRange) : FileRange :=
  sourceRangeToFileRange filePath sr

private def moduleGlobalBoundPrefix : String :=
  "__strata_python_global_bound_"

/-- Internal field tracking whether a Python module name is currently bound. -/
private def moduleGlobalBoundName (name : String) : String :=
  moduleGlobalBoundPrefix ++ name

/-- Qualified reference to an internal module-global bound-state field. -/
private def moduleGlobalBoundRefName (name : String) : String :=
  "$static." ++ moduleGlobalBoundName name

private def resolvesToModuleScope (ctx : TranslationContext) (name : String) : Bool :=
  ctx.scopeGlobals.contains name || !ctx.scopeLocals.contains name

private def isScopedModuleGlobal (ctx : TranslationContext) (name : String) : Bool :=
  ctx.moduleGlobals.contains name && resolvesToModuleScope ctx name

private def isScopedUnsupportedModuleGlobal
    (ctx : TranslationContext) (name : String) : Bool :=
  ctx.unsupportedModuleGlobals.contains name && resolvesToModuleScope ctx name

/-- Create a HighTypeMd with default metadata -/
def mkHighTypeMd (ty : HighType) : HighTypeMd :=
  { val := ty, source := unknownSource }

/-- Create a HighTypeMd with source location metadata. -/
def mkHighTypeMdWithLoc (ty : HighType) (source : FileRange) : HighTypeMd :=
  { val := ty, source := source }

def mkCoreType (s: String): HighTypeMd :=
  {val := .UserDefined (mkId s), source := unknownSource }

/-- Create a StmtExprMd with default metadata -/
def mkStmtExprMd (expr : StmtExpr) : StmtExprMd :=
  { val := expr, source := unknownSource }

/-- Create a VariableMd with default metadata -/
def mkVariableMd (v : Variable) : VariableMd :=
  { val := v, source := unknownSource }

/-- Extract a Variable from a variable expression, including a checked block
    whose final expression is the variable. -/
def stmtExprToVar (e : StmtExprMd) : Except TranslationError VariableMd :=
  match e.val with
  | .Var v => .ok { val := v, source := e.source }
  | .Block stmts _ _ _ =>
    match stmts.getLast? with
    | some last =>
      match last.val with
      | .Var v => .ok { val := v, source := last.source }
      | _ => .error (.internalError "stmtExprToVar: expected Var node")
    | none => .error (.internalError "stmtExprToVar: expected Var node")
  | _ => .error (.internalError "stmtExprToVar: expected Var node")

/-- The wildcard modifies clause — one unguarded group whose only target is `*`,
    meaning the procedure may modify anything (`ModifiesGroup.wildcard`, which
    also documents why the single-group wrapping is load-bearing). -/
def wildcardModifies : List ModifiesGroup := ModifiesGroup.wildcard unknownSource

/-- Create a StmtExprMd with source location metadata. -/
def mkStmtExprMdWithLoc (expr : StmtExpr) (source : FileRange) : StmtExprMd :=
  { val := expr, source := source }

/-- Create a local variable declaration with initializer. -/
def mkVarDeclInit (name : Identifier) (ty : AstNode HighType) (init : StmtExprMd) : StmtExprMd :=
  mkStmtExprMd (.Assign [mkVariableMd (.Declare ⟨name, ty⟩)] init)

/-- Create a local variable declaration with initializer and source location. -/
def mkVarDeclInitWithLoc (name : Identifier) (ty : AstNode HighType) (init : StmtExprMd) (source : FileRange) : StmtExprMd :=
  mkStmtExprMdWithLoc (.Assign [mkVariableMd (.Declare ⟨name, ty⟩)] init) source

/-- Mangle a class name and method name into a flat procedure name: `ClassName@methodName`. -/
def manglePythonMethod (className : String) (methodName : String) : String :=
  className ++ "@" ++ methodName

/-- Build a static call for an instance method: ClassName@methodName(self, args...).
    For Any-typed receivers (no model available), returns a Hole instead. -/
def mkInstanceMethodCall (className : String) (methodName : String)
    (self : StmtExprMd) (args : List StmtExprMd)
    (source : FileRange := unknownSource) : StmtExprMd :=
  if className == "Any" then mkStmtExprMdWithLoc .Hole source
  else mkStmtExprMdWithLoc (StmtExpr.Call none (manglePythonMethod className methodName) (self :: args) []) source

/-- Extract string representation from Python expression (for type annotations) -/
partial def pyExprToString (e : expr SourceRange) : String :=
  match e with
  | .Name _ n _ => n.val
  | .Constant _ (.ConString _ s) _ => s.val
  | .Subscript _ val slice _ =>
    let base := pyExprToString val
    let arg := pyExprToString slice
    s!"{base}[{arg}]"
  | .Attribute _ val attr _ =>
    let base := pyExprToString val
    s!"{base}_{attr.val}"
  | .Tuple _ elts _ =>
    let args := elts.val.toList.map pyExprToString
    String.intercalate ", " args
  | _ => "<unknown>"

/-- Walk through nested subscripts to find the root variable name.
    e.g. `a[b][c]` → `a`, `params["key"]` → `params` -/
partial def getSubscriptBaseName (e : expr SourceRange) : String :=
  match e with
  | .Name _ n _ => n.val
  | .Subscript _ val _ _ => getSubscriptBaseName val
  | _ => pyExprToString e

def PyLauType.None := "None"
def PyLauType.Int := "int"
def PyLauType.Bool := "bool"
def PyLauType.Str := "str"
def PyLauType.Float := "float"
def PyLauType.Bytes := "bytes"
def PyLauType.Datetime := "datetime"
def PyLauType.DictStrAny := "DictStrAny"
def PyLauType.ListAny := "ListAny"
def PyLauType.ListStr := "ListStr"
def PyLauType.Package := "Package"
def PyLauType.Any := "Any"
def AnyConstructor.None := "from_None"

def isOfAnyType (ty: String): Bool := ty ∈ [PyLauType.None, PyLauType.Bool, PyLauType.Int, PyLauType.Float,
                           PyLauType.Str, PyLauType.Datetime, PyLauType.Bytes, PyLauType.ListAny, PyLauType.DictStrAny, PyLauType.Any]

def pyLauTypeTesters (tys : List String) : Array String :=
  tys.foldl (init := #[]) fun acc ty =>
    if isOfAnyType ty && ty ≠ "Any" then acc.push ("Any..isfrom_" ++ ty) else acc

def PyLauFuncReturnVar := "LaurelResult"

/-- Convert a Laurel HighType to a PyLauType string for type inference. -/
def highTypeToPyLauType : HighType → String
  | .TInt => PyLauType.Int
  | .TBool => PyLauType.Bool
  | .TString => PyLauType.Str
  | .TFloat64 => PyLauType.Any
  | .TReal => PyLauType.Any
  | .UserDefined name => name.text
  | _ => PyLauType.Any

/-- Map Python type strings to Core type names -/
def pythonTypeToCoreType (typeStr : String) : Option String :=
  match typeStr with
  | "Dict[str, Any]" => some PyLauType.DictStrAny
  | "List[str]" => some PyLauType.ListStr
  | "Any" => some PyLauType.Any
  | "None" => some PyLauType.Any
  | "datetime" => some PyLauType.Datetime
  | "timedelta" => some PyLauType.Int
  | _ => none

/-- Check if a type string is recognized (primitive, core mapping, or prelude/composite type). -/
def isKnownType (ctx : TranslationContext) (typeStr : String) : Bool :=
  typeStr ∈ ["int", "bool", "str"] ||
  (pythonTypeToCoreType typeStr).isSome ||
  typeStr ∈ ctx.importedSymbols ||
  typeStr ∈ ctx.preludeTypes

/-- Translate Python type annotation to Laurel HighType -/
def translateType (ctx : TranslationContext) (typeStr : String) : Except TranslationError HighTypeMd :=
  -- Check if it matches a known composite type (user-defined or PySpec)
  match ctx.importedSymbols[typeStr]? with
    | some (ImportedSymbol.compositeType laurelName) =>
        .ok (mkHighTypeMd (.UserDefined laurelName))
    | some _ =>
        .error (.userPythonError .none s!"'{typeStr}' is not a type")
    | none =>
        -- Check if it's a prelude type (Core types like DictStrAny)
        if typeStr ∈ ctx.preludeTypes then
          .ok (mkCoreType typeStr)
        else
          -- Map it to a core PyAnyType
          .ok (mkCoreType PyLauType.Any)

/-- Translate a field type annotation: builtins become Any, composites stay Composite.
    This matches the two-kind system where method signatures use Any for builtins. -/
def translateFieldType (ctx : TranslationContext) (typeStr : String) : Except TranslationError HighTypeMd :=
  match ctx.importedSymbols[typeStr]? with
  | some (ImportedSymbol.compositeType laurelName) =>
    .ok (mkHighTypeMd (.UserDefined laurelName))
  | _ => .ok (mkCoreType PyLauType.Any)

def AnyTy := mkCoreType PyLauType.Any
def compositeToStringName (typeName : String) : String := pythonGeneratedPrefix ++ "composite_to_string_" ++ typeName
def compositeToStringAnyName (typeName : String) : String := pythonGeneratedPrefix ++ "composite_to_string_any_" ++ typeName

def isCompositeType (ctx : TranslationContext) (typeName : String) : Bool :=
  typeName != PyLauType.Any && (ctx.importedSymbols[typeName]?.any fun s =>
    match s with | .compositeType _ => true | _ => false)

def pyArgLaurelType (ctx : TranslationContext) (tys : List String) : HighTypeMd :=
  match tys with
  | [ty] => if isCompositeType ctx ty then mkHighTypeMd (.UserDefined { text := ty }) else AnyTy
  | _ => AnyTy
def strToAny (s: String) := mkStmtExprMd (.Call none "from_str" [mkStmtExprMd (StmtExpr.LiteralString s)] [])
def intToAny (i: Int) := mkStmtExprMd (.Call none "from_int" [mkStmtExprMd (StmtExpr.LiteralInt i)] [])
def boolToAny (b: Bool) := mkStmtExprMd (.Call none "from_bool" [mkStmtExprMd (StmtExpr.LiteralBool b)] [])
def AnyNone := mkStmtExprMd (.Call none "from_None" [] [])

/-- Parse a Python float literal string (e.g. "0.0", "1.5", "1e10") into a Decimal.
    Returns `none` for formats that cannot be represented (e.g. "inf", "nan").
    Handles underscores in numeric literals (e.g. "1_000.5") by stripping them.
    -- TODO: prove round-trip: ∀ s d, parseFloatString s = some d → the Decimal d
    -- represents the same real number as the Python float literal s. -/
private def parseFloatString (s : String) : Option Decimal := do
  -- Non-finite floats cannot be represented as Decimal
  let lower := s.toLower
  if lower == "inf" || lower == "-inf" || lower == "nan" then none
  else
  -- Strip underscores (Python allows e.g. 1_000.5)
  let s := s.replace "_" ""
  -- Split on 'e'/'E' for scientific notation
  let (coeffStr, expPart) :=
    match s.splitOn "e" with
    | [c, e] => (c, (if e.startsWith "+" then e.drop 1 else e).toInt?)
    | _ => match s.splitOn "E" with
      | [c, e] => (c, (if e.startsWith "+" then e.drop 1 else e).toInt?)
      | _ => (s, some 0)
  let sciExp ← expPart
  -- Parse the coefficient, which may have a decimal point
  match coeffStr.splitOn "." with
  | [intPart, fracPart] =>
    let digits := intPart ++ fracPart
    let mantissa ← digits.toInt?
    let exponent := sciExp - fracPart.length
    some { mantissa, exponent }
  | [intPart] =>
    let mantissa ← intPart.toInt?
    some { mantissa, exponent := sciExp }
  | _ => none

def floatToAny (d : Decimal) := mkStmtExprMd (.Call none "from_float" [mkStmtExprMd (StmtExpr.LiteralDecimal d)] [])
def Any_to_bool (b: StmtExprMd) := mkStmtExprMd (.Call none "Any_to_bool" [b] [])

/-- The set of PyLauType names that have runtime type-tester predicates
    (`Any..isfrom_<type>`). -/
private def pyLauTypesWithTesters : List String := ["int", "str", "bool", "float"]

/-- Return the Laurel type-tester predicate name for a Python type annotation, if known.
    E.g., `"int"` → `"Any..isfrom_int"`. The recognized type set is defined by
    `pyLauTypesWithTesters` above. -/
def typeTester? (typeName : String) : Option String :=
  if typeName ∈ pyLauTypesWithTesters then some ("Any..isfrom_" ++ typeName)
  else none

/-- Wrap a field access expression in the appropriate Any constructor based on HighType.
    After heap parameterization, field reads return concrete types (int, bool, etc.)
    but Python operators expect Any. This coercion bridges the gap. -/
def wrapFieldInAny (ty : HighType) (expr : StmtExprMd) : Except TranslationError StmtExprMd :=
  match ty with
  | .TInt => .ok <| mkStmtExprMd (.Call none "from_int" [expr] [])
  | .TBool => .ok <| mkStmtExprMd (.Call none "from_bool" [expr] [])
  | .TFloat64 => .ok <| mkStmtExprMd (.Call none "from_float" [expr] [])
  | .TReal => .ok <| mkStmtExprMd (.Call none "from_float" [expr] [])
  | .TString => .ok <| mkStmtExprMd (.Call none "from_str" [expr] [])
  | .UserDefined name =>
    if name.text == "Any" then .ok expr
    else .error (.unsupportedConstruct
    s!"Coercion from user-defined class '{name.text}' to Any is not yet supported" name.text)
  | other => .error (.typeError s!"wrapFieldInAny: no Any constructor for field type '{repr other}'")

/-- Look up a field's HighType, returning `none` if the class or field is not found. -/
def tryLookupFieldHighType (ctx : TranslationContext) (className fieldName : String) : Option HighType :=
  ctx.classFieldHighType[className]?.bind (·[fieldName]?)

/-- Look up a field's HighType, throwing a TranslationError if the class is known but the field is not. -/
def lookupFieldHighType (ctx : TranslationContext) (className fieldName : String) : Except TranslationError HighType :=
  match ctx.classFieldHighType[className]? with
  | none => .error (.typeError s!"lookupFieldHighType: class '{className}' not found in classFieldHighType")
  | some fields =>
    match fields[fieldName]? with
    | none => .error (.typeError s!"lookupFieldHighType: field '{fieldName}' not found on class '{className}'")
    | some ty => .ok ty

def NoError : StmtExprMd := mkStmtExprMd (StmtExpr.Call none "NoError" [] [])
def optNone := mkStmtExprMd (StmtExpr.Call none "OptNone" [] [])

def getSubscriptList (e :  expr SourceRange) : List (expr SourceRange) :=
  match e with
  | .Subscript _ val slice _ => (getSubscriptList val) ++ [slice]
  | _ => [e]

def pyOptExprToString (e : opt_expr SourceRange) : Except TranslationError String := do
  match e with
  | .some_expr _ (.Constant _ (.ConString _ s) _) => return s.val
  | _ => throw (.internalError s!"Expected some constant string: {repr e}")

def DictStrAny_mk_aux
    (kv: List (String × StmtExprMd)) (acc: StmtExprMd): StmtExprMd :=
  match kv with
  | [] => acc
  | (k,v)::t =>
      let dict_insert := StmtExpr.Call none "DictStrAny_insert" [acc, mkStmtExprMd (StmtExpr.LiteralString k), v] []
      DictStrAny_mk_aux t (mkStmtExprMd dict_insert)

def DictStrAny_empty:= mkStmtExprMd (StmtExpr.Call none "DictStrAny_empty" [] [])

def DictStrAny_mk (kv: List (String × StmtExprMd)) := DictStrAny_mk_aux kv DictStrAny_empty

/-- Extract a value from a dictionary for a function parameter.
    For required params, generates `Any_get(dict, from_str(key))` (with precondition).
    For optional params, generates `Any_get_or_none(dict, from_str(key))` (returns `None` if absent).
    Both operate on `Any`-typed dictionaries. -/
def DictStrAny_get_param (dict : StmtExprMd) (key : String) (isOptional : Bool) : StmtExprMd :=
  let func := if isOptional then "Any_get_or_none" else "Any_get"
  mkStmtExprMd (.Call none func [dict, strToAny key] [])

/-- Look up a function call in the overload dispatch table.
    Extracts the bare function name from the call target, then
    returns the class name if the first arg is a string literal
    matching an overload entry. -/
def resolveDispatch (ctx : TranslationContext)
    (f : expr SourceRange)
    (args : Array (expr SourceRange))
    (kwords : List (keyword SourceRange) := [])
    : Except TranslationError (Option String) := do
  let funcName := match f with
    | .Attribute _ _ attr _ => attr.val
    | .Name _ n _ => n.val
    | _ => ""
  match ctx.overloadTable[funcName]? with
  | none => return none
  | some fnOverloads =>
    let kwPairs := kwords.map keyword.nameAndValue
    let some firstArg := fnOverloads.findDispatchArg args kwPairs
      | let msg := match kwPairs.filterMap (·.1) with
          | provided@(_ :: _) =>
            s!"Dispatched function '{funcName}' called with wrong \
              keyword argument, expected '{fnOverloads.paramName}' but got \
              '{String.intercalate "', '" provided}'"
          | _ =>
            s!"Dispatched function '{funcName}' called with no \
              arguments (expected a string literal first argument)"
        throw (.typeError msg)
    match firstArg with
    | .Constant range (.ConString _ s) _ =>
      let some ident := fnOverloads.entries[s.val]?
        | let knownServices := fnOverloads.entries.keysArray.insertionSort.take 2
          let suffix := if fnOverloads.entries.size > 2 then s!" ... ({fnOverloads.entries.size} total)" else ""
          throwUserError range
              s!"'{funcName}' called with unknown string \"{s.val}\"; known services: {knownServices}{suffix}"
      return some <| ident.toString (sep := "_")
    | _ => return none

/-! ## Expression Translation -/


/-- Check if a function has a model (is in prelude or user-defined) -/
def hasModel (ctx : TranslationContext) (funcName : String) : Bool :=
  funcName ∈ ctx.importedSymbols || funcName ∈ ctx.userFunctions

private def frontendReservedGlobalNames : Std.HashSet String :=
  Std.HashSet.ofList ["nullcall_ret", "maybe_except", "LaurelResult", "__main__"]

private def moduleSymbolExists (ctx : TranslationContext) (name : String) : Bool :=
  isKnownType ctx name ||
  ctx.moduleSymbols.contains name ||
  ctx.importedSymbols.contains name ||
  name ∈ ctx.userFunctions ||
  name ∈ ctx.preludeFunctions ||
  ctx.preludeProcedures.contains name ||
  ctx.functionSignatures.any (·.name == name)

/-- Check if a type's spec is exhaustive, meaning unmodeled method
    calls should be reported as errors. -/
def isExhaustiveType (ctx : TranslationContext) (typeName : String) : Bool :=
  ctx.exhaustiveClasses.contains typeName

def ListAny_mk (es: List StmtExprMd) : StmtExprMd := match es with
  | [] => mkStmtExprMd (.Call none "ListAny_nil" [] [])
  | e::t => mkStmtExprMd (.Call none "ListAny_cons" [e, ListAny_mk t] [])

def createBoolOrExpr (exprs: List StmtExprMd) : StmtExprMd :=
  match exprs with
  | [] => mkStmtExprMd (.LiteralBool false)
  | [expr] => expr
  | expr::exprs => mkStmtExprMd (.Call none (mkId Operation.Or.procName) [expr, createBoolOrExpr exprs] [])

partial def containsDefinitionTimeEffect (e : expr SourceRange) : Bool :=
  match e with
  | .Call .. | .Await .. | .Yield .. | .YieldFrom .. | .NamedExpr .. | .Lambda ..
  | .ListComp .. | .SetComp .. | .DictComp .. | .GeneratorExp .. => true
  | .Attribute _ value _ _ | .Starred _ value _ | .UnaryOp _ _ value =>
    containsDefinitionTimeEffect value
  | .BinOp _ left _ right =>
    containsDefinitionTimeEffect left || containsDefinitionTimeEffect right
  | .BoolOp _ _ values | .List _ values _ | .Tuple _ values _ =>
    values.val.any containsDefinitionTimeEffect
  | .Set _ values =>
    values.val.any containsDefinitionTimeEffect
  | .Compare _ left _ comparators =>
    containsDefinitionTimeEffect left || comparators.val.any containsDefinitionTimeEffect
  | .IfExp _ condition thenValue elseValue =>
    containsDefinitionTimeEffect condition ||
      containsDefinitionTimeEffect thenValue ||
      containsDefinitionTimeEffect elseValue
  | .Subscript _ value slice _ =>
    containsDefinitionTimeEffect value || containsDefinitionTimeEffect slice
  | .Dict _ keys values =>
    keys.val.any (fun key => match key with
      | .some_expr _ value => containsDefinitionTimeEffect value
      | .missing_expr _ => false) ||
    values.val.any containsDefinitionTimeEffect
  | .Slice _ lower upper step =>
    [lower, upper, step].any fun value => match value.val with
      | some value => containsDefinitionTimeEffect value
      | none => false
  | .JoinedStr _ values => values.val.any containsDefinitionTimeEffect
  | .FormattedValue _ value _ formatSpec =>
    containsDefinitionTimeEffect value ||
      (match formatSpec.val with
       | some value => containsDefinitionTimeEffect value
       | none => false)
  | _ => false

/-- Defaults are currently substituted into each call site. Only immutable
    constants are safe under that lowering; all other defaults require storage
    evaluated when the function definition executes. -/
partial def isCallTimeStableDefault (e : expr SourceRange) : Bool :=
  match e with
  | .Constant .. => true
  -- `-1`/`+1`/`~1` parse as `UnaryOp` over a constant, not `.Constant`; these
  -- remain immutable, so treat a sign/invert over a stable operand as stable.
  | .UnaryOp _ (.USub _) operand
  | .UnaryOp _ (.UAdd _) operand
  | .UnaryOp _ (.Invert _) operand => isCallTimeStableDefault operand
  | .Tuple _ values _ => values.val.all isCallTimeStableDefault
  | _ => false

mutual

partial def translateList (ctx : TranslationContext) (elmts: List (expr SourceRange))
    : Except TranslationError StmtExprMd := do
  let trans_elmts ←  elmts.mapM (translateExpr ctx)
  return  mkStmtExprMd (.Call none "from_ListAny" [ListAny_mk trans_elmts] [])

partial def translateDictStrAny (ctx : TranslationContext)
    (keys: List (opt_expr SourceRange)) (values: List (expr SourceRange))
      : Except TranslationError StmtExprMd := do
  if keys.length != values.length then
    throw (.internalError s!"Invalid Dict: number of keys not match number of values" )
  let kv := keys.zip values
  let val_trans ←  kv.unzip.snd.mapM (translateExpr ctx)
  let keys ← keys.mapM pyOptExprToString
  return  mkStmtExprMd (.Call none "from_DictStrAny" [DictStrAny_mk (keys.zip val_trans)] [])

partial def translateSlice (ctx : TranslationContext) (start stop step: Option (expr SourceRange))
    : Except TranslationError StmtExprMd := do
    if step.isSome then
        throw (.unsupportedConstruct "Expression type not yet supported" (toString (repr step)))
    match start, stop with
        | some start, some stop =>
            let start ← translateExpr ctx start
            let stop ← translateExpr ctx stop
            let start := mkStmtExprMd (.Call none "Any..as_int!" [start] [])
            let stop := mkStmtExprMd (.Call none "OptSome" [mkStmtExprMd (.Call none "Any..as_int!" [stop] [])] [])
            return mkStmtExprMd (.Call none "from_Slice" [start, stop] [])
        | some start, none =>
            let start ← translateExpr ctx start
            let start := mkStmtExprMd (.Call none "Any..as_int!" [start] [])
            return mkStmtExprMd (.Call none "from_Slice" [start, optNone] [])
        | none, some stop =>
            let start := mkStmtExprMd (.LiteralInt 0)
            let stop ← translateExpr ctx stop
            let stop := mkStmtExprMd (.Call none "OptSome" [mkStmtExprMd (.Call none "Any..as_int!" [stop] [])] [])
            return mkStmtExprMd (.Call none "from_Slice" [start, stop] [])
        | _ , _ =>
            let start := mkStmtExprMd (.LiteralInt 0)
            return mkStmtExprMd (.Call none "from_Slice" [start, optNone] [])

/-- Translate Python expression to Laurel StmtExpr -/
partial def translateExpr (ctx : TranslationContext) (e : expr SourceRange)
    : Except TranslationError StmtExprMd := do
  let md := sourceRangeToSource ctx.filePath e.toAst.ann
  match e with
  -- Integer literals
  | .Constant _ (.ConPos _ n) _ => return intToAny n.val
  | .Constant _ (.ConNeg _ n) _ => return intToAny (-n.val)
  -- String literals
  | .Constant _ (.ConString _ s) _ => return strToAny s.val
  | .Constant _ (.ConStringCp _ _) _ =>
    throw (.unsupportedConstruct "a string literal with a lone surrogate: Laurel's string literals are Lean strings, which hold no lone surrogate" (toString (repr e)))
  -- Boolean literals
  | .Constant _ (.ConTrue _) _ => return boolToAny true
  | .Constant _ (.ConFalse _) _ => return boolToAny false
  | .Constant _ (.ConNone _) _ => return AnyNone

  -- Bytes literal
  | .Constant _ (.ConBytes _ _) _ =>
    return mkStmtExprMd .Hole

  -- Float literal
  | .Constant _ (.ConFloat _ f) _ =>
    match parseFloatString f.val with
    | some d => return floatToAny d
    | none => return mkStmtExprMd .Hole

  -- Complex literal
  | .Constant _ (.ConComplex _ _ _) _ =>
    return mkStmtExprMd .Hole

  -- Ellipsis literal
  | .Constant _ (.ConEllipsis _) _ =>
    return mkStmtExprMd .Hole

  -- Variable references
  | .Name _ name _ =>
    if isScopedUnsupportedModuleGlobal ctx name.val then
      throw (.unsupportedConstruct
        s!"module variable '{name.val}' has a composite or type-alias value and cannot be read from another scope"
        (toString (repr e)))
    -- Module-global reads must first check Python's bound-name state.
    let value := mkStmtExprMdWithLoc (StmtExpr.Var (.Local name.val)) md
    if isScopedModuleGlobal ctx name.val then
      let isBound := mkStmtExprMdWithLoc
        (StmtExpr.Var (.Local (moduleGlobalBoundRefName name.val))) md
      let check := mkStmtExprMdWithLoc
        (StmtExpr.Assert isBound (some s!"global '{name.val}' is bound") true) md
      return mkStmtExprMdWithLoc (StmtExpr.Block [check, value] none [] none) md
    return value

  -- Binary operations
  | .BinOp _ left op right => do
    let leftExpr ← translateExpr ctx left
    let rightExpr ← translateExpr ctx right
    let preludeOpnames ← match op with
      -- Arithmetic
      | .Add _ => .ok "PAdd"
      | .Sub _ => .ok "PSub"
      | .Mult _ => .ok "PMul"
      | .Div _ => return mkStmtExprMd .Hole -- Floating-point are not supported yet
      | .FloorDiv _ => .ok "PFloorDiv"  -- Python // maps to Laurel Div
      | .Mod _ => .ok "PMod"
      | .Pow _ => .ok "PPow"
      | .LShift _ => .ok "PLShift"
      | .RShift _ => .ok "PRShift"
      | .BitAnd _ => .ok "PBitAnd"
      | .BitOr _ => .ok "PBitOr"
      | .BitXor _ => .ok "PBitXor"
      -- Unsupported for now
      | _ => throw (.unsupportedConstruct s!"Binary operator not yet supported: {repr op}" (toString (repr e)))
    return mkStmtExprMdWithLoc (StmtExpr.Call none preludeOpnames [leftExpr, rightExpr] []) md

  -- Comparison operations
  | .Compare _ left ops comparators => do
    let n := ops.val.size
    if h: (n == 0 || comparators.val.size != n) then
      throw (.internalError "Compare: ops/comparators size mismatch")
    else
      have ⟨hN, hComp⟩ : 0 < n ∧ comparators.val.size = n := by
        simp_all [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]; omega
      -- Translate a single comparison operator to its Laurel prelude name.
      --
      -- `is`/`is not` are object identity, not equality (e.g. `True == 1` but
      -- `True is not 1`), so they lower to `PIs`/`PIsNot`, which compare `Any`
      -- values structurally *without* the bool/int normalization `PEq` applies.
      --
      -- They are restricted to the three immortal singletons `None`, `True`
      -- and `False`. Python guarantees exactly one object per singleton, so
      -- structural equality on the `Any` constructor coincides with identity.
      -- Any other RHS is refused: identity of ints, strings and containers
      -- depends on allocation and on CPython interning that is not a language
      -- guarantee (`1000 is 1000` may be true or false), so accepting it would
      -- risk being unsound rather than merely incomplete.
      let isSingletonLiteral (pyExpr : expr SourceRange) : Bool :=
        match pyExpr with
        | .Constant _ (.ConNone _) _ | .Constant _ (.ConTrue _) _
        | .Constant _ (.ConFalse _) _ => true
        | _ => false
      -- Python allows the singleton on either side (`x is None`, `None is x`),
      -- so accept the comparison when *either* operand of this link is one.
      -- For link `i` the left operand is `left` when `i = 0` and the previous
      -- comparator otherwise (`a is b is c` chains as `a is b` and `b is c`).
      let isSingletonOperand (i : Nat) : Bool :=
        let lhs := if i = 0 then left else comparators.val[i - 1]!
        let rhs := comparators.val[i]!
        isSingletonLiteral lhs || isSingletonLiteral rhs
      let cmpopName (i : Nat) (hi : i < n) : Except TranslationError String := do
        match ops.val[i]'hi with
          | .Eq _ => .ok "PEq"
          | .NotEq _ => .ok "PNEq"
          | .Lt _ => .ok "PLt"
          | .LtE _ => .ok "PLe"
          | .Gt _ => .ok "PGt"
          | .GtE _ => .ok "PGe"
          | .In _ => .ok "PIn"
          | .NotIn _ => .ok "PNotIn"
          | .Is _ =>
              if isSingletonOperand i then .ok "PIs"
              else throw (.unsupportedConstruct
                "`is` is only supported against the singletons None, True and False"
                (toString (repr e)))
          | .IsNot _ =>
              if isSingletonOperand i then .ok "PIsNot"
              else throw (.unsupportedConstruct
                "`is not` is only supported against the singletons None, True and False"
                (toString (repr e)))
      -- Check if a Python expression is simple (no side effects when duplicated).
      -- Only `Name` and `Constant` are treated as simple. `Subscript` (e.g.,
      -- `a[0]`) and `Attribute` (e.g., `self.x`) are intentionally non-simple
      -- because Python's `__getitem__`/`__getattr__` can have side effects.
      -- Similarly, `BoolOp`, `UnaryOp`, and `BinOp` with simple sub-expressions
      -- are technically pure, but treating them as non-simple is correct since
      -- the temp variable overhead is negligible and avoids subtle bugs.
      let isSimple (pyExpr : expr SourceRange) : Bool :=
        match pyExpr with
        | .Name .. | .Constant .. => true
        | _ => false
      -- Translate all operands
      let leftExpr ← translateExpr ctx left >>= coerceToAny ctx left
      let mut compExprs : Array StmtExprMd := #[]
      for c in comparators.val do
        let compExpr ← translateExpr ctx c >>= coerceToAny ctx c
        compExprs := compExprs.push compExpr
      let ⟨hCompSize⟩ ← guardProp (p := compExprs.size ≥ n) "compExprs size < n"
      -- For chained comparisons (n > 1), introduce temp variables for
      -- intermediate operands that are not simple names/literals.
      -- This preserves Python's evaluate-once semantics for side-effecting
      -- intermediate expressions (e.g., `a < f() < b` calls `f()` only once).
      let mut tempDecls : Array StmtExprMd := #[]
      let mut operandRefs : Array StmtExprMd := #[leftExpr]
      for h : i in [:n] do
        have hi : i < n := Membership.mem.upper h
        have : i < comparators.val.size := by omega
        have : i < compExprs.size := by omega
        let comp := compExprs[i]
        if n > 1 && i < n - 1 && !isSimple (comparators.val[i]) then
          -- TODO: Prove that this naming scheme cannot conflict with existing
          -- user variables. Shadowing is semantically fine, but a formal
          -- non-collision proof would require threading variable-scope info
          -- through the translator.
          let freshVar := s!"{pythonGeneratedPrefix}cmp_tmp_{e.toAst.ann.start.byteIdx}_{i}"
          let varDecl := mkVarDeclInit { text := freshVar } AnyTy comp
          tempDecls := tempDecls.push varDecl
          operandRefs := operandRefs.push (mkStmtExprMd (StmtExpr.Var (.Local { text := freshVar })))
        else
          operandRefs := operandRefs.push comp
      let ⟨hOpSize⟩ ← guardProp (p := operandRefs.size ≥ n + 1) "operandRefs size < n+1"
      -- Build pairwise comparisons and chain with PAnd.
      -- operandRefs has n+1 elements (leftExpr + n comparators).
      let mut pairs : Array StmtExprMd := #[]
      for h : i in [:n] do
        have hi : i < n := Membership.mem.upper h
        have : i < operandRefs.size := by omega
        have : i + 1 < operandRefs.size := by omega
        let opName ← cmpopName i hi
        let lhs := operandRefs[i]
        let rhs := operandRefs[i+1]
        pairs := pairs.push (mkStmtExprMd (StmtExpr.Call none opName [lhs, rhs] []))
      let ⟨hPairsSize⟩ ← guardProp (p := pairs.size ≥ 1) "pairs is empty"
      -- Fold pairs with PAnd (pairs has n ≥ 1 elements)
      have : 0 < pairs.size := by omega
      let mut result := pairs[0]
      for h : i in [1:pairs.size] do
        have hi :  i < pairs.size := Membership.mem.upper h
        result := mkStmtExprMd (StmtExpr.Call none "PAnd" [result, pairs[i]] [])
      -- Wrap in a block if we emitted temp variable declarations
      if tempDecls.isEmpty then
        return { result with source := md }
      else
        return mkStmtExprMdWithLoc (StmtExpr.Block (tempDecls.toList ++ [result]) none [] none) md

  -- Boolean operations
  | .BoolOp _ op values => do
    if values.val.size < 2 then
      throw (.internalError "BoolOp must have at least 2 operands")
    let preludeOpnames ← match op with
      | .And _ => .ok "PAnd"
      | .Or _ => .ok "POr"
    -- Translate all operands
    let mut exprs : List StmtExprMd := []
    for val in values.val do
      let expr ← translateExpr ctx val
      exprs := exprs ++ [expr]
    -- Chain binary operations: a && b && c becomes (a && b) && c
    let mut result := exprs[0]!
    for i in [1:exprs.length] do
      result := mkStmtExprMd (StmtExpr.Call none preludeOpnames [result, exprs[i]!] [])
    return {result with source := md}

  -- Unary operations
  | .UnaryOp _ op operand => do
    let operandExpr ← translateExpr ctx operand
    -- `unaryop` has exactly four constructors, so this match is exhaustive.
    let preludeOpnames := match op with
      | .Not _ => "PNot"
      | .UAdd _ => "PPos"
      | .USub _ => "PNeg"
      | .Invert _ => "PBitNot"
    return mkStmtExprMdWithLoc (StmtExpr.Call none preludeOpnames [operandExpr] []) md

  -- FormattedValue (f-string interpolation {expr}) - convert to string-typed Any
  | .FormattedValue _ value _ _ =>
    let ty ← inferExprType ctx value
    let inner ← translateExpr ctx value
    let asAny ← if isCompositeType ctx ty then
        let fields := (ctx.classFieldHighType[ty]?.getD {}).toList
        let dict ← fields.foldlM (fun acc (fname, fty) =>
          return mkStmtExprMd (.Call none "DictStrAny_cons"
            [mkStmtExprMd (.LiteralString fname),
             ← wrapFieldInAny fty (mkStmtExprMd (.Var (.Field inner fname))), acc] []))
          (mkStmtExprMd (.Call none "DictStrAny_empty" [] []))
        pure <| mkStmtExprMd (.Call none "from_ClassInstance"
          [mkStmtExprMd (.LiteralString ty), dict] [])
      else pure inner
    return mkStmtExprMd (.Call none "to_string_any" [asAny] [])

  -- JoinedStr (f-strings) - concatenate string parts via str.concat
  | .JoinedStr _ values =>
    if values.val.isEmpty then
      return strToAny ""
    else
      let parts ← values.val.toList.mapM (translateExpr ctx ·)
      let unwrap (e : StmtExprMd) := mkStmtExprMd (.Call none "Any..as_string!" [e] [])
      let concat := parts.foldl (fun acc part =>
        mkStmtExprMd (.Call none (mkId Operation.StrConcat.procName) [acc, unwrap part] []))
        (mkStmtExprMd (.LiteralString ""))
      return mkStmtExprMd (.Call none "from_str" [concat] [])

  -- Interpolation / TemplateStr (Python 3.14+ t-strings) - not yet supported
  | .Interpolation .. => return mkStmtExprMd .Hole
  | .TemplateStr .. => return mkStmtExprMd .Hole

  | .IfExp _ cond thenb elseb =>
    let condExpr ← translateExpr ctx cond
    let thenExpr ← translateExpr ctx thenb
    let elseExpr ← translateExpr ctx elseb
    return mkStmtExprMdWithLoc (StmtExpr.IfThenElse (Any_to_bool condExpr) thenExpr elseExpr) md

  | .Call _ f args kwargs =>
      let result ← translateCall ctx f args.val.toList kwargs.val.toList
      return {result with source := md}

  -- Subscript access: dict['key'] or list[0]
  -- Abstract: return havoc'd value (sound for any dict/list operation)
  -- Note: Creates free variables which cause type errors in some contexts (if conditions)
  -- TODO: Handle by creating explicit variable declarations
  | .Subscript _ val slice _ =>
    let dictOrList ← translateExpr ctx val
    match slice with
      | .Slice _ start stop step =>
          let index ← translateSlice ctx start.val stop.val step.val
          return mkStmtExprMdWithLoc (.Call none "Any_get_slice" [dictOrList, index] []) md
      | _ =>
          let index ← translateExpr ctx slice
          -- Emit bounds check for negative integer indices on lists (e.g., xs[-1])
          -- and convert to positive index: xs[-n] becomes xs[len(xs) - n].
          -- Skip for dicts, where negative integer keys are valid dict lookups.
          -- Note: Python's AST represents `-1` as UnaryOp(USub, Constant(1)),
          -- not Constant(-1), so we must match both forms.
          let valType := (inferExprType ctx val).toOption.getD PyLauType.Any
          let isDictType := valType == PyLauType.DictStrAny
          let negLitVal? := match slice with
            | .Constant _ (.ConNeg _ n) _ => some n.val
            | .UnaryOp _ (.USub _) (.Constant _ (.ConPos _ n) _) => some n.val
            | _ => none
          let index := match negLitVal? with
            | some n =>
              if isDictType then index
              else
                -- xs[-n] becomes xs[len(xs) - n]
                let listExpr := mkStmtExprMd (.Call none "Any..as_ListAny!" [dictOrList] [])
                let lenExpr := mkStmtExprMd (.Call none "List_len" [listExpr] [])
                let nLit := mkStmtExprMd (.LiteralInt n)
                mkStmtExprMd (.Call none "from_int"
                  [mkStmtExprMd (.Call none (mkId Operation.Sub.procName) [lenExpr, nLit] [])] [])
            | none => index
          return mkStmtExprMdWithLoc (.Call none "Any_get" [dictOrList, index] []) md

  -- Attribute access: obj.attr or obj.method
  | .Attribute _ obj attr attrCtx => do
    let isLoad := match attrCtx with
      | .Load _ => true
      | _ => false
    -- Check if this is self.field access in a method
    match obj with
    | .Name _ name _ =>
      if isLoad && isScopedUnsupportedModuleGlobal ctx name.val then
        throw (.unsupportedConstruct
          s!"attribute read on module variable '{name.val}' with composite or type-alias value is not supported"
          (toString (repr e)))
      else if name.val == "self" && ctx.currentClassName.isSome then
        -- self.field in a method - field type is Any (builtins) or Composite (classes)
        let fieldExpr := mkStmtExprMd (StmtExpr.Var (.Field
          (mkStmtExprMd (StmtExpr.Var (.Local "self")))
          attr.val))
        let className := ctx.currentClassName.get!
        match tryLookupFieldHighType ctx className attr.val with
        | some (.UserDefined _) =>
          -- Only return Hole if this field has a dispatch type (tracked in
          -- dispatchFieldTypes). Method dispatch on self.field.method() is
          -- handled by refineFunctionCallExpr via dispatchFieldTypes.
          -- For non-dispatch UserDefined fields, return the field expression
          -- so standalone reads like `x = self.field` are not silently lost.
          let hasDispatch := ctx.dispatchFieldTypes[className]?.any (·.contains attr.val)
          if hasDispatch then
            return mkStmtExprMd .Hole
          else
            return fieldExpr
        | _ =>
          return fieldExpr
      else if isPackage ctx obj then
        -- FIXME: Module attribute (e.g., sys.argv): modules are not modeled as
        -- Laurel values, so return Hole like we do for unmodeled package calls.
        return mkStmtExprMd .Hole
      else
        -- Regular object.field access
        let objExpr ← translateExpr ctx obj
        let fieldExpr := mkStmtExprMd (StmtExpr.Var (.Field objExpr attr.val))
        let objType ← inferExprType ctx obj
        match tryLookupFieldHighType ctx objType attr.val with
          | some ty => wrapFieldInAny ty fieldExpr
          | none => return fieldExpr
    | _ =>
      -- Complex object expression - translate and access field
      let objExpr ← translateExpr ctx obj
      let fieldExpr := mkStmtExprMd (StmtExpr.Var (.Field objExpr attr.val))
      let objType ← inferExprType ctx obj
      match tryLookupFieldHighType ctx objType attr.val with
        | some ty => wrapFieldInAny ty fieldExpr
        | none => return fieldExpr

  -- List literal: [1, 2, 3]
  | .List _ elems _ => translateList ctx elems.val.toList

  -- Dict literal: {'a': 1}
  | .Dict _ keys vals => translateDictStrAny ctx keys.val.toList vals.val.toList

  -- Set literal: {1, 2, 3}
  -- Abstract: return havoc'd set (sound abstraction)
  | .Set .. => return mkStmtExprMd .Hole

  -- Tuple literal: (1, 2)
  | .Tuple _ elems _ => translateList ctx elems.val.toList

  -- List comprehension: [x for x in items]
  -- Abstract: return havoc'd list (sound abstraction)
  | .ListComp .. => return mkStmtExprMd .Hole

  -- Set comprehension: {x for x in items}
  -- Abstract: return havoc'd set (sound abstraction)
  | .SetComp .. => return mkStmtExprMd .Hole

  -- Dict comprehension: {k: v for k, v in items}
  | .DictComp .. => return mkStmtExprMd .Hole

  -- Generator expression: (x for x in items)
  | .GeneratorExp .. => return mkStmtExprMd .Hole

  | _ => throw (.unsupportedConstruct "Expression type not yet supported" (toString (repr e)))


partial def getListAttributes (e: expr SourceRange): (expr SourceRange) × List String :=
  match e with
  | .Attribute _ v attr _ =>
      let ret := (getListAttributes v)
      (ret.fst , ret.snd ++ [attr.val])
  | _ => (e, [])

partial def reMapFunctionName (_ctx: TranslationContext) (fname: String) : String :=
  match fname with
  | "str" => "to_string_any"
  | "int" => "to_int_any"
  | "bool" => "to_bool_any"
  | "len" => "Any_len_to_Any"
  | "timedelta" => "timedelta_func" -- We handle timedelta as an int, not a class
  | _ => fname

partial def isPackage (ctx : TranslationContext) (expr: expr SourceRange) : Bool :=
  let (root, _):= getListAttributes expr
  match root with
  | .Name _ n _ =>
    n.val ∉ ctx.variableTypes.unzip.fst && !ctx.moduleGlobals.contains n.val
  | _ => false

partial def inferExprType (ctx : TranslationContext) (e: expr SourceRange) : Except TranslationError String := do
  match e with
  -- Integer literals
  | .Constant _ (.ConPos _ _) _
  | .Constant _ (.ConNeg _ _) _ => return PyLauType.Int
  -- String literals
  | .Constant _ (.ConString _ _) _ => return PyLauType.Str
  -- Boolean literals
  | .Constant _ (.ConTrue _) _
  | .Constant _ (.ConFalse _) _
  | .BoolOp _ _ _
  | .Compare _ _ _ _=> return PyLauType.Bool
  | .Constant _ (.ConNone _) _ => return PyLauType.None
  -- Variable references
  | .Name _ n _ =>
      match ctx.variableTypes.find? (λ v => v.fst == n.val) with
      | some (_, ty) => return ty
      | _ =>
        if ctx.moduleGlobals.contains n.val then return PyLauType.Any
        else return PyLauType.Package
  | .Attribute _ v attr _ =>
    let vty ← inferExprType ctx v
    match tryLookupFieldHighType ctx vty attr.val with
      | some ty => return (highTypeToPyLauType ty)
      | none => return PyLauType.Any
  -- Binary operations
  | .BinOp _ _ _ _ => return PyLauType.Any

  -- Unary operations
  | .UnaryOp _ _ _ => return PyLauType.Any

  -- JoinedStr (f-strings) produce strings
  | .JoinedStr _ _ => return PyLauType.Str
  -- FormattedValue produces string-typed Any
  | .FormattedValue _ _ _ _ => return PyLauType.Str

  | .Call _ f args kwargs =>
    getFunctionReturnType ctx f args.val kwargs.val.toList

  | _ => return PyLauType.Any

partial def getFunctionReturnType (ctx : TranslationContext) (func: expr SourceRange) (args : Array (expr SourceRange))
    (kwords : List (keyword SourceRange) := [])
    : Except TranslationError String := do
  match resolveDispatch ctx func args kwords with
  | .ok (some classname) => return classname
  | .error e => throw e
  | .ok none =>
    let (fname, _) ← refineFunctionCallExpr ctx func
    match ctx.functionSignatures.find? (λ f => f.name == fname) with
      | some funcDecl =>
        match funcDecl.ret with
        | some retInfo => return highTypeToPyLauType retInfo.laurelType.val
        | none => return PyLauType.Any
      | _ => return PyLauType.Any


/-
Python function call can be caller.function_name(arg1, arg2, ...)
If a is a variable, and type of a can be inferred, then the call should be translated to TypeOfcaller_function_name (caller, arg1, arg2)
If a is a variable, and type of a can NOT be inferred, then the call should be translated to AnyType_function_name (TypeOf(caller), caller, arg1, arg2)
If a is a package, this should be translated to a_function_name (arg1, arg2)
If the function_name is a class, add __init__ into it
The following function return a tuple (translated function name, first argument, is the first argument of unknown type)
-/

/-- Coerce an expression to Any if its inferred type is a Composite class.
    Composite values are replaced with a Hole (unconstrained Any value)
    since Composite→Any coercion is not yet modeled. This limits
    bug-finding ability but avoids type unification errors. -/
partial def coerceToAny (ctx : TranslationContext) (expr : expr SourceRange)
    (translated : StmtExprMd) : Except TranslationError StmtExprMd := do
  let ty ← inferExprType ctx expr
  if isCompositeType ctx ty then
    pure <| mkStmtExprMd (.Hole)
  else if ty == PyLauType.DictStrAny then
    pure <| mkStmtExprMd (.Call none "from_DictStrAny" [translated] [])
  else pure translated

partial def refineFunctionCallExpr (ctx : TranslationContext) (func: expr SourceRange) :
      Except TranslationError (String × Option (expr SourceRange) × Bool) := do
  match func with
    | .Name _ n _ => return (reMapFunctionName ctx n.val, none , false)
    | .Attribute _ v attr _ =>
        let callerTy ←  inferExprType ctx v
        let callname := attr.val
        if isPackage ctx v then
          return (pyExprToString func, none, false)
        else
        if callerTy == PyLauType.Any then
          -- Check if this is self.field where the field was initialized via
          -- dispatch (e.g. self.client = boto3.client('s3')).
          let dispatchTy : Option String := match v with
            | .Attribute _ (.Name _ selfName _) fieldAttr _ =>
              if selfName.val == "self" then
                match ctx.currentClassName with
                | some cn => ctx.dispatchFieldTypes[cn]?.bind (·[fieldAttr.val]?)
                | none => none
              else none
            | _ => none
          match dispatchTy with
          | some ty =>
            let resolvedTy :=
              match ctx.importedSymbols[ty]? with
              | some (ImportedSymbol.compositeType laurelName) => laurelName
              | _ => ty
            let unprefixedTy := ctx.compositeTypeReverse[ty]?
            -- Try three name-mangling strategies for the method:
            let candidates := [
              -- 1. Raw dispatch name from overload table (e.g., "s3_S3Client@method")
              manglePythonMethod ty callname,
              -- 2. Laurel-resolved name with module prefix (e.g., "boto3_s3_S3Client@method")
              manglePythonMethod resolvedTy callname] ++
              -- 3. Python-visible short name (e.g., "S3Client@method" from `from mod import S3Client`)
              (match unprefixedTy with | some u => [manglePythonMethod u callname] | none => [])
            let funcName := candidates.find? (ctx.importedSymbols.contains ·)
              |>.getD (manglePythonMethod resolvedTy callname)
            return (funcName, some v, false)
          | none =>
            return (manglePythonMethod "AnyTyInstance" callname, some v, true)
        else
          let resolvedTy :=
            match ctx.importedSymbols[callerTy]? with
            | some (ImportedSymbol.compositeType laurelName) => laurelName
            | _ => callerTy
          return (manglePythonMethod resolvedTy callname, some v, false)
    | _ => throw (.internalError s!"{repr func} is not a function")

--Kwargs can be a single Dict variable: func_call (**var) or a normal Kwargs (key1 = val1, key2 =val2 ...)
partial def translateDictKWords (ctx : TranslationContext) (kw : keyword SourceRange)
    : Except TranslationError (String × StmtExprMd) := do
  match kw with
  | .mk_keyword _ name expr =>
    let expr ← translateExpr ctx expr
    match name.val with
    | some n => return (n.val, expr)
    | none => throw (.internalError "Expected keyname for Dict Kwargs")

partial def pyKwordsToHashMap (kwords : List (keyword SourceRange)) : Std.HashMap String (expr SourceRange) :=
  kwords.foldl (λ hashmap kw =>
    match kw with
      | .mk_keyword _ name expr =>
        match name.val with
        | some n => hashmap.insert n.val expr
        | none => hashmap)
    {}

partial def isVarKwargs (kwords : List (keyword SourceRange)) : Bool :=
  if kwords.length == 0 then false else
  match kwords[0]! with
  | .mk_keyword _ name _ =>
    match name.val with
    | some _ => false
    | none => true

partial def translateVarKwargs (ctx : TranslationContext) (kwords : List (keyword SourceRange)) : Except TranslationError StmtExprMd := do
  match kwords[0]! with
  | .mk_keyword _ name expr =>
    match name.val with
    | some _ => throw (.internalError s!"Keyword arg should be a Dict")
    | none =>
        let expr ← translateExpr ctx expr
        return expr

partial def translateKwargs (ctx : TranslationContext) (kwords : List (keyword SourceRange)): Except TranslationError StmtExprMd := do
  if isVarKwargs kwords then
    translateVarKwargs ctx kwords
  else
    let kws_and_exprs ← kwords.mapM (translateDictKWords ctx)
    let ret := DictStrAny_mk kws_and_exprs
    return ret

partial def removePosargsFromKwargs (kwords : List (keyword SourceRange)) (funcDecl: PythonFunctionDecl) : List (keyword SourceRange) :=
  kwords.filter (λ kw => match kw with
    | .mk_keyword _ name _ =>
      match name.val with
        | some n => n.val ∉ funcDecl.args.map (·.name)
        | none => true)

partial def combinePositionalAndKeywordArgs
    (posArgs: List (expr SourceRange))
    (kwords : List (keyword SourceRange))
    (funcDecl: Option PythonFunctionDecl)
    (displayName : String := "")
    (callRange : SourceRange)
      : Except TranslationError ((List (expr SourceRange)) × (List (keyword SourceRange)) × Bool):= do
  match funcDecl with
  | some funcDecl =>
    let name := if displayName.isEmpty then funcDecl.name else displayName
    let kwordArgs := removePosargsFromKwargs kwords funcDecl
    if funcDecl.kwargsName.isNone && kwordArgs.length > 0 then
      let extraNames := kwordArgs.filterMap fun kw => match kw with
        | .mk_keyword _ name _ => name.val.map (·.val)
      throwUserError callRange
        s!"'{name}' called with unknown keyword arguments: {extraNames}"
    let kwords := pyKwordsToHashMap kwords
    -- Extra positional args beyond the signature are an arity error.
    if posArgs.length > funcDecl.args.length then
      throwUserError callRange
        s!"'{name}' called with too many positional arguments: expected at most {funcDecl.args.length}, got {posArgs.length}"
    let unprovidedPosArgs := funcDecl.args.drop posArgs.length
    --every unprovided positional args must have a default value in the function signature or be provided in the kwargs
    let missingArgs := unprovidedPosArgs.filter fun arg =>
      !(arg.name ∈ kwords.keys) && arg.default.isNone
    if missingArgs.length > 0 then
      let missingNames := missingArgs.map (·.name)
      throwUserError callRange s!"'{name}' called with missing required arguments: {missingNames}"
    let filledPosArgs ←
      unprovidedPosArgs.mapM (λ arg =>
        match kwords.get? arg.name with
          | some expr => return expr
          | none => match arg.default with
                | some val => return val
                | _ => throw (.typeError s!"'{name}' missing required argument '{arg.name}'"))
    let posArgs := posArgs ++ filledPosArgs
    return (posArgs, kwordArgs, funcDecl.kwargsName.isSome)
  | _ => return (posArgs, kwords, false)


/-- Translate an expression used as a method receiver, building FieldSelect
    chains for UserDefined composite fields without coercion. Falls back to
    translateExpr for non-composite or non-attribute expressions. -/
partial def translateExprAsReceiver (ctx : TranslationContext)
    (e : expr SourceRange) : Except TranslationError StmtExprMd := do
  match e with
  | .Attribute _ obj fieldAttr _ =>
    let objType ← inferExprType ctx obj
    match tryLookupFieldHighType ctx objType fieldAttr.val with
    | some (.UserDefined _) =>
      let objExpr ← translateExprAsReceiver ctx obj
      pure <| mkStmtExprMd (StmtExpr.Var (.Field objExpr fieldAttr.val))
    | _ => translateExpr ctx e
  | _ => translateExpr ctx e

/-- Return variables whose values are reachable from an expression passed to
    an unmodeled call. Access chains retain their base root, while aggregate
    and conditional expressions may expose roots from any contained value. -/
private partial def mutableRootNames (e : expr SourceRange) : List String :=
  match e with
  | .Name _ name _ => [name.val]
  | .Attribute _ value _ _
  | .Subscript _ value _ _
  | .Starred _ value _
  | .Await _ value
  | .YieldFrom _ value => mutableRootNames value
  | .NamedExpr _ target value =>
    mutableRootNames target ++ mutableRootNames value
  | .BoolOp _ _ values =>
    values.val.toList.flatMap mutableRootNames
  | .IfExp _ _ body orelse =>
    mutableRootNames body ++ mutableRootNames orelse
  | .Dict _ keys values =>
    (keys.val.toList.flatMap fun key =>
      match key with
      | .some_expr _ value => mutableRootNames value
      | .missing_expr _ => []) ++
      values.val.toList.flatMap mutableRootNames
  | .Set _ values
  | .List _ values _
  | .Tuple _ values _ =>
    values.val.toList.flatMap mutableRootNames
  | .Call _ func args keywords =>
    let receiverRoots := match func with
      | .Attribute _ receiver _ _ => mutableRootNames receiver
      | _ => []
    receiverRoots ++
      args.val.toList.flatMap mutableRootNames ++
      keywords.val.toList.flatMap fun keyword =>
        match keyword with
        | .mk_keyword _ _ value => mutableRootNames value
  | _ => []

private partial def shouldHavocUnmodeledCallRoot
    (ctx : TranslationContext) (name : String) : Bool :=
  if isScopedModuleGlobal ctx name then
    true
  else
    -- A call cannot rebind the caller's locals, so only Any-family
    -- bindings are havocked; reassigning a composite-typed binding to an
    -- Any hole fails Laurel type-checking.
    match ctx.variableTypes.find? (fun entry => entry.1 == name) with
    | some (_, ty) =>
      ty == PyLauType.Any || ty == PyLauType.ListAny ||
        ty == PyLauType.ListStr || ty == PyLauType.DictStrAny
    | none => false

private partial def mkUnmodeledCallRootHavoc (ctx : TranslationContext)
    (name : String) (source : FileRange)
    : Except TranslationError (List StmtExprMd) := do
  let holeType ←
    if isScopedModuleGlobal ctx name then
      pure AnyTy
    else
      match ctx.variableTypes.find? (fun entry => entry.1 == name) with
      | some (_, ty) => translateType ctx ty
      | none => pure AnyTy
  return [mkStmtExprMdWithLoc
    (StmtExpr.Assign [mkVariableMd (.Local name)]
      (mkStmtExprMd (.Hole false (some holeType)))) source]

/-- Translate a Python call expression to Laurel.
    Tries factory dispatch, then method dispatch on typed variables,
    then falls back to a static call by flattened name. -/
partial def translateCall (ctx : TranslationContext)
                          (f : expr SourceRange)
                          (args : List (expr SourceRange))
                          (kwords : List (keyword SourceRange))
    : Except TranslationError StmtExprMd := do
  if let .Name _ name _ := f then
    if isScopedModuleGlobal ctx name.val then
      throw (.unsupportedConstruct
        s!"calling a value stored in variable '{name.val}' is not supported"
        (toString (repr f)))
  -- Step 1: factory dispatch (e.g., boto3.client('iam'))
  -- Suppressed when translating the RHS of self.field assignments to avoid
  -- composite coercion issues; dispatch-initialized fields are tracked
  -- separately via dispatchFieldTypes.
  if !ctx.suppressDispatch then
    if let some className ← resolveDispatch ctx f args.toArray kwords then
      return mkStmtExprMd (.New className)
  -- Reset suppressDispatch so nested calls within the RHS are not affected
  let ctx := {ctx with suppressDispatch := false}
  -- Step 2: method call on typed variable (e.g., iam.get_role())
  --   Resolve to ClassName_method(obj, args)

  let (funcName, opt_firstarg, unknowtype) ←  refineFunctionCallExpr ctx f
  if !hasModel ctx funcName then
    if opt_firstarg.isSome && !unknowtype then
      -- Only report "Unknown method" when the receiver type has an
      -- exhaustive spec, meaning unmodeled methods are genuine errors.
      let typePrefix := funcName.splitOn "@" |>.head!
      if isExhaustiveType ctx typePrefix then
        let (methodName, range) := match f with
          | .Attribute range _ attr _ => (attr.val, range)
          | _ => (funcName, .none)
        throwUserError range s!"Unknown method '{methodName}'"
    -- Havoc every reachable value root that the unmodeled call may mutate.
    -- Module globals need the same conservative treatment as locals; otherwise
    -- later assertions can incorrectly reuse their pre-call value.
    let receiverRoots := match f with
      | .Attribute _ receiver _ _ => mutableRootNames receiver
      | _ => []
    let argumentRoots := args.flatMap mutableRootNames
    let keywordRoots := kwords.flatMap fun keyword =>
      match keyword with
      | .mk_keyword _ _ value => mutableRootNames value
    let havocNames := (receiverRoots ++ argumentRoots ++ keywordRoots).foldl
      (init := ([] : List String)) fun names name =>
        if name ∈ names || !shouldHavocUnmodeledCallRoot ctx name then
          names
        else
          names ++ [name]
    let havocSource := sourceRangeToSource ctx.filePath f.ann
    let evaluatedNames :=
      (Resolution.collectNameReadsExpr f ++
        args.flatMap Resolution.collectNameReadsExpr ++
        kwords.flatMap fun keyword =>
          match keyword with
          | .mk_keyword _ _ value => Resolution.collectNameReadsExpr value)
        |>.map fun name => name.toLaurel.text
    let boundNames := evaluatedNames.foldl (init := ([] : List String)) fun names name =>
      if name ∈ names || !isScopedModuleGlobal ctx name then names else names ++ [name]
    let boundChecks := boundNames.map fun name =>
      let isBound := mkStmtExprMdWithLoc
        (StmtExpr.Var (.Local (moduleGlobalBoundRefName name))) havocSource
      mkStmtExprMdWithLoc
        (StmtExpr.Assert isBound (some s!"global '{name}' is bound") true) havocSource
    let havocStmts := (← havocNames.mapM fun name =>
      mkUnmodeledCallRootHavoc ctx name havocSource).flatten
    let preamble := boundChecks ++ havocStmts
    if preamble.isEmpty then
      return mkStmtExprMd .Hole
    else
      return mkStmtExprMd (.Block (preamble ++ [mkStmtExprMd .Hole]) none [] none)
  -- Step 3: translate the resolved call
  let methodName := match f with
    | .Attribute _ _ attr _ => attr.val
    | _ => funcName
  let callRange := match f with
    | .Attribute range _ _ _ => range
    | .Name range _ _ => range
    | _ => .none
  let funcDecl := ctx.functionSignatures.find? fun x => (x.name == funcName || x.name == funcName ++ "@__init__")
  if funcDecl.isNone && kwords.length > 0 then
    throwUserError f.ann s!"Undeclared function '{funcName}' called with keyword args"
  -- Emit the final call, handling Name vs Attribute dispatch and transparent procedures.
  let callMd := sourceRangeToSource ctx.filePath callRange
  let emitCall (callArgs : List StmtExprMd) : Except TranslationError StmtExprMd := do
    let mkCall (name : String) := mkStmtExprMdWithLoc (StmtExpr.Call none name callArgs []) callMd
    -- Check for len() on Composite types (class instances without __len__)
    if funcName == "Any_len_to_Any" && args.length == 1 then
      match inferExprType ctx args[0]! with
      | .ok argType =>
        if isCompositeType ctx argType then
          throwUserError f.ann s!"len() is not supported on '{argType}' (no __len__ method)"
      | .error _ => pure ()
    match f with
    | .Name  _ _ _ =>
        -- If calling str() on a composite-typed variable, use $composite_to_string_any_<type>
        -- so that heap parameterization adds the heap dependency.
        let funcName' :=
          if funcName == "to_string_any" && args.length == 1 then
            match inferExprType ctx args[0]! with
            | .ok argType =>
              if isCompositeType ctx argType then
                compositeToStringAnyName argType
              else funcName
            | .error _ => funcName
          else funcName
        return mkCall funcName'
    | .Attribute _ val _attr _ =>
        let target_trans ← translateExprAsReceiver ctx val
        if opt_firstarg.isSome then
          if let some (ImportedSymbol.procedure _ _ true) := ctx.importedSymbols[funcName]? then
            return mkCall funcName
          else if funcName ∈ ctx.userFunctions then
            -- funcName is already resolved to "ClassName@method" using the
            -- receiver's *static* type (from refineFunctionCallExpr). If the
            -- class is involved in inheritance, the runtime type may differ
            -- (e.g., variable typed as Base could hold a Child instance),
            -- so the static resolution may be wrong. Emit a Hole in that case.
            let classPrefix := funcName.splitOn "@" |>.head!
            if ctx.classesInHierarchy.contains classPrefix then
              return mkStmtExprMdWithLoc (.Hole) callMd
            let callWithSelf := mkStmtExprMdWithLoc
              (StmtExpr.Call none funcName (target_trans :: callArgs) []) callMd
            return callWithSelf
          else
            return mkStmtExprMdWithLoc (.Hole) callMd
        else return mkCall funcName
    | _ => throw (.unsupportedConstruct "Invalid call construct" (toString (repr f)))
  -- When ** is used at the call site and we have a known function signature,
  -- expand the dictionary into individual arguments using DictStrAny_get
  if isVarKwargs kwords && funcDecl.isSome then
    let funcDecl := funcDecl.get!
    let name := if methodName.isEmpty then funcDecl.name else methodName
    if args.length > funcDecl.args.length then
      throwUserError callRange
        s!"'{name}' called with too many positional arguments: expected at most {funcDecl.args.length}, got {args.length}"
    let trans_posArgs ← args.mapM (translateExpr ctx)
    let trans_dict ← translateVarKwargs ctx kwords
    let remainingParams := funcDecl.args.drop args.length
    let trans_dictArgs := remainingParams.map fun arg =>
      DictStrAny_get_param trans_dict arg.name arg.default.isSome
    let allArgs := trans_posArgs ++ trans_dictArgs
    let rawDict := mkStmtExprMd (.Call none "Any..as_Dict!" [trans_dict] [])
    let remainingKwargs := remainingParams.foldl (init := rawDict) fun dict arg =>
      mkStmtExprMd (.Call none "DictStrAny_remove"
        [dict, mkStmtExprMd (.LiteralString arg.name)] [])
    let kwargsArg :=
      if funcDecl.kwargsName.isSome then
        [remainingKwargs]
      else []
    -- Emit type assertions: if a key is present in the dict, its value
    -- must match the declared parameter type. This catches {"key": None}
    -- where the parameter type is str/int/bool/float.
    let mut typeAsserts : Array StmtExprMd := #[]
    let dictExpr := mkStmtExprMd (.Call none "Any..as_Dict!" [trans_dict] [])
    for arg in remainingParams do
      if arg.typeTesters.size > 0 then
        let keyPresent := mkStmtExprMd (.Call none "DictStrAny_contains"
          [dictExpr, mkStmtExprMd (.LiteralString arg.name)] [])
        let val := DictStrAny_get_param trans_dict arg.name true
        let checks := arg.typeTesters.map fun callee =>
          mkStmtExprMd (.Call none (mkId callee) [val] [])
        let isCorrectType := createBoolOrExpr checks.toList
        let cond := mkStmtExprMd (.Call none (mkId Operation.Implies.procName) [keyPresent, isCorrectType] [])
        typeAsserts := typeAsserts.push (mkStmtExprMd (.Assert cond none true))
    let typeAssertsOrdered := typeAsserts.toList
    let call ← emitCall (allArgs ++ kwargsArg)
    if typeAssertsOrdered.isEmpty then
      return call
    else
      return mkStmtExprMd (.Block (typeAsserts.toList ++ [call]) none [] none)
  else
  let (args, kwords, funcdecl_hasKwargs) ←
    combinePositionalAndKeywordArgs args kwords funcDecl methodName callRange
  let trans_args ← args.mapM (translateExpr ctx)
  let trans_kwords ← translateKwargs ctx kwords
  let trans_kwords_exprs :=
    if kwords.length == 0 then
      if funcdecl_hasKwargs then [DictStrAny_empty] else []
    else [trans_kwords]
  emitCall (trans_args ++ trans_kwords_exprs)


end

/-! ## Statement Translation

Translate Python statements to Laurel StmtExpr nodes.
These functions are mutually recursive.
-/

private def hasErrorOutput (sig : CoreProcedureSignature) : Bool :=
  sig.outputs.length > 0 && sig.outputs.getLast! == "Error"

def withException (ctx : TranslationContext) (funcname: String) : Bool :=
  match ctx.importedSymbols[funcname]? with
  | some (ImportedSymbol.function _) => false
  | some (ImportedSymbol.procedure _ sig _) => hasErrorOutput sig
  | _ =>
    match ctx.preludeProcedures[funcname]? with
    | some sig => hasErrorOutput sig
    | none => false

def freeVarMd (name: String) := mkVariableMd (.Local name)
def freeVarExpr (name: String) := mkStmtExprMd (.Var (.Local name))
def maybeExceptVar := freeVarMd "maybe_except"
def nullcall_var := freeVarMd "nullcall_ret"

private def importBoundNames (s : stmt SourceRange) : List String :=
  let aliasName (fromImport : Bool) (a : alias SourceRange) :=
    match a with
    | .mk_alias _ name asName =>
      let defaultName :=
        if fromImport then name.val else (name.val.splitOn ".").head!
      asName.val.map (·.val) |>.getD defaultName
  match s with
  | .Import _ aliases => aliases.val.toList.map (aliasName false)
  | .ImportFrom _ _ aliases _ => aliases.val.toList.map (aliasName true)
  | _ => []

private def markModuleGlobalBound (ctx : TranslationContext) (name : String)
    (source : FileRange) (stmts : List StmtExprMd) : List StmtExprMd :=
  if isScopedModuleGlobal ctx name then
    stmts ++ [mkStmtExprMdWithLoc
      (.Assign [mkVariableMd (.Local (moduleGlobalBoundRefName name))]
        (mkStmtExprMd (.LiteralBool true))) source]
  else
    stmts

/-- Walk an expression tree and extract any nested multi-output procedure calls
    into preceding multi-target assignments. Returns (preamble, rewritten expr).
    Uses a mutable counter for unique variable names. -/
def extractMultiOutputCalls (ctx : TranslationContext) (e : StmtExprMd)
    : StateM Nat (List StmtExprMd × StmtExprMd) := do
  match _h : e.val with
  | .Call none callee args tyArgs =>
    if withException ctx callee.text then
      -- Multi-output call: extract into a temp assignment and add exception check
      let n ← get
      set (n + 1)
      let varName := s!"{pythonGeneratedPrefix}mo_{n}"
      let varDecl := mkVarDeclInit varName AnyTy AnyNone
      let assign := mkStmtExprMdWithLoc (StmtExpr.Assign
        [mkVariableMd (.Local varName), maybeExceptVar]
        (mkStmtExprMdWithLoc (.Call none callee args tyArgs) e.source)) e.source
      let varRef := mkStmtExprMdWithLoc (StmtExpr.Var (.Local varName)) e.source
      return ([varDecl, assign], varRef)
    else
      -- Recurse into arguments
      let results ← args.attach.mapM fun ⟨arg, _⟩ => extractMultiOutputCalls ctx arg
      let preamble := (results.map (fun (pre, _) => pre)).flatten
      let newArgs := results.map (·.2)
      if preamble.isEmpty then
        return ([], e)
      else
        return (preamble, mkStmtExprMdWithLoc (.Call none callee.text newArgs tyArgs) e.source)
  | .IfThenElse cond thenBr elseBr =>
    let (preCond, cond') ← extractMultiOutputCalls ctx cond
    let (preThen, then') ← extractMultiOutputCalls ctx thenBr
    let preElse ← elseBr.attach.mapM fun ⟨br, _⟩ => extractMultiOutputCalls ctx br
    let thenExpr :=
      if preThen.isEmpty then
        then'
      else
        mkStmtExprMdWithLoc (.Block (preThen ++ [then']) none [] none) thenBr.source
    let elseExpr := preElse.map fun (pre, else') =>
      if pre.isEmpty then
        else'
      else
        mkStmtExprMdWithLoc (.Block (pre ++ [else']) none [] none) else'.source
    let anyRewrite := !preCond.isEmpty || !preThen.isEmpty ||
      preElse.any (fun (pre, _) => !pre.isEmpty)
    if anyRewrite then
      return (preCond, mkStmtExprMdWithLoc
        (.IfThenElse cond' thenExpr elseExpr) e.source)
    else
      return ([], e)
  | _ => return ([], e)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := AstNode.sizeOf_val_lt e)
  all_goals (try term_by_mem)
  all_goals (cases e; simp_all; omega)

/-- Translate an expression and extract any nested multi-output calls into
    preceding statements. -/
def translateExprExtractingCalls (ctx : TranslationContext) (e : expr SourceRange)
    (counter : Nat) : Except TranslationError (List StmtExprMd × StmtExprMd × Nat) := do
  let expr ← translateExpr ctx e
  let ((preamble, expr'), cnt) := (extractMultiOutputCalls ctx expr).run counter
  return (preamble, expr', cnt)

partial def translateAssign  (ctx : TranslationContext)
                             (lhs: expr SourceRange)
                             (annotation: Option (expr SourceRange) )
                             (rhs: expr SourceRange)
                             (source: FileRange)
                    : Except TranslationError (TranslationContext × List StmtExprMd × Bool) := do
  -- Returns (ctx, stmts, typeAssertSafe) where typeAssertSafe indicates
  -- whether a post-assignment type assertion on the target variable is valid.
  -- It is safe when translateAssign produces a simple assignment (the variable
  -- holds the assigned value), but not for complex translations like tuple
  -- unpacking or composite __init__ calls.
  -- Tuple unpacking: a, b = rhs  →  tmp = rhs; a = tmp[0]; b = tmp[1]
  if let .Tuple _ elts _ := lhs then
    let sr := lhs.ann
    let freshVar := s!"tuple_{sr.start.byteIdx}"
    let tmpRef := expr.Name sr ⟨sr, freshVar⟩ (expr_context.Load sr)
    let (tmpCtx, tmpStmts, _) ← translateAssign ctx
      (expr.Name sr ⟨sr, freshVar⟩ (expr_context.Store sr)) annotation rhs source
    let mut curCtx := tmpCtx
    let mut stmts : List StmtExprMd := tmpStmts
    for h : i in [:elts.val.size] do
      let elt := elts.val[i]
      let idx := expr.Constant sr (constant.ConPos sr ⟨sr, i⟩) ⟨sr, none⟩
      let subscriptRhs := expr.Subscript sr tmpRef idx (expr_context.Load sr)
      let (newCtx, eltStmts, _) ← translateAssign curCtx elt none subscriptRhs source
      curCtx := newCtx
      stmts := stmts ++ eltStmts
    return (curCtx, stmts, false)
  -- Suppress factory dispatch when translating the RHS of self.field assignments
  -- to avoid composite coercion issues; dispatch-initialized fields are tracked
  -- separately via dispatchFieldTypes for method resolution.
  let isSelfFieldAssign := match lhs with
    | .Attribute _ (.Name _ name _) _ _ => name.val == "self" && ctx.currentClassName.isSome
    | _ => false
  let rhsCtx := if isSelfFieldAssign then {ctx with suppressDispatch := true} else ctx
  let extractionSeed :=
    if rhs.ann.isNone then
      -- Fallback: hash the expression text to get a unique-enough seed
      let text := pyExprToString lhs ++ " <- " ++ pyExprToString rhs
      text.foldl (fun acc ch => acc * 131 + ch.toNat) 0
    else
      -- Use byte offset directly — globally unique per source position
      rhs.ann.start.byteIdx
  let (moExtracts, rhs_trans, _) ← translateExprExtractingCalls rhsCtx rhs extractionSeed
  -- Use the statement's source location for extracted assignments so that
  -- diagnostics (e.g. requires checks) report the statement position.
  let moExtracts := moExtracts.map fun s => ⟨s.val, source⟩
  -- When an unmodeled call produces a Hole, also havoc maybe_except since
  -- the call is a black box that could throw any exception.
  let rhsIsCall := match rhs with | .Call _ _ _ _ => true | _ => false
  if let .Hole := rhs_trans.val then
  {
    let exceptHavoc :=
      if rhsIsCall then
        [mkStmtExprMdWithLoc (StmtExpr.Assign [maybeExceptVar] (mkStmtExprMd (.Hole false none))) source]
      else []
    match lhs with
    | .Name _ n _ =>
      if n.val ∈ ctx.variableTypes.unzip.1 then
        let target := mkVariableMd (.Local n.val)
        let stmts := markModuleGlobalBound ctx n.val source
          [mkStmtExprMd (StmtExpr.Assign [target] rhs_trans)]
        return (ctx, stmts ++ exceptHavoc, true)
      else
        -- Use type annotation if it matches a known composite type
        let annType := annotation.map (fun a => pyExprToString a) |>.getD "Any"
        let (varTy, trackType) ← match ctx.importedSymbols[annType]? with
          | some (ImportedSymbol.compositeType laurelName) =>
            pure (mkHighTypeMd (.UserDefined (mkId laurelName)), laurelName)
          | some _ =>
            throw (.userPythonError lhs.ann s!"'{annType}' is not a type")
          | _ => pure (AnyTy, "Any")
        let initStmt := mkVarDeclInit n.val varTy (mkStmtExprMd .Hole)
        let newctx := {ctx with variableTypes:=(n.val, trackType)::ctx.variableTypes}
        let stmts := markModuleGlobalBound ctx n.val source [initStmt]
        return (newctx, stmts ++ exceptHavoc, true)
    | _ => return (ctx, [mkStmtExprMd .Hole] ++ exceptHavoc, false)
  }
  let mut newctx := ctx
  match lhs with
    | .Name _ n _ =>
        let target := mkVariableMd (.Local n.val)
        let assignStmts := match rhs_trans.val with
        | .Call none fnname args _ =>
            if let some (ImportedSymbol.compositeType laurelName) := ctx.importedSymbols[fnname.text]? then
              let resolvedId := mkId laurelName
              let newExpr := mkStmtExprMd (StmtExpr.New resolvedId)
              let varType := mkHighTypeMd (.UserDefined resolvedId)
              let selfRef := mkStmtExprMd (StmtExpr.Var (.Local n.val))
              let initStmt := mkInstanceMethodCall laurelName "__init__" selfRef args source
              if n.val ∈ ctx.variableTypes.unzip.1 then
                let assignStmt := mkStmtExprMdWithLoc (StmtExpr.Assign [target] newExpr) source
                [assignStmt, initStmt]
              else
                let newStmt := mkVarDeclInitWithLoc n.val varType newExpr source
                [newStmt, initStmt]
            else if withException ctx fnname.text then
              [mkStmtExprMdWithLoc (StmtExpr.Assign [target, maybeExceptVar] rhs_trans) source]
            else
                [mkStmtExprMdWithLoc (StmtExpr.Assign [target] rhs_trans) source]
        | .New className =>
            if n.val ∈ ctx.variableTypes.unzip.1 then
              [mkStmtExprMdWithLoc (StmtExpr.Assign [target] rhs_trans) source]
            else
              let varType := mkHighTypeMd (.UserDefined className)
              let newStmt := mkVarDeclInitWithLoc n.val varType rhs_trans source
              [newStmt]
        | _ => [mkStmtExprMdWithLoc (StmtExpr.Assign [target] rhs_trans) source]
        newctx := match rhs_trans.val with
        | .Call none fnname _ _ =>
            if let some (ImportedSymbol.compositeType laurelName) := ctx.importedSymbols[fnname.text]? then
              {newctx with variableTypes:= newctx.variableTypes ++ [(n.val, laurelName)]}
            else newctx
        | .New className =>
            {newctx with variableTypes:= newctx.variableTypes ++ [(n.val, className.text)]}
        | _=> newctx
        if n.val ∈ newctx.variableTypes.unzip.1 then
          return (newctx,
            moExtracts ++ markModuleGlobalBound ctx n.val source assignStmts, true)
        else
          let inferType ← inferExprType ctx rhs
          let type := match annotation with
          | none => inferType
          | some annotation =>
               let annStr := pyExprToString annotation
               -- If the annotation isn't a recognized type, prefer the
               -- inferred type from the RHS (e.g., overload dispatch).
               if isKnownType ctx annStr then annStr else inferType
          let initStmt := mkVarDeclInit n.val AnyTy AnyNone
          newctx := {ctx with variableTypes:=(n.val, type)::ctx.variableTypes}
          return (newctx,
            moExtracts ++ markModuleGlobalBound ctx n.val source
              (initStmt :: assignStmts), true)
    | .Subscript _ _ _ _ =>
        match getSubscriptList lhs with
        | target :: slices =>
            let target ← translateExpr ctx target
            let slices ← slices.mapM (translateExpr ctx)
            let source := sourceRangeToSource ctx.filePath lhs.toAst.ann
            let anySetsExpr := mkStmtExprMdWithLoc (StmtExpr.Call none "Any_sets!" [ListAny_mk slices, target, rhs_trans] []) source
            let assignStmts := [mkStmtExprMdWithLoc (StmtExpr.Assign [← stmtExprToVar target] anySetsExpr) source]
            return (ctx, moExtracts ++ assignStmts, false)
        | _ =>  throw (.internalError "Invalid Subscript Expr")
    | .Attribute _ obj attr _ =>
      match obj with
      | .Name _ name _ =>
        if isScopedUnsupportedModuleGlobal ctx name.val then
          throw (.unsupportedConstruct
            s!"attribute write on module variable '{name.val}' with composite or type-alias value is not supported"
            (toString (repr lhs)))
        else if isScopedModuleGlobal ctx name.val then
          let isBound := mkStmtExprMdWithLoc
            (StmtExpr.Var (.Local (moduleGlobalBoundRefName name.val))) source
          let check := mkStmtExprMdWithLoc
            (StmtExpr.Assert isBound (some s!"global '{name.val}' is bound") true) source
          let base := mkStmtExprMdWithLoc (StmtExpr.Var (.Local name.val)) source
          let fieldAccess := mkVariableMd (.Field base attr.val)
          let assignStmt := mkStmtExprMdWithLoc
            (StmtExpr.Assign [fieldAccess] rhs_trans) source
          return (ctx, moExtracts ++ [check, assignStmt], true)
        else if name.val == "self" && ctx.currentClassName.isSome then
          -- self.field : type = value in a method
          let fieldAccess := mkVariableMd (.Field
            (mkStmtExprMd (StmtExpr.Var (.Local "self")))
            attr.val)
          -- When the annotation is a composite type, the RHS (which is Any)
          -- cannot be assigned directly; use New to initialize the field.
          let rhs' ← match annotation with
            | some ann =>
              let annStr := pyExprToString ann
              if let some (.compositeType laurelName) := ctx.importedSymbols[annStr]? then
                pure (mkStmtExprMd (StmtExpr.New (mkId laurelName)))
              else pure rhs_trans
            | none => pure rhs_trans
          let assignStmt := mkStmtExprMdWithLoc (StmtExpr.Assign [fieldAccess] rhs') source
          return (ctx, moExtracts ++ [assignStmt], true)
        else
          let targetExpr ← translateExpr ctx lhs  -- This will handle self.field via translateExpr
          let assignStmt := mkStmtExprMdWithLoc (StmtExpr.Assign [← stmtExprToVar targetExpr] rhs_trans) source
          return (ctx, moExtracts ++ [assignStmt], true)
      | _ => throw (.unsupportedConstruct "Assignment targets not yet supported" (toString (repr lhs)))
    | _ => throw (.unsupportedConstruct "Assignment targets not yet supported" (toString (repr lhs)))

/-- Extracts variable bindings from `with` statement items.
    Returns a list of (variable name, type) pairs, where type defaults to `Any`.
    Items without an `as` clause (e.g. `with open(...)`) are ignored. -/
partial def getWithItemsVars (withItems: List (withitem SourceRange))
    :List (String × String) :=
  withItems.filterMap fun item => match item with
    | .mk_withitem _ _ var =>
      match var.val with
        | some var => some (pyExprToString var, PyLauType.Any)
        | _ => none

/-- Extracts loop variables from a `for` loop target expression.
    Handles single var or tuple/list unpacking targets. -/
partial def getForLoopVars (targetIter: expr SourceRange) :List (String × String) :=
  match targetIter with
    | .Name _ n _ => [(n.val, PyLauType.Any)]  -- `for x in ...`
    | .Tuple _ tup _ | .List _ tup _ =>
        tup.val.toList.flatMap fun n => getForLoopVars n -- `for x, y in ...` or `for [x, y] in ...`
    | _ => []

def inferClassTypeFromLaurelExpr (ctx : TranslationContext) (value : expr SourceRange) : Option String :=
  let translated : Option String :=
    match translateExpr ctx value with
    | .ok {val := .New classname, ..} => classname.text
    | .ok {val := .Call none funcname _ _, ..} =>
        if isCompositeType ctx funcname.text then funcname.text else none
    | _ => none
  match value with
  | .Call _ (.Name _ className _) _ _ =>
    match ctx.importedSymbols[className.val]? with
    | some (.compositeType laurelName) => some laurelName
    | _ => translated
  | _ => translated

partial def collectDeclaredNamesAndTypes (ctx : TranslationContext) (stmts : List (stmt SourceRange)) : List (String × String) :=
  let rec go (s : stmt SourceRange) : List (String × String) :=
    match s with
    | .Assign _ lhs value _ =>
      let ty := (inferClassTypeFromLaurelExpr ctx value).getD PyLauType.Any
      let names := (lhs.val.toList.filter (λ e => match e with |.Name _ _ _ => true | _=> false)).map pyExprToString
      names.map (λ n => (n, ty))
    | .AnnAssign _ lhs annoTy value _ =>
      let ty := match value.val with
        | some value => (inferClassTypeFromLaurelExpr ctx value).getD $ pyExprToString annoTy
        | _ => pyExprToString annoTy
      [(pyExprToString lhs, ty)]
    | .If _ _ body elsebody => body.val.toList.flatMap go ++ elsebody.val.toList.flatMap go
    | .For _ targetIter _ body _ _
    | .AsyncFor _ targetIter _ body _ _ => getForLoopVars targetIter ++ (body.val.toList.flatMap go)
    | .While _ _ body _ => body.val.toList.flatMap go
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
        let handlers_bodies := handlers.val.toList.map (λ h => match h with
          | .ExceptHandler _ _ _ body => body.val.toList)
        let error_var := (handlers.val.toList.filterMap (λ h => match h with
          | .ExceptHandler _ _ errname _ => errname.val)).map (λ h => (h.val, "PythonError"))
        error_var ++ (body.val.toList.flatMap go) ++ (handlers_bodies.flatten.flatMap go)
          ++ (finalbody.val.toList.flatMap go) ++ (orelse.val.toList.flatMap go)
    | .With _ items body _
    | .AsyncWith _ items body _=> (getWithItemsVars items.val.toList) ++ (body.val.toList.flatMap go)
    | .Match _ _ cases => cases.val.toList.flatMap (λ c => match c with
          | .mk_match_case _ _ _ body => body.val.toList.flatMap go)
    | _ => []
  stmts.flatMap go

def createVarDeclStmtsAndCtx (ctx : TranslationContext) (newDecls : List (String × String))
    : Except TranslationError (List StmtExprMd × TranslationContext) := do
  let newDecls := newDecls.foldl (fun acc (n, ty) =>
      if acc.any (fun (an, _) => an == n) || ctx.variableTypes.any (fun (vn, _) => vn == n)
      then acc else acc ++ [(n, ty)]) []
  let hoistedDecls : List StmtExprMd ←  newDecls.mapM fun (name, tyStr) => do
      let ty ← translateType ctx tyStr
      pure $ mkVarDeclInit (name : String) ty (mkStmtExprMd .Hole)
  let hoistedCtx := { ctx with variableTypes := ctx.variableTypes ++
      (newDecls.map fun (n, ty) =>
        if isCompositeType ctx ty then (n, ty) else (n, PyLauType.Any)) }
  return (hoistedDecls, hoistedCtx)

--Check if a prelude function returns a value of Any type, which may be an exception (such as PAdd, PMul, ...)
def isMaybeExceptAnyFunc (ctx : TranslationContext) (funcName: String) : Bool := funcName ∈ ctx.maybeExceptionFunctions

partial def getMaybeExceptionExprs (ctx : TranslationContext) (e : StmtExprMd) : List StmtExprMd :=
  match e.val with
  | .Call none funcname args _ =>
    /-When the prelude function returns a value of Any type, which may be an exception, it should
    propagates the exceptions from its arguments (see the body of PAdd, PMul,..),
    so we don't need to recurse this function here.-/
    if isMaybeExceptAnyFunc ctx funcname.text then
      [e]
    else args.flatMap $ getMaybeExceptionExprs ctx
  | .IfThenElse cond thenBranch elseBranch =>
      ([cond, thenBranch] ++ elseBranch.toList).flatMap $ getMaybeExceptionExprs ctx
  | _ => []

/-- Build a single exception-check assert: `assert !Any..isexception(e)`. -/
def mkExceptionCheckAssert (e : StmtExprMd) (summary : String) : StmtExprMd :=
  let condExpr := mkStmtExprMd (.Call none (mkId Operation.Not.procName) [mkStmtExprMd $ .Call none "Any..isexception" [e] []] [])
  mkStmtExprMdWithLoc (.Assert condExpr (some summary) true) e.source

partial def getExceptionAssertions (ctx : TranslationContext) (e : StmtExprMd) : List StmtExprMd :=
  (getMaybeExceptionExprs ctx e).map fun mbe =>
    let funcName := match mbe.val with | .Call none f _ _ => f.text | _ => "expression"
    mkExceptionCheckAssert mbe s!"Check {funcName} exception"

/-- Check whether an expression tree contains a static `Call` to a user-defined
    function (procedure) or a multi-output prelude procedure.  Such calls are
    disallowed in pure contexts (e.g. assert bodies), so exception-check
    assertions that embed them must first extract the expression into a
    temporary variable.  See issue #1000. -/
partial def containsUserCall (ctx : TranslationContext) (e : StmtExprMd) : Bool :=
  match e.val with
  | .Call none callee args _ =>
    callee.text ∈ ctx.userFunctions ||
    withException ctx callee.text ||
    args.any (containsUserCall ctx)
  | .IfThenElse cond thenBranch elseBranch =>
    containsUserCall ctx cond || containsUserCall ctx thenBranch ||
      elseBranch.any (containsUserCall ctx)
  | _ => false

/-- Generate exception-check assertions for an expression, extracting it into a
    temporary variable when the expression contains a user-defined procedure
    call.  Returns `(preamble, exprRef)` where `preamble` is the list of
    statements to emit before the use site and `exprRef` is the expression to
    use in place of the original (either the original or a variable reference).
    See issue #1000. -/
def getExceptionCheckPreamble (ctx : TranslationContext) (e : StmtExprMd) (varName : String)
    : List StmtExprMd × StmtExprMd :=
  -- Expressions embedding statement effects (e.g. module-global havoc) must
  -- be hoisted: duplicating them into the assert would re-run the effect and
  -- put a global write in a restricted position.
  let containsStatementEffect :=
    anyStmtExpr (fun node => match node.val with
      | .Assign _ _ => true
      | _ => false) e
  if (getMaybeExceptionExprs ctx e).isEmpty then
    ([], e)
  else if containsUserCall ctx e || containsStatementEffect then
    let varDecl := mkVarDeclInit varName AnyTy e
    let varRef := mkStmtExprMd (StmtExpr.Var (.Local varName))
    ([varDecl, mkExceptionCheckAssert varRef "Check exception"], varRef)
  else
    (getExceptionAssertions ctx e, e)

def withExceptionChecks (ctx : TranslationContext)
    (result : TranslationContext × List StmtExprMd)
    : TranslationContext × List StmtExprMd :=
  let (newctx, stmts) := result
  -- Generate exception checks for the last assignment's RHS.
  -- Find the last Assign in the list (there may be trailing type assertions).
  let lastAssignIdx := stmts.reverse.findIdx? fun s =>
    match s.val with
    | .Assign [target] _ =>
      match target.val with
      | .Local n => !n.text.startsWith ("$static." ++ moduleGlobalBoundPrefix)
      | _ => true
    | .Assign _ _ => true
    | _ => false
  let rhs_exprs := match lastAssignIdx with
    | some revIdx =>
      let idx := stmts.length - 1 - revIdx
      match stmts[idx]!.val with | .Assign _ value => [value] | _ => []
    | none => []
  let exceptionCheck := rhs_exprs.flatMap $ getExceptionAssertions ctx
  if exceptionCheck.isEmpty then
    (newctx, stmts)
  else
    match lastAssignIdx with
    | some revIdx =>
      let idx := stmts.length - 1 - revIdx
      let before := stmts.take idx
      let rest := stmts.drop idx
      (newctx, before ++ exceptionCheck ++ rest)
    | none => (newctx, exceptionCheck ++ stmts)

/-- Whether the statements can transfer control out of an enclosing `try`
    statement: a `return` anywhere, or a `break`/`continue` that is not
    enclosed in a loop nested inside these statements. Nested function and
    class definitions are opaque scopes whose control flow cannot escape. -/
private partial def containsTryEscape (stmts : List (stmt SourceRange)) : Bool :=
  let rec go (inLoop : Bool) (s : stmt SourceRange) : Bool :=
    match s with
    | .Return _ _ => true
    | .Break _ | .Continue _ => !inLoop
    | .If _ _ thenb elseb =>
      thenb.val.toList.any (go inLoop) || elseb.val.toList.any (go inLoop)
    | .While _ _ wbody orelse =>
      wbody.val.toList.any (go true) || orelse.val.toList.any (go inLoop)
    | .For _ _ _ fbody orelse _
    | .AsyncFor _ _ _ fbody orelse _ =>
      fbody.val.toList.any (go true) || orelse.val.toList.any (go inLoop)
    | .With _ _ wbody _
    | .AsyncWith _ _ wbody _ => wbody.val.toList.any (go inLoop)
    | .Try _ tbody handlers orelse finalbody
    | .TryStar _ tbody handlers orelse finalbody =>
      tbody.val.toList.any (go inLoop) ||
        (handlers.val.toList.any fun h => match h with
          | .ExceptHandler _ _ _ hbody => hbody.val.toList.any (go inLoop)) ||
        orelse.val.toList.any (go inLoop) || finalbody.val.toList.any (go inLoop)
    | .Match _ _ cases =>
      cases.val.toList.any fun c => match c with
        | .mk_match_case _ _ _ cbody => cbody.val.toList.any (go inLoop)
    | _ => false
  stmts.any (go false)

mutual

partial def translateStmt (ctx : TranslationContext) (s : stmt SourceRange)
    : Except TranslationError (TranslationContext × List StmtExprMd) := do
  let md := sourceRangeToSource ctx.filePath s.toAst.ann
  match s with
  -- Assignment: x = expr or self.field = expr
  | .Assign _ targets value _ => do
    if targets.val.size == 1 then
      let (ctx, stmts, _) ← translateAssign ctx targets.val[0]! none value md
      return withExceptionChecks ctx (ctx, stmts)
    -- Multiple targets: evaluate RHS once into a temporary, then assign temp to each target
    let sr := value.ann
    let freshVar := s!"multi_assign_{sr.start.byteIdx}"
    let tmpStore := expr.Name sr ⟨sr, freshVar⟩ (expr_context.Store sr)
    let tmpLoad := expr.Name sr ⟨sr, freshVar⟩ (expr_context.Load sr)
    let (tmpCtx, tmpStmts, _) ← translateAssign ctx tmpStore none value md
    let mut curCtx := tmpCtx
    let mut stmts : List StmtExprMd := tmpStmts
    for h : i in [:targets.val.size] do
      let (newCtx, newStmts, _) ← translateAssign curCtx targets.val[i] none tmpLoad md
      curCtx := newCtx
      stmts := stmts ++ newStmts
    return withExceptionChecks curCtx (curCtx, stmts)


  -- Annotated assignment: x: int = expr or x: ClassName = ClassName(args) or self.field: int = expr
  | .AnnAssign _ target annotation value _ => do
    if containsDefinitionTimeEffect annotation then
      throw (.unsupportedConstruct
        "effectful annotation expressions are not supported"
        (toString (repr annotation)))
    match value.val with
    | some value =>
      let (ctx, stmts, typeAssertSafe) ← translateAssign ctx target annotation value md
      -- Emit type assertion for concrete type annotations (int, str, bool, float).
      -- This catches bugs like `x: int = None` where None is not a valid int.
      -- Only safe when translateAssign signals that the target variable holds
      -- the assigned value (simple assignment path).
      let typeAssert := match target with
        | .Name _ n _ =>
          if !typeAssertSafe then []
          else if s.toAst.ann == default then [] -- compiler-generated statement, no source location
          else
          let annStr := pyExprToString annotation
          match typeTester? annStr with
          | some testerName =>
            let varExpr := mkStmtExprMd (StmtExpr.Var (.Local n.val))
            let cond := mkStmtExprMd (StmtExpr.Call none testerName [varExpr] [])
            [mkStmtExprMdWithLoc (StmtExpr.Assert cond none true) md]
          | none => []
        | _ => []
      return withExceptionChecks ctx (ctx, stmts ++ typeAssert)
    | none =>
      -- Declaration without initializer (not allowed in pure context, but OK in procedures)
      let varType := pyExprToString annotation
      let varName := pyExprToString target
      if varName ∈ ctx.variableTypes.unzip.1 then
          return (ctx, [])
      let newctx := {ctx with variableTypes:=(varName, varType)::ctx.variableTypes}
      let varType ← translateType ctx varType
      let declStmt := mkVarDeclInit varName varType AnyNone
      return (newctx, [declStmt])

  -- If statement
  | .If _ test body orelse => do
    let condExpr ← translateExpr ctx test
    let (bodyCtx, bodyStmts) ← translateStmtList ctx body.val.toList
    let bodyBlock := mkStmtExprMd (StmtExpr.Block bodyStmts none [] none)
    -- Translate else branch if present
    let elseBlock ← if orelse.val.isEmpty then
      .ok none
    else do
      let (_, elseStmts) ← translateStmtList bodyCtx orelse.val.toList
      .ok (some (mkStmtExprMd (StmtExpr.Block elseStmts none [] none)))
    let (preamble, condRef) := getExceptionCheckPreamble ctx condExpr s!"{pythonGeneratedPrefix}if_cond_{test.toAst.ann.start.byteIdx}"
    let ifStmt := mkStmtExprMdWithLoc (StmtExpr.IfThenElse (Any_to_bool condRef) bodyBlock elseBlock) md

    return (bodyCtx, preamble ++ [ifStmt])

  -- While loop
  | .While _ test body orelse => do
    if !orelse.val.isEmpty then
      throw (.unsupportedConstruct "while-else is not supported"
        (toString (repr s)))
    let condExpr ← translateExpr ctx test
    let breakLabel := s!"loop_break_{test.toAst.ann.start.byteIdx}"
    let continueLabel := s!"loop_continue_{test.toAst.ann.start.byteIdx}"
    let loopCtx := { ctx with loopBreakLabel := some breakLabel, loopContinueLabel := some continueLabel }
    let (_, bodyStmts) ← translateStmtList loopCtx body.val.toList
    -- A guard whose unmodeled calls havoc module globals may not appear in
    -- loop-condition position (restricted); evaluate it in statement position
    -- before the loop and at the end of every iteration.
    let writesScopedGlobal (e : StmtExprMd) : Bool :=
      anyStmtExpr (fun node =>
        match node.val with
        | .Assign targets _ => targets.any fun target =>
            match target.val with
            | .Local n => isScopedModuleGlobal ctx n.text
            | _ => false
        | _ => false) e
    if writesScopedGlobal condExpr then
      let condVar := s!"{pythonGeneratedPrefix}while_cond_{test.toAst.ann.start.byteIdx}"
      let condDecl := mkVarDeclInit condVar AnyTy condExpr
      let condRef := mkStmtExprMd (StmtExpr.Var (.Local condVar))
      let exceptionChecks :=
        if (getMaybeExceptionExprs ctx condExpr).isEmpty then []
        else [mkExceptionCheckAssert condRef "Check exception"]
      let reEval := mkStmtExprMdWithLoc
        (StmtExpr.Assign [mkVariableMd (.Local condVar)] condExpr) md
      let continueBlock := mkStmtExprMdWithLoc
        (StmtExpr.Block bodyStmts (some continueLabel) [] none) md
      let whileBody := mkStmtExprMd
        (StmtExpr.Block ([continueBlock, reEval] ++ exceptionChecks) none [] none)
      let whileStmt := mkStmtExprMdWithLoc
        (StmtExpr.While (Any_to_bool condRef) [] none whileBody false) md
      let whileWrapped := mkStmtExprMdWithLoc
        (StmtExpr.Block [whileStmt] (some breakLabel) [] none) md
      return (loopCtx, [condDecl] ++ exceptionChecks ++ [whileWrapped])
    let bodyBlock := mkStmtExprMdWithLoc (StmtExpr.Block bodyStmts (some continueLabel) [] none) md
    let (preamble, condRef) := getExceptionCheckPreamble ctx condExpr s!"{pythonGeneratedPrefix}while_cond_{test.toAst.ann.start.byteIdx}"
    let whileStmt := mkStmtExprMdWithLoc (StmtExpr.While (Any_to_bool condRef) [] none bodyBlock false) md
    let whileWrapped := mkStmtExprMdWithLoc (StmtExpr.Block [whileStmt] (some breakLabel) [] none) md
    return (loopCtx, preamble ++ [whileWrapped])

  -- Return statement: assign to the LaurelResult output parameter, then emit a
  -- valueless `Return`. We deliberately do *not* jump to `bodyLabel` directly:
  -- emitting a `.Return` lets `EliminateReturnStatements` redirect it to the
  -- `$return` block it wraps the body in, so that postcondition assertions the
  -- ContractPass appends after the body (e.g. return-type `ensures`) remain
  -- reachable. Jumping straight to `$body` would skip them.
  | .Return _ value => do
    let stmts ← match value.val with
      | some expr => do
        let e ← translateExpr ctx expr
        let (preamble, eRef) := getExceptionCheckPreamble ctx e s!"{pythonGeneratedPrefix}ret_exc_{expr.toAst.ann.start.byteIdx}"
        -- Coerce Composite return values to Any for LaurelResult : Any
        let eRef ← coerceToAny ctx expr eRef
        let assign := mkStmtExprMdWithLoc (StmtExpr.Assign [mkVariableMd (.Local PyLauFuncReturnVar)] eRef) md
        .ok $ preamble ++ [assign, mkStmtExprMdWithLoc (StmtExpr.Return []) md]
      | none => .ok [mkStmtExprMdWithLoc (StmtExpr.Return []) md]
    return (ctx, stmts)

  -- Assert statement
  | .Assert _ test msg => do
    let condExpr ← translateExpr ctx test
    -- Extract assert message as property summary
    let summary := match msg.val with
      | some (.Constant _ (.ConString _ str) _) => some str.val
      | _ => none
    -- Check if condition contains a Hole - if so, hoist to variable
    let (condStmts, finalCondExpr, condCtx) :=
      match condExpr.val with
      | .Hole =>
        let freshVar := s!"assert_cond_{test.toAst.ann.start.byteIdx}"
        let varType := mkHighTypeMd .TBool
        let varDecl := mkVarDeclInit freshVar varType condExpr
        let varRef := mkStmtExprMd (StmtExpr.Var (.Local freshVar))
        ([varDecl], varRef, { ctx with variableTypes := ctx.variableTypes ++ [(freshVar, "bool")] })
      | _ => ([], condExpr, ctx)

    let assertStmt :=
      mkStmtExprMdWithLoc (StmtExpr.Assert (Any_to_bool finalCondExpr) summary true) md

    -- Wrap in block if we hoisted condition
    let result := if condStmts.isEmpty then
      assertStmt
    else
      mkStmtExprMdWithLoc (StmtExpr.Block (condStmts ++ [assertStmt]) none [] none) md

    let (preamble, _) := getExceptionCheckPreamble ctx condExpr s!"{pythonGeneratedPrefix}assert_exc_{test.toAst.ann.start.byteIdx}"

    return (condCtx, preamble ++ [result])

  --Ignore comments in source code
  | .Expr _ (.Constant _ (.ConString _ _) _) => return (ctx, [])
  | .Expr _ (.Constant _ (.ConStringCp _ _) _) => return (ctx, [])

  -- Expression statement (e.g., function call)
  | .Expr _ value => do
    let expr ← translateExpr ctx value
    let expr := { expr with source := md }
    let exceptionCheck := getExceptionAssertions ctx expr

    -- When a call has no model (translates to Hole), also havoc maybe_except
    -- since an unmodeled call is a black box that could throw any exception.
    let holeExceptHavoc :=
      if let .Call _ _ _ _ := value then
        [mkStmtExprMdWithLoc (StmtExpr.Assign [maybeExceptVar] (mkStmtExprMd (.Hole false none))) md]
      else []
    match expr.val with
    | .Call none fnname _ _ =>
        match ctx.functionSignatures.find? (λ funsig => funsig.name == fnname.text) with
        | some funsig =>
            let targets := if funsig.ret.isNone then [] else [nullcall_var]
            let targets := if withException ctx fnname.text then targets++[maybeExceptVar] else targets
            if targets.length > 0 then
              return (ctx, exceptionCheck ++ [mkStmtExprMdWithLoc (StmtExpr.Assign targets expr) md])
            else
              return (ctx, exceptionCheck ++ [expr])
        | _ => return (ctx, exceptionCheck ++ [expr])
    -- Unmodeled call: skip exception checks (no model to check against),
    -- but havoc maybe_except since the call could throw.
    -- Unmodeled call: havoc is now handled in translateCall via Block.
    | .Hole => return (ctx, [expr] ++ holeExceptHavoc)
    | .Block .. => return (ctx, [expr] ++ holeExceptHavoc)
    | _ => return (ctx, exceptionCheck ++ [expr])

  | .Import _ _ | .ImportFrom _ _ _ _ =>
    let stmts := (importBoundNames s).flatMap fun name =>
      if isScopedModuleGlobal ctx name then
        let assign := mkStmtExprMdWithLoc
          (.Assign [mkVariableMd (.Local name)]
            (mkStmtExprMd (.Hole false (some AnyTy)))) md
        markModuleGlobalBound ctx name md [assign]
      else
        []
    return (ctx, stmts)

  | .Pass _ => return (ctx, [])

  -- Try/except - wrap body with exception checks and handlers
  | .Try _ body handlers orelse finalbody => do
    -- An early exit would jump past the finally body, which this lowering
    -- runs on fall-through only.
    if !finalbody.val.isEmpty &&
        (containsTryEscape body.val.toList ||
          handlers.val.toList.any (fun h => match h with
            | .ExceptHandler _ _ _ hbody => containsTryEscape hbody.val.toList) ||
          containsTryEscape orelse.val.toList) then
      throw (.unsupportedConstruct
        "try-finally with return, break, or continue in the try statement is not supported"
        (toString (repr s)))
    let tryLabel := s!"try_end_{s.toAst.ann.start.byteIdx}"
    let catchersLabel := s!"exception_handlers_{s.toAst.ann.start.byteIdx}"
    let (bodyCtx, bodyStmts) ← translateStmtList ctx body.val.toList

    -- Translate exception handlers
    let mut handlerCtx := bodyCtx
    let mut handlerStmts : List StmtExprMd := []
    for handler in handlers.val do
      match handler with
      | .ExceptHandler _ _ _ handlerBody =>
        let (hCtx, hStmts) ← translateStmtList ctx handlerBody.val.toList
        handlerCtx := hCtx
        handlerStmts := handlerStmts ++ hStmts

    -- Insert exception checks only after statements that could modify
    -- maybe_except (procedure calls that may throw). Consecutive checks
    -- without intervening modifications are redundant and create unnecessary
    -- ite branches in the verification conditions.
    let targetIsMaybeExcept (target : AstNode Variable) : Bool :=
      match target.val with | .Local n => n.text == "maybe_except" | _ => false
    let rec modifiesMaybeExceptVal (e : StmtExpr) : Bool :=
      match e with
      | .Assign targets _ => targets.any targetIsMaybeExcept
      | .Block stmts _ _ _ => stmts.any fun s => modifiesMaybeExceptVal s.val
      | .IfThenElse _ t e => modifiesMaybeExceptVal t.val ||
          (e.map (modifiesMaybeExceptVal ·.val)).getD false
      | .While _ _ _ body postTest => modifiesMaybeExceptVal body.val
      | _ => false
    let modifiesMaybeExcept (stmt : StmtExprMd) : Bool :=
      modifiesMaybeExceptVal stmt.val
    let isException := mkStmtExprMd (StmtExpr.Call none "isError"
      [mkStmtExprMd (StmtExpr.Var (.Local "maybe_except"))] [])
    let exitToHandler := mkStmtExprMd (StmtExpr.IfThenElse isException
      (mkStmtExprMd (StmtExpr.Goto catchersLabel .blockEnd)) none)
    let bodyStmtsWithChecks := bodyStmts.flatMap fun stmt =>
      if modifiesMaybeExcept stmt then
        [stmt, exitToHandler]
      else
        [stmt]

    -- Normal completion: exit the try block, skipping handlers
    let exitTry := mkStmtExprMd (StmtExpr.Goto tryLabel .blockEnd)

    -- `else` runs only if the body completed without an exception (tracked by
    -- a flag set as the body's last action). It is emitted after the handlers
    -- so exceptions it raises propagate outward instead of re-entering this try.
    let completedVar := s!"{pythonGeneratedPrefix}try_completed_{s.toAst.ann.start.byteIdx}"
    let markCompleted :=
      if orelse.val.isEmpty then []
      else [mkStmtExprMd (StmtExpr.Assign
        [mkVariableMd (.Local completedVar)]
        (mkStmtExprMd (.LiteralBool true)))]

    -- catchers block: body + completion mark + exit try (normal path)
    let catchersBlock := mkStmtExprMd (StmtExpr.Block
      (bodyStmtsWithChecks ++ markCompleted ++ [exitTry]) (some catchersLabel) [] none)

    -- try block: catchers block + handler code
    let tryBlock := mkStmtExprMdWithLoc (StmtExpr.Block
      ([catchersBlock] ++ handlerStmts) (some tryLabel) [] none) md
    let (completedDecl, elseCtx, elseStmts) ←
      if orelse.val.isEmpty then
        pure ([], bodyCtx, [])
      else do
        let decl := mkVarDeclInit completedVar (mkHighTypeMd .TBool)
          (mkStmtExprMd (.LiteralBool false))
        let (elseCtx, elseBody) ← translateStmtList bodyCtx orelse.val.toList
        let guardedElse := mkStmtExprMdWithLoc (StmtExpr.IfThenElse
          (mkStmtExprMd (StmtExpr.Var (.Local completedVar)))
          (mkStmtExprMd (StmtExpr.Block elseBody none [] none)) none) md
        pure ([decl], elseCtx, [guardedElse])
    -- `finally` runs after the try on every fall-through path: normal
    -- completion, handled exceptions, and re-raised exceptions.
    let (finalCtx, finallyStmts) ← translateStmtList elseCtx finalbody.val.toList
    let mergedVars := finalCtx.variableTypes ++
      (handlerCtx.variableTypes.filter fun (n, _) =>
        !finalCtx.variableTypes.any fun (bn, _) => bn == n)
    let finalCtx := { finalCtx with variableTypes := mergedVars }
    return (finalCtx, completedDecl ++ [tryBlock] ++ elseStmts ++ finallyStmts)

  -- FIXME: Placeholder — `raise` is dropped so the Hole type inferrer doesn't
  -- produce Unknown types. Must be replaced to correctly model exceptions later.
  | .Raise _ _ _ => return (ctx, [])

  -- With statement: with EXPR as VAR: BODY
  -- Desugars to: mgr = EXPR; VAR = mgr.__enter__(); BODY; mgr.__exit__()
  | .With _ items body _ => do
    let mut setupStmts : List StmtExprMd := []
    let mut cleanupStmts : List StmtExprMd := []
    let mut currentCtx := ctx
    for item in items.val do
      match item with
      | .mk_withitem _ ctxExpr optVars =>
        let mgrName := s!"with_mgr_{ctxExpr.toAst.ann.start.byteIdx}"
        let mgrExpr ← translateExpr currentCtx ctxExpr
        let mgrTy ← inferExprType currentCtx ctxExpr
        let mgrLauTy ← translateType currentCtx mgrTy
        let mgrDecl := mkVarDeclInit mgrName mgrLauTy mgrExpr
        let mgrRef := mkStmtExprMd (StmtExpr.Var (.Local mgrName))
        currentCtx := {currentCtx with variableTypes := currentCtx.variableTypes ++ [(mgrName, mgrTy)]}
        let enterCall := mkInstanceMethodCall mgrTy "__enter__" mgrRef [] md
        let exitCall := mkInstanceMethodCall mgrTy "__exit__" mgrRef [] md
        match optVars.val with
        | some (.Name _ varName _) =>
          let varName := varName.val
          if varName ∈ currentCtx.variableTypes.unzip.fst then
            let assignStmt := mkStmtExprMdWithLoc (StmtExpr.Assign
              [mkVariableMd (.Local varName)] enterCall) md
            setupStmts := setupStmts ++
              [mgrDecl] ++ markModuleGlobalBound currentCtx varName md [assignStmt]
          else
            -- New variable — declare outside the block so it's visible after
            let varDecl := mkVarDeclInitWithLoc varName AnyTy enterCall md
            currentCtx := {currentCtx with variableTypes := currentCtx.variableTypes ++ [(varName, PyLauType.Any)]}
            setupStmts := setupStmts ++
              [mgrDecl] ++ markModuleGlobalBound currentCtx varName md [varDecl]
        | some target =>
          throw (.unsupportedConstruct
            "destructured with-as targets are not supported"
            (toString (repr target)))
        | none =>
          setupStmts := setupStmts ++ [mgrDecl, enterCall]
        cleanupStmts := cleanupStmts ++ [exitCall]
    let (bodyCtx, bodyStmts) ← translateStmtList currentCtx body.val.toList
    let block := mkStmtExprMdWithLoc (StmtExpr.Block (setupStmts ++ bodyStmts ++ cleanupStmts) none [] none) md
    return (bodyCtx, [block])

  -- For loop is translated into a while loop:
  -- for x in iter : \n body
  -- is translated into
  -- @for_loop_counter_xxx = 0
  -- while (@for_loop_counter_xxx < Any_len(iter)):
  --  body
  --  @for_loop_counter_xxx += 1
  -- Invariant: for `for x in iter: body`, the emitted while loop visits
  -- each index 0 ≤ i < len(iter) exactly once with x = iter[i], and all
  -- variables modified in body are properly havocked by while semantics.
  -- Incompleteness: The functions Any_len, Any_iter_index are now opaque.
  -- Note that Any_iter_index(iter, index) should not return an exception when 0 <= index < Any_len(iter)
  -- and Any_iter_index is only called inside the loop body where that condition is satisfied,
  -- so it is sound to not put it inside AnyMaybeExceptionList
  | .For _ target iter body orelse _ => do
    if !orelse.val.isEmpty then
      throw (.unsupportedConstruct "for-else is not supported"
        (toString (repr s)))
    -- The iterator expression (we abstract it away).
    -- When the expression contains side-effect statements (e.g. a block with
    -- receiver havoc from an unmodeled method call), bind it to a temporary
    -- variable so the side effects execute once and the clean variable
    -- reference can be used in PIn / Any_len / the while condition.
    -- This mirrors Python semantics where the iterator is evaluated once.
    let iterRaw ← translateExpr ctx iter
    let (iterPreamble, iterExpr) := match iterRaw.val with
      | .Block (_ :: _ :: _) _ _ _ =>
        let varName := s!"{pythonGeneratedPrefix}for_iter_{iter.toAst.ann.start.byteIdx}"
        let varDecl := mkVarDeclInit varName AnyTy iterRaw
        let varRef  := mkStmtExprMd (StmtExpr.Var (.Local varName))
        ([varDecl], varRef)
      | _ => ([], iterRaw)
    if let .Call _ (.Name _ {val:= "range",..} _) _ _  := iter then
      if let .Call none id _ _ := iterExpr.val then
        if id.text == "range" then pure ()
        else throw (.internalError "Translation of Python range function changed")
      else
        throw (.internalError "Translation of Python range function changed")
    -- Create context with target(s) and loop labels
    let breakLabel := s!"for_break_{iter.toAst.ann.start.byteIdx}"
    let continueLabel := s!"for_continue_{iter.toAst.ann.start.byteIdx}"
    -- Havoc the target(s) (Ellipsis always translates to Hole)
    let sr := target.ann
    let counterName := s!"@for_loop_counter_{s.toAst.ann.start.byteIdx}"
    let counterVarMd := freeVarMd counterName
    let counterExpr := freeVarExpr counterName
    let counterDecl := mkVarDeclInit counterName (mkHighTypeMd $ .TInt) (mkStmtExprMd $ .LiteralInt 0)
    let counterIncrease := mkStmtExprMd $ .Assign [counterVarMd] (mkStmtExprMd $ .Call none (mkId Operation.Add.procName) [counterExpr, mkStmtExprMd $ .LiteralInt 1] [])
    let indexRhs := expr.Call sr (.Name sr {val:= "Any_iter_index", ann:= sr} default)
                        {val:= #[iter, .Name sr {val:= counterName, ann:= sr} default], ann:= sr} {val:= #[], ann:= sr}
    -- Any_iter_index is defined in PythonRuntimeLaurelPart, so indexRhs would be translated into .Call none "Any_iter_index" ..., hot .Hole
    let (bodyCtxNoLabels, targetDecls, _) ← translateAssign ctx target none indexRhs md
    let bodyCtx := { bodyCtxNoLabels with
      loopBreakLabel := some breakLabel
      loopContinueLabel := some continueLabel
      variableTypes := bodyCtxNoLabels.variableTypes ++ [(counterName, "int")]}
    let (finalCtx, bodyStmts) ← translateStmtList bodyCtx body.val.toList
    let assumeStmts : List StmtExprMd ← do match target with
      | .Name _ n _ =>
        let targetVar := mkStmtExprMd (StmtExpr.Var (.Local n.val))
        let isAnyNone (s: StmtExprMd) := match s.val with
          | .Call none constructor _ _ => constructor.text == AnyConstructor.None | _ => false
        match iterExpr.val with
          | .Call none id (startExpr::stopExpr::stepExpr::_) _ =>
            if id.text != "range" then
              let targetInIter := mkStmtExprMdWithLoc (.Call none "PIn" [targetVar, iterExpr] []) md
              let assumeInStmt := mkStmtExprMdWithLoc (.Assume (Any_to_bool targetInIter)) md
              pure [assumeInStmt]
            else
              if ¬ (isAnyNone stopExpr && isAnyNone stepExpr) then
                throw (.unsupportedConstruct "Unsupport range function with more than 1 input" (toString (repr iter)))
              let asIntStart := mkStmtExprMd $ .Call none "Any..as_int!" [startExpr] []
              let assumeTypeInt := mkStmtExprMdWithLoc (.Assume $ mkStmtExprMd (.Call none "Any..isfrom_int" [targetVar] [])) md
              let asIntTarget := mkStmtExprMd $ .Call none "Any..as_int!" [targetVar] []
              let inRangeExpr := mkStmtExprMd $ .Call none (mkId Operation.And.procName) [
                    (mkStmtExprMd $ .Call none (mkId Operation.Geq.procName) [asIntTarget, mkStmtExprMd $ .LiteralInt 0] []),
                    (mkStmtExprMd $ .Call none (mkId Operation.Lt.procName) [asIntTarget, asIntStart] []) ] []
              let assumeInRange := mkStmtExprMdWithLoc (.Assume inRangeExpr) md
              pure [assumeTypeInt, assumeInRange]
          | _ =>
            let targetInIter := mkStmtExprMdWithLoc (.Call none "PIn" [targetVar, iterExpr] []) md
            let assumeInStmt := mkStmtExprMdWithLoc (.Assume (Any_to_bool targetInIter)) md
            pure [assumeInStmt]
      | _ => pure []
    let counterLtLen := match iterExpr.val with
      | .Call none id (boundExpr::_) _ =>
        if id.text == "range" then
          mkStmtExprMd $ .Call none (mkId Operation.Lt.procName) [counterExpr,
                          mkStmtExprMd $ .Call none "Any..as_int!" [boundExpr] []] []
        else
          mkStmtExprMd $ .Call none (mkId Operation.Lt.procName) [counterExpr,
                          mkStmtExprMd $ .Call none "Any_len" [iterExpr] []] []
      | _ =>
          mkStmtExprMd $ .Call none (mkId Operation.Lt.procName) [counterExpr,
                          mkStmtExprMd $ .Call none "Any_len" [iterExpr] []] []
    -- The continue-labeled block contains the body but *not* the counter
    -- increment: `continue` (translated to `exit continueLabel`) must skip
    -- the rest of the body and fall through to the increment, otherwise the
    -- loop counter never advances and the loop is non-terminating. Putting
    -- the increment outside the labeled block also avoids spurious
    -- "dead code after 'exit'" diagnostics from `break`/`continue` followed
    -- by `counterIncrease` in the same block.
    let bodyInner := targetDecls ++ assumeStmts ++ bodyStmts
    let continueBlock := mkStmtExprMd (StmtExpr.Block bodyInner (some continueLabel) [] none)
    let bodyStmts := [continueBlock, counterIncrease]
    let whileBody := mkStmtExprMd (StmtExpr.Block bodyStmts none [] none)
    let loopStmt := mkStmtExprMdWithLoc (StmtExpr.While counterLtLen [] none whileBody false) md
    let loopBlock := mkStmtExprMdWithLoc (StmtExpr.Block [loopStmt] (some breakLabel) [] none) md
    let (preamble, _) := getExceptionCheckPreamble ctx iterExpr s!"{pythonGeneratedPrefix}for_iter_{iter.toAst.ann.start.byteIdx}"
    return (finalCtx, iterPreamble ++ preamble ++ [counterDecl] ++ [loopBlock])

  | .Break _ =>
    match ctx.loopBreakLabel with
    | some lbl => return (ctx, [mkStmtExprMdWithLoc (StmtExpr.Goto lbl .blockEnd) md])
    | none =>
      return (ctx, [mkStmtExprMdWithLoc (StmtExpr.Assert (mkStmtExprMd .Hole) none true) md])
  | .Continue _ =>
    match ctx.loopContinueLabel with
    | some lbl => return (ctx, [mkStmtExprMdWithLoc (StmtExpr.Goto lbl .blockEnd) md])
    | none =>
      return (ctx, [mkStmtExprMdWithLoc (StmtExpr.Assert (mkStmtExprMd .Hole) none true) md])

  -- Register globals as scope variables so assignments resolve to static fields.
  | .Global _ names =>
    match names.val.find? fun n =>
        !ctx.moduleGlobals.contains n.val && !moduleSymbolExists ctx n.val with
    | some unsupported =>
      throw (.unsupportedConstruct
        s!"global variable '{unsupported.val}' cannot be lowered to a Laurel static field because its name collides with a top-level definition or it is assigned a composite value"
        (toString (repr s)))
    | none =>
      let newCtx := names.val.foldl (init := ctx) fun c n =>
        if n.val ∈ c.variableTypes.unzip.fst then c
        else { c with variableTypes := (n.val, PyLauType.Any) :: c.variableTypes }
      return (newCtx, [])

  -- Augmented assignment: x += expr  →  x = x op expr
  | .AugAssign sr target op value => do
    -- For subscript targets like l[i][j], we extract the index expressions,
    -- bind them to temp variables (to avoid double-evaluation), and
    -- reconstruct the target using the temp var names.
    let (target, tempVars, slices) := match target with
      | .Subscript _ _ _ _ =>
        match getSubscriptList target with
        | base :: slices =>
            let tempVars := (List.range slices.length).map λ n => s!"{pythonGeneratedPrefix}augAssignTempVar_{sr.start}_{n}"
            let tempVarExprs: List (expr SourceRange) := tempVars.map
                (fun var => .Name sr {val:= var, ann:= sr} (.Load sr))
            let target: expr SourceRange := tempVarExprs.foldl (λ s t =>
              .Subscript sr s t (.Load sr)) base
            (target, tempVars, slices)
        | _ =>  (target, [], [])
      | _ => (target, [], [])
    let slices ← slices.mapM (translateExpr ctx)
    let tempVarDecls := (tempVars.zip slices).map λ (var, slice) =>
              mkVarDeclInit { text := var } AnyTy slice
    let rhs : expr SourceRange := .BinOp sr target op value
    let pyNormalAssign : stmt SourceRange :=
          .Assign sr {val:= #[target], ann:= target.ann} rhs {val:= none, ann:= sr}
    let (ctx, assignStmt) ← translateStmt ctx pyNormalAssign
    return (ctx, tempVarDecls ++ assignStmt)

  | _ => throw (.unsupportedConstruct "Statement type not yet supported" (toString (repr s)))

partial def translateStmtList (ctx : TranslationContext) (stmts : List (stmt SourceRange))
    : Except TranslationError (TranslationContext × List StmtExprMd) := do
  let mut currentCtx := ctx
  let mut result : List StmtExprMd := []
  for stmt in stmts do
    let (newCtx, laurelStmt) ← translateStmt currentCtx stmt
    currentCtx := newCtx
    result := result ++ laurelStmt
  return (currentCtx, result)

end

def prependExceptHandlingHelper (l: List StmtExprMd) : List StmtExprMd :=
  mkVarDeclInit "maybe_except" (mkCoreType "Error") NoError :: l

partial def getNestedSubscripts (e :  expr SourceRange) : List (expr SourceRange) :=
  match e with
  | .Subscript _ val slice _ => [val] ++ (getNestedSubscripts slice)
  | _ => [e]

def getUnionTypes (arg: expr SourceRange) : List (expr SourceRange) :=
  match arg with
  | .BinOp _ left _ right => getUnionTypes left ++ getUnionTypes right
  | _ => [arg]

-- Could
def checkValidInputTypeList (ctx : TranslationContext) (tys: List String) : Except TranslationError (List String) := do
  for ty in tys do
    let _ ← translateType ctx ty
  if tys.length > 1 && tys.any (λ ty => ¬ isOfAnyType ty) then
    throw (.unsupportedConstruct "Argument of union of class types is not supported" (toString tys))
  return tys

private def normalizeTypingName (e : expr SourceRange) : String :=
  match e with
  | .Attribute _ _ {val := s, ..} _ =>
    if s ∈ ["Dict", "List", "Callable", "Optional", "Union"] then s
    else pyExprToString e
  | _ => pyExprToString e

partial def getArgumentTypes (arg: expr SourceRange) : Except TranslationError (List String) :=
  match arg with
  | .Name _ n _ => return [n.val]
  | .Subscript _ _ slice _ =>
    let subscriptList:= getNestedSubscripts arg
    let subscriptRoot := normalizeTypingName subscriptList[0]!
    let sliceHead := subscriptList[1]!
    match subscriptRoot with
    | "Optional" => return (← getArgumentTypes slice) ++ ["None"]
    | "Union" =>  match sliceHead with
        | .Tuple _ tys _ => return (← tys.val.toList.mapM getArgumentTypes).flatten
        | _ => throw (.internalError s!"Unhandled Expr: {repr arg}")
    | "List" | "list" => return ["ListAny"]
    | "Dict" | "dict" => return ["DictStrAny"]
    | "Callable" => return ["Any"]
    | _ =>  throw (.internalError s!"Unhandled Expr: {repr arg}")
  | .Constant _ _ _ => return ["None"]
  | .Attribute _ _ _ _ => return [pyExprToString arg]
  | .BinOp _ _ _ _ => return (← (getUnionTypes arg).mapM getArgumentTypes).flatten
  --Temporary: just to handle "typing:some_type ... "
  | .Slice _ lower upper _ => match lower.val, upper.val with
      | some (.Name  _ _ _ ), some upper => getArgumentTypes upper
      | _, _ => throw (.internalError s!"Unhandled Expr: {repr arg}")
  | _ => throw (.internalError s!"Unhandled Expr: {repr arg}")

--The return is a List (inputname, type, default value) and a bool indicating if the function has Kwargs input
def unpackPyArguments (ctx : TranslationContext) (args: arguments SourceRange)
    : Except TranslationError ((List PyArgInfo) × (Option String)):= do
  match args with
    | .mk_arguments _ _ args _ _ _ kwargs defaults =>
      let argscount := args.val.size
      let defaultscount := defaults.val.size;
      let listdefaults := (List.range (argscount - defaultscount)).map (λ _ => none)
                        ++ defaults.val.toList.map (λ x => some x)
      let argsinfo := args.val.toList.zip listdefaults
      let mut argtypes : Array PyArgInfo := #[]
      for (arg, default) in argsinfo do
        match arg with
          | .mk_arg sr name oty _ =>
            let md := sourceRangeToSource ctx.filePath sr
            let defaultType := match default.mapM (inferExprType ctx) with
                  | .ok (some ty) => some ty
                  | _ => none
            let mut tys : List String := []
            tys ← match oty.val with
              | .some ty => getArgumentTypes ty
              | _ => pure [PyLauType.Any]
            match defaultType with
            | .some "None" => --Only None is allowed to add to type list
              if tys != [PyLauType.Any] then
                tys:= (PyLauType.None::tys).uniq
            | .some defaultType =>
              if isOfAnyType defaultType && tys != [PyLauType.Any] && defaultType ∉ tys then
                throw (.unsupportedConstruct "Default value type is invalid" (toString (repr arg)))
            | _ =>
              pure ()
            tys ← checkValidInputTypeList ctx tys
            argtypes := argtypes.push {
              name:= name.val,
              source := md,
              laurelType := pyArgLaurelType ctx tys,
              typeTesters := pyLauTypeTesters tys,
              default:= default
            }
      let kwargsName := kwargs.val.map (λ kwarg => match kwarg with | .mk_arg _ name _ _ => name.val)
      return (argtypes.toList, kwargsName)

def pyFuncDefToPythonFunctionDecl (ctx : TranslationContext) (f : stmt SourceRange) : Except TranslationError PythonFunctionDecl := do
  match f with
  | .FunctionDef _ name args _body decoratorList returns _type_comment _ =>
    -- Common method decorators are handled by name resolution and the spec
    -- pipeline, so only unknown decorators are a translation limitation here.
    let supportedDecorator (d : expr SourceRange) : Bool :=
      match d with
      | .Name _ dName _ =>
        dName.val ∈ ["staticmethod", "classmethod", "property",
                     "overload", "abstractmethod"]
      | _ => false
    if decoratorList.val.toList.any (!supportedDecorator ·) then
      throw (.unsupportedConstruct
        "function decorators are not supported"
        (toString (repr decoratorList)))
    let defaults : List (expr SourceRange) := match args with
      | .mk_arguments _ _ _ _ _ kwDefaults _ defaults =>
        defaults.val.toList ++ kwDefaults.val.toList.filterMap fun value =>
          match value with
          | opt_expr.some_expr _ value => some value
          | opt_expr.missing_expr _ => none
    if let some effectful := defaults.find? containsDefinitionTimeEffect then
      throw (TranslationError.unsupportedConstruct
        "effectful default argument expressions are not supported"
        (toString (repr effectful)))
    if let some unstable := defaults.find? fun default =>
        !isCallTimeStableDefault default then
      throw (TranslationError.unsupportedConstruct
        "non-constant default argument expressions are not supported because defaults are evaluated at function definition time"
        (toString (repr unstable)))
    if let some returnType := returns.val then
      if containsDefinitionTimeEffect returnType then
        throw (.unsupportedConstruct
          "effectful return annotations are not supported"
          (toString (repr returnType)))
    let name := match ctx.currentClassName with | none => name.val | some classname => manglePythonMethod classname name.val
    let args_trans ← unpackPyArguments ctx args
    let args := if ctx.currentClassName.isSome then args_trans.fst.tail else args_trans.fst
    let ret ←  if name.endsWith "@__init__" then
          let retSource := sourceRangeToSource ctx.filePath f.ann
          let className := (name.dropEnd "@__init__".length).toString
          pure $ some {
            source := retSource,
            laurelType := mkHighTypeMd (.UserDefined { text := className }),
            typeTesters := #[]
          }
        else
        match returns.val with
          | some retTy =>
              let retSource := sourceRangeToSource ctx.filePath retTy.ann
              match checkValidInputTypeList ctx (← getArgumentTypes retTy) with
              | .ok tys =>
                pure $ some {
                  source := retSource,
                  laurelType := pyArgLaurelType ctx tys,
                  typeTesters := pyLauTypeTesters tys
                }
              | _ => pure none
          | none => pure none
    let kwargsName := args_trans.snd
    return {
      name
      args
      kwargsName
      ret
    }
  | _ => throw (.internalError "Expected FunctionDef")

/-- Prefix applied to Core input parameters so the original name can be used
    for a mutable local copy inside the procedure body. -/
def paramInputPrefix : String := pythonGeneratedPrefix ++ "in_"

def getTypeConstraint (var : String) (source : FileRange) (testers : Array String)
    (funcname : String) (displayName : String := var) : Option Condition :=
  let constraints := testers.toList.map fun callee =>
    mkStmtExprMd (.Call none (mkId callee) [freeVarExpr var] [])
  if constraints.isEmpty then none else
    some { condition := { createBoolOrExpr constraints with source := source },
           summary := some $ "(" ++ funcname ++ " requires) Type constraint of " ++ displayName }

def getReturnTypeEnsure (source : FileRange) (testers : Array String) (funcname : String) : Option Condition :=
  getTypeConstraint PyLauFuncReturnVar source testers funcname
  |>.map fun c => { c with summary := some $ "(" ++ funcname ++ " ensures) Return type constraint" }


/-- Rename input parameters with `paramInputPrefix` and produce local-copy
    statements so the function body can freely modify the original names.
    Parameters for which `exclude` returns true are left unchanged (e.g. `self`). -/
def renameInputParams (inputs : List Parameter) (exclude : String → Bool := fun _ => false)
    : List Parameter × List StmtExprMd :=
  let renamed := inputs.map fun p =>
    if exclude p.name.text then p
    else { p with name := mkId (paramInputPrefix ++ p.name.text) }
  let copies := inputs.filter (fun p => !exclude p.name.text) |>.map fun p =>
    let orig : String := p.name.text
    let prefixed : String := paramInputPrefix ++ orig
    mkVarDeclInit (mkId orig) p.type
      (mkStmtExprMd (StmtExpr.Var (.Local prefixed)))
  (renamed, copies)

/-- Collect declarations before translation because Python applies `global` to
    the entire function, excluding nested function and class scopes. -/
private partial def collectGlobalDeclNames (stmts : List (stmt SourceRange)) : List String :=
  let rec go (s : stmt SourceRange) : List String :=
    match s with
    | .Global _ names => names.val.toList.map (·.val)
    | .If _ _ thenb elseb => thenb.val.toList.flatMap go ++ elseb.val.toList.flatMap go
    | .While _ _ body orelse => body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ => body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .With _ _ body _
    | .AsyncWith _ _ body _ => body.val.toList.flatMap go
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      body.val.toList.flatMap go
        ++ (handlers.val.toList.flatMap fun h => match h with
            | .ExceptHandler _ _ _ hbody => hbody.val.toList.flatMap go)
        ++ orelse.val.toList.flatMap go ++ finalbody.val.toList.flatMap go
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c => match c with
        | .mk_match_case _ _ _ cbody => cbody.val.toList.flatMap go
    | _ => []
  stmts.flatMap go

/-- Translate a Python function body: collect all variable declarations, hoist them
    to the top, and translate the remaining statements. --/
def translateFunctionBody (ctx : TranslationContext)
    (inputs : List Parameter) (body : List (stmt SourceRange))
    (isModuleScope : Bool := false)
  : Except TranslationError (StmtExprMd × TranslationContext) := do
    let globalNames := collectGlobalDeclNames body
    let localNames := if isModuleScope then [] else
      (StrataPython.Resolution.computeLocals body.toArray []).map fun (name, _) =>
        name.toLaurel.text
    let scopeGlobals := globalNames.foldl (init := ctx.scopeGlobals) fun names n =>
      if ctx.moduleGlobals.contains n then names.insert n else names
    let scopeLocals := (inputs.map (·.name.text) ++ localNames).foldl
      (init := ({} : Std.HashSet String)) fun names n =>
        if n ∈ globalNames then names else names.insert n
    let scopeLocals :=
      if isModuleScope then scopeLocals.union ctx.unsupportedModuleGlobals
      else scopeLocals
    let ctx := { ctx with
      scopeGlobals := scopeGlobals
      scopeLocals := scopeLocals }
    let ctx := globalNames.foldl (init := ctx) fun c n =>
      if !c.moduleGlobals.contains n || n ∈ c.variableTypes.unzip.fst then c
      else { c with variableTypes := (n, PyLauType.Any) :: c.variableTypes }
    -- Lexical ownership in real functions comes from Resolution.computeLocals.
    -- The synthetic module wrapper uses dynamic declaration behavior because
    -- module bindings do not follow the function-local rule.
    let inferredDecls := collectDeclaredNamesAndTypes ctx body
    let newDecls := if isModuleScope then inferredDecls else
      localNames.map fun name =>
        match inferredDecls.find? (fun (candidate, _) => candidate == name) with
        | some (_, ty) => (name, ty)
        | none => (name, PyLauType.Any)
    let (varDecls, ctx) ←  createVarDeclStmtsAndCtx ctx newDecls
    let (newctx, bodyStmts) ← translateStmtList ctx body
    let bodyStmts := prependExceptHandlingHelper (varDecls ++ bodyStmts)
    let nonSelfParams := inputs.filter (fun p => p.name.text != "self")
    let (_, paramCopies) := renameInputParams nonSelfParams
    let noneReturn := mkStmtExprMd (.Assign [mkVariableMd (.Local PyLauFuncReturnVar)] AnyNone)
    let bodyStmts := noneReturn::paramCopies ++ bodyStmts
    let bodyStmts := (mkStmtExprMd (.Assign [mkVariableMd $ .Declare ⟨ "nullcall_ret", AnyTy⟩] AnyNone)) :: bodyStmts
    return (mkStmtExprMd (StmtExpr.Block bodyStmts none [] none), newctx)

/-- Translate Python function to Laurel Procedure -/
def translateFunction (ctx : TranslationContext) (sourceRange: SourceRange) (funcDecl : PythonFunctionDecl)
    (body: Option (List (stmt SourceRange)))
    : Except TranslationError (Laurel.Procedure × TranslationContext) := do

    -- Translate parameters
    let mut inputs : List Parameter := []

    inputs := funcDecl.args.map fun arg =>
      { name := arg.name, type := arg.laurelType }

    inputs := match ctx.currentClassName with
    | some className =>
      -- First parameter is self (typed as Composite to match call-site convention)
      let selfParam : Parameter := {
        name := "self"
        type := mkHighTypeMd (.UserDefined (mkId className))
      }
      [selfParam] ++ inputs
    | _ => inputs

    match funcDecl.kwargsName with
    | some kwargs => inputs:= inputs ++ [{ name := kwargs, type := mkCoreType PyLauType.DictStrAny}]
    | _ => pure ()

    let typeConstraintPreconditions := funcDecl.args.filterMap
      (fun arg => getTypeConstraint (paramInputPrefix ++ arg.name) arg.source arg.typeTesters funcDecl.name arg.name)
    let typeConstraintPostcondition :=
      if funcDecl.name.endsWith "@__init__" then [] else
      match funcDecl.ret with
        | some retInfo =>
          match getReturnTypeEnsure retInfo.source retInfo.typeTesters funcDecl.name with
          | some constraint => [constraint]
          | none => []
        | _ => []

    -- Translate return type
    -- All methods return Any (void methods return Any via from_None)
    let outputs : List Parameter := [{ name := PyLauFuncReturnVar, type := AnyTy }]

    -- Translate function body
    let inputTypes := funcDecl.args.map fun arg =>
      (arg.name, highTypeToPyLauType arg.laurelType.val)
    let inputTypes := match funcDecl.kwargsName with
      | some kwargs => (kwargs, PyLauType.DictStrAny) :: inputTypes
      | none => inputTypes
    let ctx := {ctx with
      variableTypes:= ("nullcall_ret", PyLauType.Any)::inputTypes
      scopeGlobals := {}
      scopeLocals := {}}
    let ctx := match ctx.currentClassName with
      | some cn => {ctx with variableTypes := ("self", cn) :: ctx.variableTypes}
      | none => ctx
    let (bodyTrans, newCtx) ← match body with
    | some body =>
        let (bodyBlock, newCtx) ← translateFunctionBody ctx inputs body
        pure $ (Body.Opaque typeConstraintPostcondition bodyBlock wildcardModifies, newCtx)
    | _ =>  pure $ (Body.Opaque [] none ModifiesGroup.nothingChanges, ctx)

    let renamedInputs := inputs.map fun p =>
      if p.name.text == "self" then p
      else { p with name := mkId (paramInputPrefix ++ p.name.text) }

    -- Create procedure
    let proc : Procedure := {
      name := { text := funcDecl.name, source := sourceRangeToSource ctx.filePath sourceRange }
      inputs := renamedInputs
      outputs := outputs
      preconditions := typeConstraintPreconditions
      decreases := none
      body := bodyTrans
    }
    return (proc, {newCtx with variableTypes := []})

/-- Extract type name from LMonoTy -/
def getTypeName (ty : Lambda.LMonoTy) : String :=
  match ty with
  | .tcons name _ => name
  | .ftvar name => name
  | .bitvec n => s!"bv{n}"

/-- Extract type names from a Core program -/
def extractPreludeTypes (prelude : Core.Program) : List String :=
  prelude.decls.flatMap fun decl =>
    match decl with
    | .type (.con tc) _ => [tc.name]
    | .type (.syn ts) _ => [ts.name]
    | .type (.data dts) _ => dts.map (·.name)
    | _ => []

/-- Extract procedure signatures from a Core program -/
def extractPreludeProcedures (prelude : Core.Program) : List (String × CoreProcedureSignature) :=
  prelude.decls.filterMap fun decl =>
    match Core.Program.Procedure.find? prelude decl.name with
    | some proc =>
      let inputs := proc.header.inputs.values.map getTypeName
      let outputs := proc.header.outputs.values.map getTypeName
      some (proc.header.name.name, { inputs := inputs, outputs := outputs })
    | none => none

def preludeSignatureToPythonFunctionDecl (prelude : Core.Program) : List PythonFunctionDecl :=
  prelude.decls.filterMap fun decl =>
    match Core.Program.Procedure.find? prelude decl.name with
    | some proc =>
      let noneexpr : expr SourceRange := .Constant default (.ConNone default) default
      let retParam := proc.header.outputs.head?
      let ret := retParam.map fun (_, tp) =>
        let tys := [getTypeName tp]
        { source := unknownSource,
          laurelType := mkHighTypeMd (.UserDefined (mkId (getTypeName tp))),
          typeTesters := pyLauTypeTesters tys : PyRetInfo }
      some {
        name:= proc.header.name.name
        args:=  proc.header.inputs |>.map λ(nm,tp) =>
        {
          name:= nm.name,
          source := unknownSource,
          laurelType := AnyTy,
          typeTesters := pyLauTypeTesters [getTypeName tp],
          default:= noneexpr
        }
        kwargsName := none
        ret
      }
    | none => none
/-- Extract field declarations from class body (annotated assignments at class level) -/
def extractClassFields (ctx : TranslationContext) (classBody : Array (stmt SourceRange))
    : Except TranslationError (List Field) := do
  let mut fields : List Field := []

  for stmt in classBody do
    match stmt with
    | .AnnAssign _ target annotation _ _ =>
      -- Class-level annotated assignment: x: int
      let fieldName ← match target with
        | .Name _ name _ => .ok name.val
        | _ => continue  -- Skip non-simple targets, consistent with extractFieldsFromInit

      let fieldType ← translateFieldType ctx (pyExprToString annotation)

      fields := fields ++ [{
        name := fieldName
        type := fieldType
        isMutable := true  -- Python fields are mutable by default
      }]
    | _ => pure ()  -- Ignore non-field statements

  return fields

/-- Extract fields from __init__ method body by scanning for self.field : type = expr patterns -/
def extractFieldsFromInit (ctx : TranslationContext) (initBody : Array (stmt SourceRange))
    : Except TranslationError (List Field) := do
  let mut fields : List Field := []
  for stmt in initBody do
    match stmt with
    | .AnnAssign _ (.Attribute _ (.Name _ selfName _) attr _) annotation _ _ =>
      if selfName.val == "self" then
        let fieldType ← translateFieldType ctx (pyExprToString annotation)
        fields := fields ++ [{
          name := attr.val
          type := fieldType
          isMutable := true
        }]
    | _ => pure ()
  return fields

/-- Match a `self.field = dispatch_call(...)` pattern and return (fieldName, compositeType). -/
private def matchDispatchField (ctx : TranslationContext) (target value : expr SourceRange)
    : Except TranslationError (Option (String × String)) := do
  if let .Attribute _ (.Name _ selfName _) attr _ := target then
    if selfName.val == "self" then
      if let .Call _ f callArgs _ := value then
        if let some cn ← resolveDispatch ctx f callArgs.val then
          return some (attr.val, cn)
  return none

/-- Recursively scan statements for `self.field = dispatch_call(...)` patterns.
    Descends into if/try/for/while/with blocks to find dispatch calls in
    nested control flow (e.g., `try: self.client = boto3.client('s3')`). -/
private partial def scanDispatchFields (ctx : TranslationContext)
    (stmts : List (stmt SourceRange))
    : Except TranslationError (List (String × String)) := do
  let mut result : List (String × String) := []
  for s in stmts do
    let fields ← match s with
      | .Assign _ targets value _ =>
        if let some target := targets.val[0]? then
          (matchDispatchField ctx target value).map (·.toList)
        else pure []
      | .AnnAssign _ target _ value _ =>
        if let some value := value.val then
          (matchDispatchField ctx target value).map (·.toList)
        else pure []
      | .If _ _ body orelse =>
        let a ← scanDispatchFields ctx body.val.toList
        let b ← scanDispatchFields ctx orelse.val.toList
        pure (a ++ b)
      | .Try _ body handlers orelse finalbody =>
        let a ← scanDispatchFields ctx body.val.toList
        let b ← handlers.val.toList.flatMapM fun h =>
          match h with | .ExceptHandler _ _ _ hbody => scanDispatchFields ctx hbody.val.toList
        let c ← scanDispatchFields ctx orelse.val.toList
        let d ← scanDispatchFields ctx finalbody.val.toList
        pure (a ++ b ++ c ++ d)
      | .For _ _ _ body orelse _ =>
        let a ← scanDispatchFields ctx body.val.toList
        let b ← scanDispatchFields ctx orelse.val.toList
        pure (a ++ b)
      | .While _ _ body orelse =>
        let a ← scanDispatchFields ctx body.val.toList
        let b ← scanDispatchFields ctx orelse.val.toList
        pure (a ++ b)
      | .With _ _ body _ =>
        scanDispatchFields ctx body.val.toList
      | _ => pure []
    result := result ++ fields
  return result

/-- Synthesize a default `__init__` declaration and procedure for a class that lacks one.
    Returns a `PythonFunctionDecl` (for call-site arity checking) and a `Procedure` (for verification).
    The procedure is derived from the decl so that both stay in sync when the calling convention changes.
    Python's default `__init__` does nothing, so the procedure's implementation is the empty block:
    it is the exact behaviour, not a model of external code. The procedure is `.Opaque` with no
    postconditions, so callers do not see default field values; wiring them through as postconditions
    would enable full verification of reads of those fields. -/
def mkDefaultInitDecl (className : String) : PythonFunctionDecl × Procedure :=
  let initDeclName := className ++ "@__init__"
  -- Build the decl as the single source of truth
  let decl : PythonFunctionDecl := {
    name := initDeclName
    -- `args` excludes `self`, matching the convention in `pyFuncDefToPythonFunctionDecl`
    -- where `self` is stripped via `.tail` for methods inside a class.
    args := []
    kwargsName := none
    ret := some { source := unknownSource,
                  laurelType := mkHighTypeMd (.UserDefined { text := className }),
                  typeTesters := #[] }
  }
  -- Derive the procedure from the decl, mirroring translateMethod's convention
  let selfParam : Parameter := {
    name := "self"
    type := mkHighTypeMd (.UserDefined (mkId className))
  }
  let inputs := [selfParam]
  let proc : Procedure := {
    name := { text := decl.name }
    inputs := inputs
    outputs := [{name := "LaurelResult", type := AnyTy}]
    preconditions := [{ condition := mkStmtExprMd (StmtExpr.LiteralBool true) }]
    decreases := none
    body := .Opaque [] (some (mkStmtExprMd (StmtExpr.Block [] none [] none))) wildcardModifies
  }
  (decl, proc)

/-- Translate a Python class to a Laurel CompositeType. returns:
   - `CompositeType`: the type definition (fields, name); its `instanceProcedures` is set to `[]`
     because the Laurel→Core translator does not yet support instance procedures.
   - `Array Procedure`: the translated method procedures, added as top-level static procedures
     with mangled names (`ClassName@method`) so they can be called via static `Call`.
   - `List PythonFunctionDecl`: function signatures for the class methods. -/
def translateClass (ctx : TranslationContext) (classStmt : stmt SourceRange)
    : Except TranslationError (CompositeType × Array Procedure × List PythonFunctionDecl) := do
  match classStmt with
  | .ClassDef _ className _bases _ ⟨_, body⟩ _ _ =>
    let className := className.val
    let ctx := {ctx with currentClassName:= className}
    let classFunDeclsAndBody  ← body.toList.filterMapM (λ s => do match s with
      | .FunctionDef sr _ _ funcBody _ _ _ _ =>
          let funcDecl ← pyFuncDefToPythonFunctionDecl ctx s
          .ok (some (funcDecl, sr, funcBody.val.toList))
      | _ => .ok none)
    let classFunDecls := classFunDeclsAndBody.unzip.fst
    -- Synthesize a default __init__ if the class doesn't define one
    let hasInit := classFunDecls.any (fun d => d.name == className ++ "@__init__")
    let (classFunDecls, defaultInitProc) :=
      if hasInit then (classFunDecls, none)
      else
        let (decl, proc) := mkDefaultInitDecl className
        (decl :: classFunDecls, some proc)

    let ctx := {ctx with functionSignatures:= ctx.functionSignatures ++ classFunDecls}
    -- Extract fields from class-level annotations and __init__ body, with dedup
    let classLevelFields ← extractClassFields ctx body
    let mut fields := classLevelFields
    for stmt in body do
      match stmt with
      | .FunctionDef _ name _ initBody _ _ _ _ =>
        if name.val == "__init__" then
          let initFields ← extractFieldsFromInit ctx initBody.val
          -- Only add fields not already declared at class level
          for f in initFields do
            unless fields.any (fun existing => existing.name.text == f.name.text) do
              fields := fields ++ [f]
      | _ => pure ()

    -- Populate field type maps so method bodies can wrap field accesses in Any coercions
    let classFields := fields.foldl (fun m f => m.insert f.name.text f.type.val) (ctx.classFieldHighType[className]?.getD {})
    -- Detect dispatch calls in __init__ (e.g. self.client = boto3.client('s3'))
    -- and record the resolved composite type for method dispatch only.
    -- Handles both plain assignments and annotated assignments.
    -- Scans recursively into nested blocks (if/try/for/while/with).
    let mut dispatchFields : Std.HashMap String String := {}
    let mut conflictingFields : Std.HashSet String := {}
    for stmt in body do
      if let .FunctionDef _ name _ initBody _ _ _ _ := stmt then
        if name.val == "__init__" then
          let dispatchResult ← scanDispatchFields ctx initBody.val.toList
          for (fieldName, cn) in dispatchResult do
            match dispatchFields[fieldName]? with
            | some existing =>
              if existing != cn then
                conflictingFields := conflictingFields.insert fieldName
                continue
            | none => pure ()
            dispatchFields := dispatchFields.insert fieldName cn
    -- Remove fields with conflicting types (e.g., different types in if/else branches)
    for f in conflictingFields do
      dispatchFields := dispatchFields.erase f
    let ctx := {ctx with
      classFieldHighType := ctx.classFieldHighType.insert className classFields
      dispatchFieldTypes := ctx.dispatchFieldTypes.insert className dispatchFields}

    -- Translate each method
    -- Keep the translated body only for classes not involved in inheritance;
    -- for hierarchy classes, strip to opaque since call sites emit holes anyway
    -- and the resolution pass may not handle all constructs in method bodies.
    let inHierarchy := ctx.classesInHierarchy.contains className
    let mut instanceProcedures : Array Procedure := #[]

    for (funcDecl, sr,  funcBody) in classFunDeclsAndBody do
      let (proc, _) ← translateFunction ctx sr funcDecl $ if inHierarchy then none else funcBody
      instanceProcedures := instanceProcedures.push proc
    -- Add synthesized default __init__ if needed
    if let some initProc := defaultInitProc then
      instanceProcedures := instanceProcedures.push initProc


    return ({
      name := className
      extending := []  -- No inheritance support for now
      fields := fields
      instanceProcedures := [] -- Laurel→Core does not yet translate CompositeType.instanceProcedures
                               -- (see LaurelToCoreTranslator.translateTypes, which emits NotYetImplemented);
                               -- methods are instead returned as top-level static procedures with
                               -- mangled names (ClassName@method) and explicit self parameters.
    }, instanceProcedures, classFunDecls)
  | _ => throw (.internalError "Expected ClassDef")

def getFunctions (decls: List Core.Decl) : List String :=
  decls.filterMap (λ decl =>
    match decl.kind with
        |.func => some decl.name.name
        | _ => none)

def getDatatypeFunctions (decls: List Core.Decl) : List String :=
  decls.flatMap (λ decl =>
    match h: decl.kind with
        |.type =>
          let typedec := decl.getTypeDecl (by simp_all)
          match typedec with
          | .data dtypes =>
            let constructors := dtypes.flatMap (λ t => t.constrs.map (λ c => c.name.name))
            let destructors := dtypes.flatMap (λ t => (t.constrs.flatMap (λ c => c.args.map (fun (n, _) => t.name ++ ".." ++ n.name))))
            let testers := dtypes.flatMap (λ t => t.constrs.map (λ c => c.testerName))
            constructors ++ destructors ++ testers
          | _ => []
        | _ => [])


def getPreludeFunctions (prelude: Core.Program) : List String := (getFunctions prelude.decls) ++ (getDatatypeFunctions prelude.decls)
def getPreludeProcedures (prelude: Core.Program) : List String :=
  prelude.decls.filterMap (λ decl =>
    match decl.kind with
        |.proc => some decl.name.name
        | _ => none)

/-- Information extracted from the prelude that `pythonToLaurel` needs.
    This decouples the translation from a specific `Core.Program` representation,
    allowing the caller to supply prelude info from Laurel-level declarations. -/
structure PreludeInfo where
  /-- Type names (datatype, synonym, constructor names) -/
  types : Std.HashSet String := {}
  /-- Composite type names (need UserDefined in Laurel, not TCore) -/
  compositeTypes : Std.HashSet String := {}
  /-- Procedure names with input/output type signatures -/
  procedures : Std.HashMap String CoreProcedureSignature := {}
  /-- Procedure signatures as PythonFunctionDecl (with arg names) -/
  functionSignatures : List PythonFunctionDecl := []
  /-- Function names (Core functions + datatype constructors/destructors/testers) -/
  functions : List String := []
  /-- Function that may return Any of exception -/
  maybeExceptionFunctions : List String := []
  /-- Procedure names (non-function callables) -/
  procedureNames : List String := []
  /-- Names of procedures that should generate calls (have transparent bodies or preconditions). -/
  callableProcedures : Std.HashSet String := {}
  /-- Maps Python-visible names to their structured symbol info.
      Includes both canonical Laurel names and unprefixed aliases. -/
  importedSymbols : Std.HashMap String ImportedSymbol := {}
  /-- Classes whose spec is considered exhaustive (lists all methods).
      Only these classes trigger "Unknown method" errors for unmodeled calls. -/
  exhaustiveClasses : Std.HashSet String := {}

/-- Extract `PreludeInfo` from a `Core.Program`. -/
def PreludeInfo.ofCoreProgram (prelude : Core.Program) : PreludeInfo where
  types := .ofList (extractPreludeTypes prelude)
  procedures := .ofList (extractPreludeProcedures prelude)
  functionSignatures := preludeSignatureToPythonFunctionDecl prelude
  functions := getPreludeFunctions prelude
  procedureNames := getPreludeProcedures prelude

/-- Convert a Laurel `HighType` to the same string name that `getTypeName` would
    produce from the corresponding Core `LMonoTy` after translation. -/
def getHighTypeName : Laurel.HighType → String
  | .TInt => "int"
  | .TBool => "bool"
  | .TString => "string"
  | .TVoid => "void"
  | .TFloat64 => "real"
  | .UserDefined name => name.text
  | .TSet _ => "Map"
  | .TMap _ _ => "Map"
  | _ => "unknown"

/-- Extract `PreludeInfo` from a Laurel `Program`. -/
def PreludeInfo.ofLaurelProgram (prog : Laurel.LaurelProgram) : PreludeInfo where
  types :=
    prog.types.foldl (init := {}) fun s td =>
      match td with
      | .Composite _ => s
      | .Constrained ct => s.insert ct.name.text
      | .Datatype dt => s.insert dt.name.text
      | .Alias ta => s.insert ta.name.text
      -- Opaque types have no constructors but are still prelude type names.
      | .Opaque ot => s.insert ot.name.text
  compositeTypes :=
    prog.types.foldl (init := {}) fun s td =>
      match td with
      | .Composite ct => s.insert ct.name.text
      | _ => s
  procedures :=
    prog.staticProcedures.foldl (init := {}) fun m p =>
      if p.body.isExternal then m
      else
        -- Use "Any" for all parameter types to match the Python→Laurel
        -- pipeline's Any-wrapping convention at call sites.
        let ins := p.inputs.map fun _ => "Any"
        let outs := p.outputs.map fun param => getHighTypeName param.type.val
        m.insert p.name.text { inputs := ins, outputs := outs }
  functionSignatures :=
    prog.staticProcedures.filterMap fun p =>
      if p.body.isExternal then none
      else
        let noneexpr : expr SourceRange := .Constant default (.ConNone default) default
        let args := p.inputs.map fun param =>
          let argName := if param.name.text.startsWith paramInputPrefix then
            (param.name.text.drop paramInputPrefix.length).toString
          else param.name.text
          {name:= argName, source := unknownSource, laurelType := param.type, typeTesters := pyLauTypeTesters [getHighTypeName param.type.val], default:= some noneexpr}
        let ret := p.outputs.head?.map fun param =>
          let tys := [getHighTypeName param.type.val]
          { source := unknownSource, laurelType := param.type,
            typeTesters := pyLauTypeTesters tys : PyRetInfo }
        some { name := p.name.text, args := args, kwargsName := none, ret := ret }
  functions :=
    let dtFuncs := prog.types.flatMap fun td =>
      match td with
      | .Datatype dt =>
        let ctors := dt.constructors.map fun c => c.name.text
        let destrs := dt.constructors.flatMap fun c =>
          c.args.flatMap fun a =>
            [dt.name.text ++ ".." ++ a.name.text,
             dt.name.text ++ ".." ++ a.name.text ++ "!"]
        let testers := dt.constructors.map fun c => "is" ++ c.name.text
        ctors ++ destrs ++ testers
      | _ => []
    dtFuncs
  maybeExceptionFunctions :=  prog.staticProcedures.filterMap fun p =>
    if p.name.text ∈ AnyMaybeExceptionList then some p.name.text else none
  procedureNames :=
    prog.staticProcedures.filterMap fun p =>
      if p.body.isExternal then none else some p.name.text
  callableProcedures :=
    prog.staticProcedures.foldl (init := {}) fun s p =>
      match p.body with
      | .Transparent _ => s.insert p.name.text
      | .Opaque _ (some _) _ => s.insert p.name.text
      | .Opaque _ none mods =>
        -- A bodiless PySpec model is a real callable procedure when it
        -- declares a contract or effects (wildcard frame, module ghosts).
        if !p.preconditions.isEmpty || mods.any (!·.targets.isEmpty)
            || !p.readsGlobals.isEmpty || !p.writesGlobals.isEmpty then
          s.insert p.name.text
        else s
      | _ => if !p.preconditions.isEmpty then s.insert p.name.text else s

/-- Merge two `PreludeInfo` values by concatenating each field. -/
def PreludeInfo.merge (a b : PreludeInfo) : PreludeInfo where
  types := b.types.fold (init := a.types) fun s n => s.insert n
  compositeTypes := b.compositeTypes.fold (init := a.compositeTypes) fun s n => s.insert n
  procedures := b.procedures.fold (init := a.procedures) fun m k v => m.insert k v
  functionSignatures := a.functionSignatures ++ b.functionSignatures
  functions := a.functions ++ b.functions
  maybeExceptionFunctions := a.maybeExceptionFunctions ++ b.maybeExceptionFunctions
  procedureNames := a.procedureNames ++ b.procedureNames
  callableProcedures := b.callableProcedures.fold (init := a.callableProcedures) fun s n => s.insert n
  importedSymbols := b.importedSymbols.fold (init := a.importedSymbols) fun m k v => m.insert k v

private def moduleGlobalNameCollides (ctx : TranslationContext) (name : String) : Bool :=
  frontendReservedGlobalNames.contains name ||
  name.startsWith moduleGlobalBoundPrefix ||
  moduleSymbolExists ctx name ||
  moduleSymbolExists ctx (moduleGlobalBoundName name)

private partial def collectTargetNames
    (target : expr SourceRange) : List (String × SourceRange) :=
  match target with
  | .Name sr name _ => [(name.val, sr)]
  | .Tuple _ elts _
  | .List _ elts _ => elts.val.toList.flatMap collectTargetNames
  | .Starred _ inner _ => collectTargetNames inner
  | _ => []

private partial def collectModuleBoundNames
    (stmts : List (stmt SourceRange)) : List (String × stmt SourceRange) :=
  let rec go (s : stmt SourceRange) : List (String × stmt SourceRange) :=
    match s with
    | .Assign _ targets _ _ =>
      targets.val.toList.flatMap fun target =>
        (collectTargetNames target).map fun (name, _) => (name, s)
    | .AnnAssign _ target _ _ _ =>
      (collectTargetNames target).map fun (name, _) => (name, s)
    | .AugAssign _ target _ _ =>
      (collectTargetNames target).map fun (name, _) => (name, s)
    | .If _ _ body orelse =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .While _ _ body orelse =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .For _ target _ body orelse _
    | .AsyncFor _ target _ body orelse _ =>
      (collectTargetNames target).map (fun (name, _) => (name, s))
        ++ body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .With _ items body _
    | .AsyncWith _ items body _ =>
      let bound := items.val.toList.flatMap fun item =>
        match item with
        | .mk_withitem _ _ optVars =>
          match optVars.val with
          | some target =>
            (collectTargetNames target).map fun (name, _) => (name, s)
          | none => []
      bound ++ body.val.toList.flatMap go
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      body.val.toList.flatMap go
        ++ (handlers.val.toList.flatMap fun h => match h with
            | .ExceptHandler _ _ _ hbody => hbody.val.toList.flatMap go)
        ++ orelse.val.toList.flatMap go ++ finalbody.val.toList.flatMap go
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c => match c with
        | .mk_match_case _ _ _ body => body.val.toList.flatMap go
    | _ => []
  stmts.flatMap go

private partial def collectAllGlobalDeclNames
    (stmts : List (stmt SourceRange)) : List String :=
  let rec go (s : stmt SourceRange) : List String :=
    match s with
    | .Global _ names => names.val.toList.map (·.val)
    | .FunctionDef _ _ _ body _ _ _ _
    | .AsyncFunctionDef _ _ _ body _ _ _ _
    | .ClassDef _ _ _ _ body _ _ => collectAllGlobalDeclNames body.val.toList
    | .If _ _ body orelse
    | .While _ _ body orelse =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .With _ _ body _
    | .AsyncWith _ _ body _ => body.val.toList.flatMap go
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      body.val.toList.flatMap go
        ++ (handlers.val.toList.flatMap fun h => match h with
            | .ExceptHandler _ _ _ hbody => hbody.val.toList.flatMap go)
        ++ orelse.val.toList.flatMap go ++ finalbody.val.toList.flatMap go
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c => match c with
        | .mk_match_case _ _ _ body => body.val.toList.flatMap go
    | _ => []
  stmts.flatMap go

private partial def collectGlobalsInDroppedClassConstructs
    (stmts : List (stmt SourceRange)) : List String :=
  let rec go (s : stmt SourceRange) : List String :=
    match s with
    | .AsyncFunctionDef _ _ _ body _ _ _ _
    | .ClassDef _ _ _ _ body _ _ => collectAllGlobalDeclNames body.val.toList
    | .FunctionDef _ _ _ _ _ _ _ _ => []
    | .If _ _ body orelse
    | .While _ _ body orelse =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ =>
      body.val.toList.flatMap go ++ orelse.val.toList.flatMap go
    | .With _ _ body _
    | .AsyncWith _ _ body _ => body.val.toList.flatMap go
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      body.val.toList.flatMap go
        ++ (handlers.val.toList.flatMap fun h => match h with
            | .ExceptHandler _ _ _ hbody => hbody.val.toList.flatMap go)
        ++ orelse.val.toList.flatMap go ++ finalbody.val.toList.flatMap go
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c => match c with
        | .mk_match_case _ _ _ body => body.val.toList.flatMap go
    | _ => []
  stmts.flatMap go

private structure ModuleImportBinding where
  name : String
  statement : stmt SourceRange
  isModuleScope : Bool

private structure DirectImportBinding where
  localName : String
  moduleName : String
  importedName : Option String
  source : SourceRange

/-- Collect direct, absolute module imports with their local binding names. -/
private def collectDirectImportBindings
    (stmts : Array (stmt SourceRange)) : List DirectImportBinding :=
  stmts.toList.flatMap fun s => match s with
    | .Import sr aliases => aliases.val.toList.map fun a => match a with
      | .mk_alias _ moduleName asName =>
        let localName := asName.val.map (·.val) |>.getD (moduleName.val.splitOn ".").head!
        { localName, moduleName := moduleName.val, importedName := none, source := sr }
    | .ImportFrom sr moduleName aliases level =>
      let isAbsolute := level.val.all fun value => value.value == 0
      if !isAbsolute then [] else
        match moduleName.val with
        | none => []
        | some moduleName => aliases.val.toList.map fun a => match a with
          | .mk_alias _ importedName asName =>
            let localName := asName.val.map (·.val) |>.getD importedName.val
            { localName, moduleName := moduleName.val,
              importedName := some importedName.val, source := sr }
    | _ => []

/-- Collect imports whose targets resolve to the module namespace. Imports in
    module control flow are module-scoped; imports in functions/classes are
    included only when their target is explicitly declared global. -/
private partial def collectModuleImports
    (stmts : List (stmt SourceRange)) : List ModuleImportBinding :=
  let rec go (scopeGlobals : Option (Std.HashSet String))
      (s : stmt SourceRange) : List ModuleImportBinding :=
    let scanStmts body := body.val.toList.flatMap (go scopeGlobals)
    match s with
    | .Import _ _
    | .ImportFrom _ _ _ _ =>
      (importBoundNames s).filterMap fun name =>
        if scopeGlobals.all (·.contains name) then
          some {
            name := name
            statement := s
            isModuleScope := scopeGlobals.isNone
          }
        else
          none
    | .FunctionDef _ _ _ body _ _ _ _
    | .AsyncFunctionDef _ _ _ body _ _ _ _
    | .ClassDef _ _ _ _ body _ _ =>
      let globals := Std.HashSet.ofList (collectGlobalDeclNames body.val.toList)
      body.val.toList.flatMap (go (some globals))
    | .If _ _ body orelse
    | .While _ _ body orelse =>
      scanStmts body ++ scanStmts orelse
    | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ =>
      scanStmts body ++ scanStmts orelse
    | .With _ _ body _
    | .AsyncWith _ _ body _ => scanStmts body
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      scanStmts body
        ++ (handlers.val.toList.flatMap fun handler =>
          match handler with
          | .ExceptHandler _ _ _ handlerBody => scanStmts handlerBody)
        ++ scanStmts orelse ++ scanStmts finalbody
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c =>
        match c with
        | .mk_match_case _ _ _ body => scanStmts body
    | _ => []
  stmts.flatMap (go none)

/-- Collect definitions executed in module scope, including definitions nested
    under module-level control flow, without entering a nested definition. -/
private partial def collectModuleScopeDefinitions
    (stmts : List (stmt SourceRange)) : List (stmt SourceRange) :=
  let rec go (s : stmt SourceRange) : List (stmt SourceRange) :=
    let scanStmts body := body.val.toList.flatMap go
    match s with
    | .FunctionDef ..
    | .AsyncFunctionDef ..
    | .ClassDef .. => [s]
    | .If _ _ body orelse
    | .While _ _ body orelse =>
      scanStmts body ++ scanStmts orelse
    | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ =>
      scanStmts body ++ scanStmts orelse
    | .With _ _ body _
    | .AsyncWith _ _ body _ => scanStmts body
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      scanStmts body
        ++ (handlers.val.toList.flatMap fun handler =>
          match handler with
          | .ExceptHandler _ _ _ handlerBody => scanStmts handlerBody)
        ++ scanStmts orelse ++ scanStmts finalbody
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c =>
        match c with
        | .mk_match_case _ _ _ body => scanStmts body
    | _ => []
  stmts.flatMap go

private def collectModuleValueRebindings
    (stmts : Array (stmt SourceRange)) : Std.HashSet String :=
  let assigned := (collectModuleBoundNames stmts.toList).foldl
    (init := ({} : Std.HashSet String)) fun names (name, _) => names.insert name
  (collectModuleScopeDefinitions stmts.toList).foldl (init := assigned) fun names s =>
    match s with
    | .FunctionDef _ name _ _ _ _ _ _
    | .AsyncFunctionDef _ name _ _ _ _ _ _
    | .ClassDef _ name _ _ _ _ _ => names.insert name.val
    | _ => names

private def hasTrustedDirectImport
    (imports : List DirectImportBinding)
    (rebindings : Std.HashSet String)
    (localName moduleName : String)
    (importedName : Option String)
    (useSource : SourceRange) : Bool :=
  if rebindings.contains localName then false else
    let matching := imports.filter (·.localName == localName)
    !matching.isEmpty &&
      matching.all (fun binding =>
        binding.moduleName == moduleName && binding.importedName == importedName) &&
      matching.any (·.source.start.byteIdx <= useSource.start.byteIdx)

private partial def collectExplicitGlobalWrites
    (stmts : List (stmt SourceRange)) : List (String × stmt SourceRange) :=
  let rec scanScope (globals : Std.HashSet String)
      (s : stmt SourceRange) : List (String × stmt SourceRange) :=
    let activeTargets (target : expr SourceRange) :=
      (collectTargetNames target).filterMap fun (name, _) =>
        if globals.contains name then some (name, s) else none
    let scanStmts body :=
      body.val.toList.flatMap (scanScope globals)
    match s with
    | .Assign _ targets _ _ => targets.val.toList.flatMap activeTargets
    | .AnnAssign _ target _ value _ =>
      if value.val.isSome then activeTargets target else []
    | .AugAssign _ target _ _ => activeTargets target
    | .Delete _ targets => targets.val.toList.flatMap activeTargets
    | .Import _ _
    | .ImportFrom _ _ _ _ =>
      (importBoundNames s).filterMap fun name =>
        if globals.contains name then some (name, s) else none
    | .FunctionDef _ _ _ body _ _ _ _
    | .AsyncFunctionDef _ _ _ body _ _ _ _
    | .ClassDef _ _ _ _ body _ _ =>
      let nestedGlobals := Std.HashSet.ofList (collectGlobalDeclNames body.val.toList)
      body.val.toList.flatMap (scanScope nestedGlobals)
    | .If _ _ body orelse
    | .While _ _ body orelse =>
      scanStmts body ++ scanStmts orelse
    | .For _ target _ body orelse _
    | .AsyncFor _ target _ body orelse _ =>
      activeTargets target ++ scanStmts body ++ scanStmts orelse
    | .With _ items body _
    | .AsyncWith _ items body _ =>
      let bound := items.val.toList.flatMap fun item => match item with
        | .mk_withitem _ _ optVars =>
          optVars.val.map activeTargets |>.getD []
      bound ++ scanStmts body
    | .Try _ body handlers orelse finalbody
    | .TryStar _ body handlers orelse finalbody =>
      scanStmts body
        ++ (handlers.val.toList.flatMap fun h => match h with
            | .ExceptHandler _ _ _ hbody => scanStmts hbody)
        ++ scanStmts orelse ++ scanStmts finalbody
    | .Match _ _ cases =>
      cases.val.toList.flatMap fun c => match c with
        | .mk_match_case _ _ _ body => scanStmts body
    | _ => []
  (collectModuleScopeDefinitions stmts).flatMap fun s => match s with
    | .FunctionDef _ _ _ body _ _ _ _
    | .AsyncFunctionDef _ _ _ body _ _ _ _
    | .ClassDef _ _ _ _ body _ _ =>
      let globals := Std.HashSet.ofList (collectGlobalDeclNames body.val.toList)
      body.val.toList.flatMap (scanScope globals)
    | _ => []

/-- Collect simple names that require static fields. Function and class bodies
    contribute only assignments declared `global`; aliases, composites, and
    conflicting top-level names are excluded from static fields and handled
    separately. -/
private partial def collectModuleGlobals (ctx : TranslationContext)
    (body : Array (stmt SourceRange))
    : Array (String × SourceRange) × Std.HashSet String :=
  let directImports := collectDirectImportBindings body
  let moduleValueRebindings := collectModuleValueRebindings body
  let isLoggingHandle (value : expr SourceRange) : Bool :=
    match value with
    | .Call _ (.Attribute _ (.Name _ moduleName _) methodName _) _ _ =>
      methodName.val == "getLogger" &&
        hasTrustedDirectImport directImports moduleValueRebindings
          moduleName.val "logging" none value.ann
    | _ => false
  let isExcluded (name : String) : Bool :=
    name == "__name__" ||
    moduleGlobalNameCollides ctx name
  let isTypeNameExpr (value : expr SourceRange) : Bool :=
    match value with
    | .Name _ rhsName _ => isKnownType ctx rhsName.val
    -- Subscripted constructors (`list[int]`, `Optional[str]`) also name a type,
    -- so an unannotated alias to one must stay out of static fields.
    | .Subscript _ (.Name _ baseName _) _ _ =>
      isKnownType ctx baseName.val ||
        baseName.val ∈ ["list", "dict", "tuple", "set", "frozenset",
                        "Optional", "Union", "Callable",
                        "List", "Dict", "Tuple", "Set", "FrozenSet"]
    | _ => false
  -- A type alias binds a type rather than a value, so no target of the
  -- assignment can be lowered to a static field. Chained targets share one
  -- right-hand side (`T1 = T2 = int`), so every target aliases the same type.
  let isTypeAliasAssign (targets : Array (expr SourceRange))
      (value : expr SourceRange) : Bool :=
    !targets.isEmpty
      && targets.all (fun target => match target with
        | .Name _ _ _ => true
        | _ => false)
      && isTypeNameExpr value
  -- Annotated aliases (`T: TypeAlias = int`, `T: type = int`) declare a type
  -- through the annotation, and `T: Alias = int` through the right-hand side.
  let isAnnotatedTypeAlias (annotation : expr SourceRange)
      (value : Option (expr SourceRange)) : Bool :=
    let annotationNamesType := match annotation with
      | .Name _ annName _ => annName.val == "type" || annName.val == "TypeAlias"
      | _ => false
    let valueNamesType := match value with
      | some v => isTypeNameExpr v
      | none => false
    annotationNamesType || valueNamesType
  -- Any composite or type-alias assignment keeps that name out of static fields.
  let add (acc : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String)
      (name : String) (sr : SourceRange) :=
    let (found, seen, poisoned) := acc
    if seen.contains name || isExcluded name then acc
    else (found.push (name, sr), seen.insert name, poisoned)
  let poison (acc : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String)
      (names : List (String × SourceRange)) :=
    names.foldl (init := acc) fun (found, seen, poisoned) (name, _) =>
      (found, seen, poisoned.insert name)
  let isActiveTarget (scopeGlobals : Option (Std.HashSet String))
      (name : String) : Bool := scopeGlobals.all (·.contains name)
  let addTarget (scopeGlobals : Option (Std.HashSet String))
      (acc : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String)
      (target : expr SourceRange) :=
    (collectTargetNames target).foldl (init := acc) fun acc (name, sr) =>
      if isActiveTarget scopeGlobals name then add acc name sr else acc
  let rec go (scopeGlobals : Option (Std.HashSet String))
      (acc : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String)
      (s : stmt SourceRange) : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String :=
    let goStmts (scopeGlobals : Option (Std.HashSet String))
        (acc : Array (String × SourceRange) × Std.HashSet String × Std.HashSet String)
        (stmts : Array (stmt SourceRange)) :=
      stmts.foldl (go scopeGlobals) acc
    match s with
    | .Assign _ targets value _ =>
      let activeNames := targets.val.toList.flatMap collectTargetNames
        |>.filter fun (name, _) => isActiveTarget scopeGlobals name
      if activeNames.isEmpty then acc
      else if (scopeGlobals.isNone && isTypeAliasAssign targets.val value)
          || (inferClassTypeFromLaurelExpr ctx value).isSome then
        poison acc activeNames
      else if scopeGlobals.isNone && isLoggingHandle value then acc
      else activeNames.foldl (init := acc) fun acc (name, sr) => add acc name sr
    | .AnnAssign _ target annotation value _ =>
      match target with
      | .Name sr n _ =>
        if !isActiveTarget scopeGlobals n.val then acc
        else if (value.val.bind (inferClassTypeFromLaurelExpr ctx ·)).isSome
            || (scopeGlobals.isNone && isAnnotatedTypeAlias annotation value.val) then
          poison acc [(n.val, sr)]
        else if scopeGlobals.isNone && value.val.any isLoggingHandle then acc
        else add acc n.val sr
      | _ => acc
    | .AugAssign _ target _ _ =>
      match target with
      | .Name sr n _ =>
        if isActiveTarget scopeGlobals n.val then add acc n.val sr else acc
      | _ => acc
    | .Global sr names =>
      names.val.foldl (init := acc) fun acc n => add acc n.val sr
    | .FunctionDef _ _ _ fbody _ _ _ _
    | .AsyncFunctionDef _ _ _ fbody _ _ _ _ =>
      let globals := Std.HashSet.ofList (collectGlobalDeclNames fbody.val.toList)
      goStmts (some globals) acc fbody.val
    | .ClassDef _ _ _ _ cbody _ _ =>
      let globals := Std.HashSet.ofList (collectGlobalDeclNames cbody.val.toList)
      goStmts (some globals) acc cbody.val
    | .If _ _ thenb elseb =>
      goStmts scopeGlobals (goStmts scopeGlobals acc thenb.val) elseb.val
    | .While _ _ wbody orelse =>
      goStmts scopeGlobals (goStmts scopeGlobals acc wbody.val) orelse.val
    | .For _ target _ fbody orelse _
    | .AsyncFor _ target _ fbody orelse _ =>
      let acc := addTarget scopeGlobals acc target
      goStmts scopeGlobals (goStmts scopeGlobals acc fbody.val) orelse.val
    | .With _ items wbody _
    | .AsyncWith _ items wbody _ =>
      let acc := items.val.foldl (init := acc) fun acc item =>
        match item with
        | .mk_withitem _ _ optVars =>
          match optVars.val with
          | some target => addTarget scopeGlobals acc target
          | none => acc
      goStmts scopeGlobals acc wbody.val
    | .Try _ tbody handlers orelse finalbody
    | .TryStar _ tbody handlers orelse finalbody =>
      let acc := goStmts scopeGlobals acc tbody.val
      let acc := handlers.val.foldl (init := acc) fun acc h =>
        match h with
        | .ExceptHandler _ _ _ hbody => goStmts scopeGlobals acc hbody.val
      let acc := goStmts scopeGlobals acc orelse.val
      goStmts scopeGlobals acc finalbody.val
    | .Match _ _ cases =>
      cases.val.foldl (init := acc) fun acc c =>
        match c with
        | .mk_match_case _ _ _ cbody => goStmts scopeGlobals acc cbody.val
    | _ => acc
  let (found, _, poisoned) := body.foldl (go none) (#[], {}, {})
  (found.filter fun (n, _) => !poisoned.contains n, poisoned)

/-- Translate Python module to Laurel Program using pre-extracted prelude info. -/
def pythonToLaurel (info : PreludeInfo)
    (body : Array (stmt SourceRange))
    (filePath : String := "")
    (overloadTable : OverloadTable := {})
    : Except TranslationError (Laurel.LaurelProgram × TranslationContext) := do
  let moduleDefinitions := collectModuleScopeDefinitions body.toList
  let directImports := collectDirectImportBindings body
  let moduleValueRebindings := collectModuleValueRebindings body
  -- Collect user function names (top-level and class methods)
  let userFunctions := body.toList.flatMap fun stmt =>
    match stmt with
    | .FunctionDef _ name _ _ _ _ _ _ => [name.val]
    | .ClassDef _ className _ _ clsBody _ _ =>
      clsBody.val.toList.filterMap fun s =>
        match s with
        | .FunctionDef _ methodName _ _ _ _ _ _ =>
          some (manglePythonMethod className.val methodName.val)
        | _ => none
    | _ => []
  -- Identify classes involved in inheritance hierarchies. Method calls on
  -- these classes may be dynamically dispatched, so call sites conservatively
  -- emit holes instead of static calls.
  let classesInHierarchy : Std.HashSet String :=
      moduleDefinitions.foldl (init := {}) fun acc stmt =>
    match stmt with
    | .ClassDef _ className bases _ _ _ _ =>
      let hasNontrivialBases := bases.val.toList.any fun b =>
        match b with
        | expr.Name _ ⟨_, "object"⟩ _ => false
        | _ => true
      let acc := bases.val.toList.foldl (init := acc) fun acc' b =>
        match b with
        | expr.Name _ ⟨_, baseName⟩ _ =>
          if baseName == "object" then acc' else acc'.insert baseName
        | _ => acc'
      if hasNontrivialBases then acc.insert className.val else acc
    | _ => acc
  -- Reject globals where this frontend would otherwise drop their effects.
  for stmt in moduleDefinitions do
    if let .ClassDef _ className _ _ classBody decoratorList _ := stmt then
      -- Accept dataclass only when the decorator name is bound directly to the
      -- standard-library module and has not been rebound in module scope.
      let isDataclassRef (d : expr SourceRange) : Bool :=
        match d with
        | .Name _ dName _ =>
          hasTrustedDirectImport directImports moduleValueRebindings
            dName.val "dataclasses" (some "dataclass") d.ann
        | .Attribute _ (.Name _ moduleName _) dName _ =>
          dName.val == "dataclass" &&
            hasTrustedDirectImport directImports moduleValueRebindings
              moduleName.val "dataclasses" none d.ann
        | _ => false
      let isKnownClassDecorator (d : expr SourceRange) : Bool :=
        match d with
        | .Call _ callee _ _ => isDataclassRef callee
        | _ => isDataclassRef d
      if decoratorList.val.toList.any (!isKnownClassDecorator ·) then
        throw (.unsupportedConstruct
          "class decorators are not supported"
          (toString (repr decoratorList)))
      if let some name := (collectGlobalDeclNames classBody.val.toList).head? then
        throw (.unsupportedConstruct
          s!"global variable '{name}' is declared directly in a class body, whose execution is not modeled"
          (toString (repr stmt)))
      if let some name :=
          (collectGlobalsInDroppedClassConstructs classBody.val.toList).head? then
        throw (.unsupportedConstruct
          s!"global variable '{name}' is used in a class construct whose execution is not modeled"
          (toString (repr stmt)))
      if classesInHierarchy.contains className.val then
        for classStmt in classBody.val do
          if let .FunctionDef _ _ _ methodBody _ _ _ _ := classStmt then
            if let some name := (collectAllGlobalDeclNames methodBody.val.toList).head? then
              throw (.unsupportedConstruct
                s!"global variable '{name}' is used in a method whose body is opaque because the class participates in inheritance"
                (toString (repr classStmt)))

  let pyErrorTy : CompositeType := {
    name := {text := "PythonError" }
    extending := []  -- No inheritance support for now
    fields := [{name:= "response", isMutable:= false, type:= AnyTy}]
    instanceProcedures := []
  }

  let overloadCompositeType := Std.HashSet.ofList $
      (overloadTable.values.flatMap (·.entries.values)).map fun ident =>
        ident.toString (sep := "_")

  -- Discover globals before method translation and composite-value detection.
  let userClassNames := body.foldl (init := ({} : Std.HashSet String)) fun names stmt =>
    match stmt with
    | .ClassDef _ name _ _ _ _ _ => names.insert name.val
    | _ => names
  let discoveryTypeNames :=
    ((info.compositeTypes.union overloadCompositeType).union userClassNames).insert "PythonError"
  let discoverySymbols := discoveryTypeNames.fold
    (init := info.importedSymbols) fun symbols name =>
      symbols.insert name (ImportedSymbol.compositeType name)
  let moduleImports := collectModuleImports body.toList
  let moduleSymbols := moduleImports.foldl
    (init := ({} : Std.HashSet String)) fun names binding =>
      if binding.isModuleScope && binding.name != "*" then
        names.insert binding.name
      else
        names
  let discoveryCtx : TranslationContext := {
    functionSignatures := info.functionSignatures
    preludeTypes := info.types
    preludeProcedures := info.procedures
    preludeFunctions := info.functions
    userFunctions := userFunctions
    maybeExceptionFunctions := info.maybeExceptionFunctions
    importedSymbols := discoverySymbols
    moduleSymbols := moduleSymbols
    overloadTable := overloadTable
    classesInHierarchy := classesInHierarchy
    filePath := filePath
  }
  if let some (name, assignment) :=
      (collectModuleBoundNames body.toList).find?
        (fun (name, _) => moduleGlobalNameCollides discoveryCtx name) then
    throw (.unsupportedConstruct
      s!"module variable '{name}' cannot be lowered to a Laurel static field because its name collides with a top-level definition"
      (toString (repr assignment)))
  if let some (name, assignment) :=
      (collectExplicitGlobalWrites body.toList).find?
        (fun (name, _) => moduleGlobalNameCollides discoveryCtx name) then
    throw (.unsupportedConstruct
      s!"global variable '{name}' cannot rebind a top-level definition"
      (toString (repr assignment)))

  let (moduleGlobalDecls, unsupportedModuleGlobals) :=
    collectModuleGlobals discoveryCtx body
  let moduleGlobals := moduleGlobalDecls.foldl
    (fun globals (name, _) => globals.insert name) {}
  for binding in moduleImports do
    if binding.name == "*" && !moduleGlobals.isEmpty then
      throw (.unsupportedConstruct
        "wildcard import cannot coexist with modeled module variables"
        (toString (repr binding.statement)))
    else if moduleGlobals.contains binding.name then
      throw (.unsupportedConstruct
        s!"import binding '{binding.name}' cannot overwrite a modeled module variable"
        (toString (repr binding.statement)))

  let mut compositeTypeNames := info.compositeTypes.union overloadCompositeType

  -- FIRST PASS: Collect all class definitions and field type info
  let mut procedures : Array Procedure := #[]
  let mut compositeTypes : Array TypeDefinition := #[.Composite pyErrorTy]
  compositeTypeNames := compositeTypeNames.insert "PythonError"
  let mut classFieldHighType : Std.HashMap String (Std.HashMap String HighType) := {}
  let mut allClassFuncDecls : List PythonFunctionDecl := []
  let mut exhaustiveClasses := info.exhaustiveClasses
  for stmt in body do
    match stmt with
    | .ClassDef _ _ _ _ _ _ _ =>
      -- Build importedSymbols with user-defined classes discovered so far
      let localSymbols := compositeTypeNames.fold
        (init := info.importedSymbols) fun m name =>
          m.insert name (ImportedSymbol.compositeType name)
      let initCtx : TranslationContext := {
        moduleGlobals := moduleGlobals
        unsupportedModuleGlobals := unsupportedModuleGlobals
        functionSignatures := info.functionSignatures ++ allClassFuncDecls
        preludeTypes := info.types,
        preludeFunctions := info.functions
        importedSymbols := localSymbols,
        moduleSymbols := moduleSymbols
        compositeTypeReverse := localSymbols.fold (init := ({}:Std.HashMap String String)) fun m k v =>
          match v with
          | .compositeType laurelName => if laurelName != k then m.insert laurelName k else m
          | _ => m,
        overloadTable := overloadTable,
        classFieldHighType := classFieldHighType,
        userFunctions := userFunctions,
        classesInHierarchy := classesInHierarchy,
        filePath := filePath
      }
      let (composite, instanceProcedures, classFuncDecls) ← translateClass initCtx stmt
      allClassFuncDecls := allClassFuncDecls ++ classFuncDecls
      procedures := procedures ++ instanceProcedures
      compositeTypes := compositeTypes.push <| .Composite composite
      compositeTypeNames := compositeTypeNames.insert composite.name.text
      -- User-defined classes are exhaustive: all methods are visible
      exhaustiveClasses := exhaustiveClasses.insert composite.name.text
      -- Collect field types for Any coercions in field accesses
      let fieldMap := composite.fields.foldl (fun m f => m.insert f.name.text f.type.val) (classFieldHighType[composite.name.text]?.getD {})
      classFieldHighType := classFieldHighType.insert composite.name.text fieldMap
    | _ => pure ()

  -- Merge user-defined class names into importedSymbols
  let importedSymbols := compositeTypeNames.fold
    (init := info.importedSymbols) fun m name =>
      m.insert name (ImportedSymbol.compositeType name)

  -- Precompute reverse map: laurelName → pythonName for composite types
  let compositeTypeReverse := importedSymbols.fold (init := ({}:Std.HashMap String String)) fun m k v =>
    match v with
    | .compositeType laurelName => if laurelName != k then m.insert laurelName k else m
    | _ => m

  let mut ctx : TranslationContext := {
    currentClassName := none,
    moduleGlobals := moduleGlobals
    unsupportedModuleGlobals := unsupportedModuleGlobals
    functionSignatures := info.functionSignatures ++ allClassFuncDecls
    preludeTypes := info.types,
    preludeProcedures := info.procedures,
    preludeFunctions := info.functions
    userFunctions := userFunctions,
    maybeExceptionFunctions := info.maybeExceptionFunctions
    classFieldHighType := classFieldHighType,
    overloadTable := overloadTable,
    importedSymbols := importedSymbols,
    moduleSymbols := moduleSymbols
    compositeTypeReverse := compositeTypeReverse,
    exhaustiveClasses := exhaustiveClasses,
    classesInHierarchy := classesInHierarchy,
    filePath := filePath
  }

  -- Separate functions from other statements
  let mut otherStmts : Array (stmt SourceRange) := #[]

  for stmt in body do
    match stmt with
    | .FunctionDef _ _ _ fbody _ _ _ _ =>
      let funcDecl ←  pyFuncDefToPythonFunctionDecl ctx stmt
      let proc ← translateFunction ctx stmt.ann funcDecl fbody.val.toList
      ctx := {ctx with functionSignatures:= ctx.functionSignatures ++ [funcDecl]}
      procedures := procedures.push proc.fst
    | .ClassDef _ _ _ _ _ _ _ =>
      pure ()  -- Already processed in first pass
    | .Assign _ targets value _ =>
      -- Detect type alias pattern: `MyInt = int` (single Name target, Name RHS that is a known type).
      -- Current scope (intentional limitations for initial version):
      --   • Only simple `X = <name>` where RHS passes `isKnownType` (primitives, core mappings,
      --     imported composites, prelude types).
      --   • Chained aliases (`A = int; B = A`) are not detected — newly created aliases are not
      --     added to `isKnownType`'s lookup sets. The transitive resolution in `TypeAliasElim`
      --     handles chains, but the Python frontend won't produce them yet.
      --   • Complex type aliases (`MyDict = Dict[str, Any]`) are not detected — the RHS must be
      --     a `.Name` node, not `.Subscript`.
      --   • PEP 695 `type` statements (`type X = int`) are not handled.
      if targets.val.size == 1 then
        match targets.val[0]!, value with
        | .Name _ lhsName _, .Name _ rhsName _ =>
          if isKnownType ctx rhsName.val then
            let targetTy ← translateType ctx rhsName.val
            compositeTypes := compositeTypes.push (.Alias { name := mkId lhsName.val, target := targetTy })
          else
            otherStmts := otherStmts.push stmt
        | _, _ => otherStmts := otherStmts.push stmt
      else
        otherStmts := otherStmts.push stmt
    | _ =>
      otherStmts := otherStmts.push stmt

  let nameDecl : stmt SourceRange := .AnnAssign default (.Name default {val:= "__name__", ann:= default} default)
                              (.Name default {val:= "str", ann:= default} default)
                              {val:= some $ .Constant default (.ConString default {val:= "__main__", ann:= default}) default , ann:= default}
                              default
  -- Prevent `__main__` from hoisting shadowing local declarations.
  let ctxForMain := { ctx with
    variableTypes :=
      moduleGlobalDecls.toList.map (fun (n, _) => (n, PyLauType.Any)) ++ ctx.variableTypes
    scopeGlobals := moduleGlobals }
  let (bodyBlock, _) ← translateFunctionBody ctxForMain []
    (nameDecl::otherStmts.toList) true

  let md := sourceRangeToSource ctx.filePath { start := 0, stop := 0 }
  let mainProc : Procedure := {
    name := { text := "__main__", source := md },
    inputs := [],
    outputs := [{ name := PyLauFuncReturnVar, type := AnyTy }],
    preconditions := [],
    decreases := none,
    body := .Opaque [] (some bodyBlock) wildcardModifies
    -- This synthetic `__main__` wrapper (not the Python `__name__` dunder) is
    -- the program's entry point for concrete interpretation; mark it so the
    -- interpreter finds it via metadata instead of by name. See pyInterpret.
    isInterpretEntry := true
  }

  -- Generate $composite_to_string_<type> and $composite_to_string_any_<type>
  -- for each composite type. These take a composite, so heap parameterization
  -- will add a Heap parameter, ensuring the verifier does not assume referential
  -- transparency across heap mutations.
  for ct in compositeTypes do
    match ct with
    | .Alias _ => pure ()  -- aliases have no composite layout; skip
    | _ =>
    let selfParam : Parameter := { name := "self", type := mkHighTypeMd (.UserDefined ct.name.text) }
    procedures := procedures.push
      { name := { text := compositeToStringName ct.name.text }
        inputs := [selfParam]
        outputs := [{ name := "result", type := mkHighTypeMd .TString }]
        preconditions := []
        decreases := none
        body := .Opaque [] none wildcardModifies }
    procedures := procedures.push
      { name := { text := compositeToStringAnyName ct.name.text }
        inputs := [selfParam]
        outputs := [{ name := "result", type := AnyTy }]
        preconditions := []
        decreases := none
        body := .Opaque [] none wildcardModifies }

  -- Keep each value unconstrained while tracking Python's bound-name state separately.
  let staticFields : List Laurel.Field := moduleGlobalDecls.toList.flatMap fun (n, sr) =>
    let source := sourceRangeToSource filePath sr
    [{ name := { text := n, source := source }
       isMutable := true
       type := AnyTy
       initializer := some (mkStmtExprMd (.Hole false (some AnyTy))) },
     { name := { text := moduleGlobalBoundName n, source := source }
       isMutable := true
       type := mkHighTypeMd .TBool
       initializer := some (mkStmtExprMd (.LiteralBool false)) }]

  let program : Laurel.LaurelProgram := {
    staticProcedures := (procedures.push mainProc).toList
    staticFields := staticFields
    types := compositeTypes.toList
    constants := []
  }

  return (program, ctx)

end -- public section
end StrataPython.ToLaurel
