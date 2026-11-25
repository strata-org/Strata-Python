/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

import all    StrataDDM.Util.Fin
import        StrataPython.ReadPython
import        StrataPython.Specs.DDM
public import StrataPython.Specs.Decls
public import StrataPython.Specs.DeclsProps
public import StrataPython.Specs.Diagnostics
public import StrataPython.Specs.Decorators
import StrataPython.Specs.Native
import StrataPython.Specs.MessageKind
import StrataPython.Dyn.Scope
import        Strata.Util.DecideProp

namespace StrataPython.ModuleName

public def foldlDirs {α} (mod : ModuleName) (init : α) (f : α → String → α) : α :=
  mod.components.foldl (init := init) (stop := mod.components.size - 1) fun a c => f a c.val

def foldlMDirs {α m} [Monad m] (mod : ModuleName) (init : α) (f : α → String → m α) : m α := do
  mod.components.foldlM (init := init) (stop := mod.components.size - 1) fun a c => f a c.val

/--
Locate the Python source file for a module within `searchPath`.
Navigates subdirectories for intermediate components, then looks for
`{leaf}.py`. Falls back to `{leaf}/__init__.py` for packages.
Returns `(filePath, isInit)` where `isInit` indicates whether the resolved
file is a package `__init__.py`.
-/
public def findInPath (mod : ModuleName) (searchPath : System.FilePath)
    : EIO String (System.FilePath × Bool) := do
  let findComponent path comp := do
        let newPath := path / comp
        if !(← newPath.isDir) then
          throw s!"Directory {newPath} not found"
        return newPath
  let dir ← mod.foldlMDirs (init := searchPath) findComponent
  let file := dir / s!"{mod.back}.py"
  if let .ok md ← file.metadata |>.toBaseIO then
    if md.type != .file then
      throw s!"{file} is not a regular file."
    return (file, false)
  -- Fall back to __init__.py for packages (directories)
  let pkgDir := dir / mod.back
  let initFile := pkgDir / "__init__.py"
  if let .ok md ← initFile.metadata |>.toBaseIO then
    if md.type != .file then
      throw s!"{initFile} is not a regular file."
    return (initFile, true)
  -- Fail both
  throw s!"{file} not found (also no {initFile})."

/-- Generates the output filename for a module's spec file. -/
public def strataFileName (mod : ModuleName) : String := s!"{mod.back}.pyspec.st.ion"

/-- Resolve a module name to a PySpec Ion file path under `specDir`.
    Tries the canonical path first (`specDir/servicelib/Storage.pyspec.st.ion`),
    then falls back to `__init__` layout (`specDir/servicelib/__init__.pyspec.st.ion`)
    for package modules. Returns `none` if neither exists. -/
public def specIonPath (mod : ModuleName) (specDir : System.FilePath)
    : BaseIO (Option System.FilePath) := do
  let modPath := mod.foldlDirs (init := specDir) (· / ·)
  let canonical := modPath / mod.strataFileName
  if ← canonical.pathExists then return some canonical
  -- Fall back to __init__ layout for package modules
  let initPath := modPath / mod.back / "__init__.pyspec.st.ion"
  if ← initPath.pathExists then return some initPath
  return none


def mkIdent (mod : ModuleName) (name : String) : PythonIdent :=
  { pythonModule := mod, name }

end StrataPython.ModuleName

open Strata (decideProp)
open Strata.Pipeline
open StrataDDM (SourceRange eformat Ann)

namespace StrataPython.Specs

open PySpecMClass (specError specWarning runChecked runNoWarn)


/-- String identifier for event types. -/
public abbrev EventType := String

/-- Event type for module imports. -/
def importEvent : EventType := "import"

/--
Log message for event type if enabled in the given event set.
Output format: `[event]: message`
-/
public def baseLogEvent (events : Std.HashSet EventType)
    (event : EventType) (message : String) : BaseIO Unit := do
  if event ∈ events then
    let _ ← IO.eprintln s!"[{event}]: {message}" |>.toBaseIO
  pure ()

/--
Creates `PythonToStrataOptions` from an event set.

Enables `logPerf` when `"perf"` is present.
-/
def PythonToStrataOptions.ofEventSet (events : Std.HashSet EventType) : PythonToStrataOptions where
  logPerf := events.contains "perf"

inductive SpecValue
| boolConst (b : Bool)
| dictValue (a : Array (String × SpecValue))
| intConst (loc : SourceRange) (s : Int)
| metaType (name : MetadataType)
| noneConst
| stringConst (loc : SourceRange) (s : String)
| tuple (elts : Array SpecValue)
| typingOverload
| typingTypedDict
| typingRequired
| typingNotRequired
| typingUnpack
| reCompile
| requiredType (type : SpecType)
| notRequiredType (type : SpecType)
| typeValue (type : SpecType)
deriving Inhabited, Repr

structure TypeDecl where
  ident : PythonIdent
  value : SpecValue

/--
Map from Python identifiers to their type specifications.
-/
structure TypeSignature where
  rank : Std.HashMap ModuleName (Option (Std.HashMap String SpecValue))

namespace TypeSignature

def ofList (l : List TypeDecl) : TypeSignature where
  rank := l.foldl (init := {}) fun m d =>
    m.alter d.ident.pythonModule fun r =>
      match r with
      | .none => some <| some <| .ofList [(d.ident.name, d.value)]
      | .some none => .some none
      | .some (some m) => m |>.insert d.ident.name d.value

def insert (sig : TypeSignature) (name : ModuleName) (m : Option (Std.HashMap String SpecValue)) :=
  { sig with rank := sig.rank.insert name m }

end TypeSignature

/-- Create a type value for prelude types that have no source location. -/
def typeIdent (tp : PythonIdent) : SpecValue := .typeValue  (.ident default tp)

def preludeSig :=
  TypeSignature.ofList [
    .mk .builtinsBool (typeIdent .builtinsBool),
    .mk .builtinsBytearray (typeIdent .builtinsBytearray),
    .mk .builtinsBytes (typeIdent .builtinsBytes),
    .mk .builtinsComplex (typeIdent .builtinsComplex),
    .mk .builtinsDict (typeIdent .builtinsDict),
    .mk .builtinsFloat (typeIdent .builtinsFloat),
    .mk .builtinsInt (typeIdent .builtinsInt),
    .mk .builtinsStr (typeIdent .builtinsStr),
    .mk .noneType (typeIdent .noneType),

    .mk .typingAny (typeIdent .typingAny),
    .mk .typingBinaryIO (typeIdent .typingBinaryIO),
    .mk .typingDict (.metaType .typingDict),
    .mk .typingGenerator (.metaType .typingGenerator),
    .mk .typingList (.metaType .typingList),
    .mk .typingLiteral (.metaType .typingLiteral),
    .mk .typingMapping (.metaType .typingMapping),
    .mk .typingOverload .typingOverload,
    .mk .typingSequence (.metaType .typingSequence),
    .mk .typingTypedDict .typingTypedDict,
    .mk .typingUnion (.metaType .typingUnion),
    .mk .typingOptional (.metaType .typingOptional),
    .mk .typingRequired .typingRequired,
    .mk .typingNotRequired .typingNotRequired,
    .mk .typingUnpack .typingUnpack,
    .mk .reCompile .reCompile,
  ]

inductive ClassRef where
| unresolved (range : SourceRange)
| resolved

/-- Maps file paths to their FileMap for error location reporting. -/
public abbrev FileMaps := Std.HashMap System.FilePath Lean.FileMap

structure PySpecContext where
  /-- Events to log -/
  eventSet : Std.HashSet String
  /-- Top-level definitions to skip. -/
  skipNames : Std.HashSet PythonIdent := {}
  /-- Command to run for Python -/
  pythonCmd : String
  /-- The whole environment of each Python process, or none for the caller's environment. -/
  pythonEnv : Option (Array (String × Option String)) := none
  /-- Path to Python dialect. -/
  dialectFile : System.FilePath
  /-- Path of current Python file being read. -/
  pythonFile : System.FilePath
  /-- Path to write Strata files to. -/
  strataDir : System.FilePath
  /-- Root directory for module resolution. Stays constant across nested imports. -/
  baseSearchPath : System.FilePath
  /-- Package prefix for resolving relative imports.
      For `__init__.py` modules, this is the full module name.
      For regular modules, this is the parent (e.g., `boto3` for `boto3.client`).
      `none` for top-level modules with no package. -/
  currentModulePrefix : Option ModuleName
  /-- Ref to file map registry for source-location error reporting. -/
  fileMapsRef : IO.Ref FileMaps
  /-- Python module name for the current file (e.g., "boto3.dynamodb").
      Used as `pythonModule` for locally-defined classes. -/
  currentModule : ModuleName
  /-- Whether CPython evaluates the expression being read when it imports the model, as it does
      an assignment's value; PySpec reads an annotation as a stub type, without evaluating it. -/
  evaluated : Bool := false

/-- Resolve a module name to a file path, registering the file's FileMap
    for source-location error reporting.  Returns `(filePath, isInit)`
    where `isInit` indicates whether the file is a package `__init__.py`. -/
def PySpecContext.readModule (ctx : PySpecContext) (mod : ModuleName)
    : EIO String (System.FilePath × Bool) := do
  let (pythonPath, isInit) ← mod.findInPath ctx.baseSearchPath
  baseLogEvent ctx.eventSet "findFile"
    s!"Found {mod} as {pythonPath}"
  match ← IO.FS.readFile pythonPath |>.toBaseIO with
  | .ok contents =>
    let fm := Lean.FileMap.ofString contents
    ctx.fileMapsRef.modify fun m => m.insert pythonPath fm
    pure (pythonPath, isInit)
  | .error msg =>
    throw s!"Could not read file {pythonPath}: {msg}"

/-- The public names of CPython 3.12's `builtins`. `StdBasesTest` checks the list against
CPython. -/
public def builtinNames : Std.HashSet String := Std.HashSet.ofList
  ["ArithmeticError", "AssertionError", "AttributeError", "BaseException", "BaseExceptionGroup",
   "BlockingIOError", "BrokenPipeError", "BufferError", "BytesWarning", "ChildProcessError",
   "ConnectionAbortedError", "ConnectionError", "ConnectionRefusedError",
   "ConnectionResetError", "DeprecationWarning", "EOFError", "Ellipsis", "EncodingWarning",
   "EnvironmentError", "Exception", "ExceptionGroup", "False", "FileExistsError",
   "FileNotFoundError", "FloatingPointError", "FutureWarning", "GeneratorExit", "IOError",
   "ImportError", "ImportWarning", "IndentationError", "IndexError", "InterruptedError",
   "IsADirectoryError", "KeyError", "KeyboardInterrupt", "LookupError", "MemoryError",
   "ModuleNotFoundError", "NameError", "None", "NotADirectoryError", "NotImplemented",
   "NotImplementedError", "OSError", "OverflowError", "PendingDeprecationWarning",
   "PermissionError", "ProcessLookupError", "RecursionError", "ReferenceError",
   "ResourceWarning", "RuntimeError", "RuntimeWarning", "StopAsyncIteration", "StopIteration",
   "SyntaxError", "SyntaxWarning", "SystemError", "SystemExit", "TabError", "TimeoutError",
   "True", "TypeError", "UnboundLocalError", "UnicodeDecodeError", "UnicodeEncodeError",
   "UnicodeError", "UnicodeTranslateError", "UnicodeWarning", "UserWarning", "ValueError",
   "Warning", "ZeroDivisionError", "abs", "aiter", "all", "anext", "any", "ascii", "bin",
   "bool", "breakpoint", "bytearray", "bytes", "callable", "chr", "classmethod", "compile",
   "complex", "copyright", "credits", "delattr", "dict", "dir", "divmod", "enumerate", "eval",
   "exec", "exit", "filter", "float", "format", "frozenset", "getattr", "globals", "hasattr",
   "hash", "help", "hex", "id", "input", "int", "isinstance", "issubclass", "iter", "len",
   "license", "list", "locals", "map", "max", "memoryview", "min", "next", "object", "oct",
   "open", "ord", "pow", "print", "property", "quit", "range", "repr", "reversed", "round",
   "set", "setattr", "slice", "sorted", "staticmethod", "str", "sum", "super", "tuple", "type",
   "vars", "zip"]

/-- Whether CPython 3.12 imports the file `file` as the module `name`: a source, a compiled
file or an extension module, whose suffix `importlib.machinery.all_suffixes()` gives. -/
def isModuleFile (name file : String) : Bool :=
  file == name ++ ".py" || file == name ++ ".pyc" ||
    (file.startsWith (name ++ ".") && file.endsWith ".so")

/-- The file of the search path that CPython imports in place of the standard module `mod`:
a module or a package `__init__` of `mod`, or of its top-level package. -/
def shadowingFile? (ctx : PySpecContext) (mod : ModuleName) : BaseIO (Option System.FilePath) := do
  let top : ModuleName := ⟨#[mod.components[0]'mod.components_size_pos], by simp⟩
  for m in #[top, mod] do
    let dir := m.foldlDirs (init := ctx.baseSearchPath) (· / ·)
    for (d, name) in [(dir, m.back), (dir / m.back, "__init__")] do
      if let .ok entries ← d.readDir.toBaseIO then
        for e in entries do
          if isModuleFile name e.fileName then return some e.path
  return none

def preludeAtoms : List (String × PythonIdent) := [
  ("bool", .builtinsBool),
  ("bytearray", .builtinsBytearray),
  ("bytes", .builtinsBytes),
  ("complex", .builtinsComplex),
  ("dict", .builtinsDict),
  ("float", .builtinsFloat),
  ("int", .builtinsInt),
  ("str", .builtinsStr),
]

structure PySpecState where
  typeSigs : TypeSignature := preludeSig
  errors : Array PipelineMessage
  warnings : Array PipelineMessage
  /--
  This maps global identifiers to their value.
  -/
  nameMap : Std.HashMap String SpecValue :=
    preludeAtoms.foldl (init := {}) fun m (nm, pyIdent) =>
      m.insert nm (.typeValue (.ident default pyIdent))
  typeReferences : Std.HashMap String ClassRef := {}
  /-- The names that `import typing` binds: `typing`, or its alias. -/
  typingModules : Std.HashSet String := {}
  /--
  Signatures being generated (declarations, functions, classes, etc).
  -/
  elements : Array Signature := #[]
  /-- The names that the module's top-level statements bind, wherever they are and whether or
      not they give a signature, except `compile` when only `from re import compile` binds it.
      A clause that calls a builtin of such a name means something else in CPython. -/
  moduleBound : Std.HashSet String := {}

abbrev PySpecM := ReaderT PySpecContext (StateT PySpecState BaseIO)

def logEvent (event : EventType) (message : String) : PySpecM Unit := do
  baseLogEvent (←read).eventSet event message

/-- Check whether a decorator list contains `@overload`. -/
private def hasOverloadDecorator
    (decorators : Array (expr StrataDDM.SourceRange)) : Bool :=
  decorators.any fun d =>
    match d with
    | .Name _ ⟨_, "overload"⟩ _ => true
    | _ => false

/-- Should we skip the given top-level name? -/
def shouldSkip (name : String) : PySpecM Bool := do
  let ctx ← read
  let nameIdent := ctx.currentModule.mkIdent name
  return nameIdent ∈ ctx.skipNames

private def pySpecParsingPhase : Phase := Phase.base "pySpecParsing"

def specErrorAt (file : System.FilePath) (loc : SourceRange) (message : String) : PySpecM Unit := do
  let e : PipelineMessage := { phase := pySpecParsingPhase, message := { fileRange := { file := .file file.toString, range := loc }, message, kind := .pySpecParsingError } }
  modify fun s => { s with errors := s.errors.push e }

instance : PySpecMClass PySpecM where
  specError loc message := do
    specErrorAt (←read).pythonFile loc message
  specWarning loc message := do
    let file := (←read).pythonFile
    let w : PipelineMessage := { phase := pySpecParsingPhase, message := { fileRange := { file := .file file.toString, range := loc }, message, kind := .pySpecParsingWarning } }
    modify fun s => { s with warnings := s.warnings.push w }
  runChecked act := do
    let cnt := (←get).errors.size
    let r ← act
    let new_cnt := (←get).errors.size
    return (cnt = new_cnt, r)
  runNoWarn act := do
    let s := ←get
    let errCnt := s.errors.size
    let warnCnt := s.warnings.size
    let r ← act
    let s' := ←get
    return (errCnt = s'.errors.size ∧ warnCnt = s'.warnings.size, r)

def getNameValue? (id : String) : PySpecM (Option SpecValue) :=
  return (←get).nameMap[id]?

def setNameValue (id : String) (v : SpecValue) : PySpecM Unit :=
  modify $ fun s => { s with nameMap := s.nameMap.insert id v }

def recordTypeDef (loc : SourceRange) (cl : String) : PySpecM Unit := do
  match (←get).typeReferences[cl]? with
  | some .resolved =>
    specError loc s!"Class {cl} already defined."
  | _ =>
    modify fun s => { s with
      typeReferences := s.typeReferences.insert cl .resolved
    }

def recordTypeRef (loc : SourceRange) (cl : String) : PySpecM Unit := do
  modify fun s => { s with
    typeReferences := s.typeReferences.insertIfNew cl (.unresolved loc)
  }

def pushSignature (sig : Signature) : PySpecM Unit :=
  modify fun s => { s with elements := s.elements.push sig }

def pushSignatures (sigs : Array Signature) : PySpecM Unit :=
  modify fun s => { s with elements := s.elements ++ sigs }

/--
Type for converting AST expressions to PySpec types
-/
structure TypeTranslator where
  callback : SourceRange -> SpecValue -> PySpecM SpecType

def checkEq {α : Type} (loc : SourceRange) (name : String) (as : Array α) (n : Nat) :
    PySpecM (Option (PULift.{1, 0} (as.size = n))) :=
  match decideProp (as.size = n) with
  | .isTrue p =>
    pure (some ⟨p⟩)
  | .isFalse _ => do
    specError loc s!"{name} expects {n} arguments."
    pure none

def valueAsType (loc : SourceRange) (v : SpecValue) : PySpecM SpecType := do
  match v with
  | .typeValue itp =>
    pure itp
  | .noneConst =>
    return .noneType loc
  | .requiredType _ | .notRequiredType _ =>
    -- PEP 655 forbids such a wrapper inside another type, and CPython 3.12 reads it unevenly:
    -- `Union[NotRequired[int], NotRequired[int]]` collapses to `NotRequired[int]`, so its member
    -- is not required.
    specError loc "Required[...] and NotRequired[...] may only be the whole type of a TypedDict member"
    return default
  | .stringConst loc val =>
    -- Check if this is a known built-in type first
    match ← getNameValue? val with
    | some (.typeValue tp) =>
      return tp
    | _ =>
      recordTypeRef loc val
      let pyIdent := (← read).currentModule.mkIdent val
      return .ident loc pyIdent
  | _ =>
    specError loc s!"Expected type instead of {repr v}."
    return default

def fixedTranslator (t : PythonIdent) (arity : Nat) : TypeTranslator where
  callback := fun loc arg => do
    if arity = 1 then
      let tp ← valueAsType loc arg
      return .ident loc t #[tp]
    else
      let .tuple args := arg
        | specError loc s!"Expected multiple args instead of {repr arg}."; return default
      let some ⟨_⟩ ← checkEq loc (toString t) args arity
          | return default
      let args ← args.mapM (valueAsType loc)
      return .ident loc t args

def unionTranslator : TypeTranslator where
  callback := fun loc arg => do
    let .tuple args := arg
      | specError loc s!"Union expects tuple"; return default
    let .isTrue argsP := decideProp (args.size > 0)
      | specError loc s!"Union expects at least one argument."; return default
    let tp ← valueAsType loc args[0]
    args.foldlM (start := 1) (init := tp) fun tp v => do
      return SpecType.union loc tp (← valueAsType loc v)

/-- `Optional[T]`, which is `Union[T, None]`. -/
def optionalTranslator : TypeTranslator where
  callback := fun loc arg => do
    if let .tuple _ := arg then
      specError loc s!"Optional expects one argument."; return default
    return SpecType.union loc (← valueAsType loc arg) (.noneType loc)

def literalTranslator : TypeTranslator where
  callback := fun loc arg => do
    let args :=
      match arg with
      | .tuple args => args
      |  arg => #[arg]
    let .isTrue _ := decideProp (args.size > 0)
      | specError loc s!"Union expects at least one argument."; return default
    let trans (v : SpecValue) : PySpecM SpecType := do
          match v with
          | .intConst _ n =>
            pure <| .intLiteral loc n
          | .stringConst _ s =>
            pure <| .stringLiteral loc s
          | _ =>
            specError loc s!"Unsupported literal value {repr v}."
            pure default
    return .unionArray loc (← args.mapM trans)

def metadataProcessor : MetadataType → TypeTranslator
| .typingDict => fixedTranslator .typingDict 2
| .typingGenerator => fixedTranslator .typingGenerator 3
| .typingList => fixedTranslator .typingList 1
| .typingLiteral => literalTranslator
| .typingMapping => fixedTranslator .typingMapping 2
| .typingSequence => fixedTranslator .typingSequence 1
| .typingUnion => unionTranslator
| .typingOptional => optionalTranslator

def translateCall (loc : SourceRange) (func : SpecValue)
    (args : Array SpecValue) (kwargs : Array (Option String × SpecValue))
    : PySpecM SpecValue := do
  match func with
  | .typingTypedDict =>
    let .isTrue argsSizep := decideProp (args.size = 2)
      | specError loc "TypedDict expects two arguments"; return default
    let .stringConst _ name := args[0]
      | specError loc "TypedDict expects string constant"; return default
    let .dictValue fieldsPairs := args[1]
      | specError loc "TypedDict expects dictionary fields"; return default
    let fields := fieldsPairs |>.map (·.fst)
    -- CPython keeps only the last value of a key that the dict gives twice. PySpec rejects the dict
    -- instead of reading both values.
    let mut keys : Std.HashSet String := {}
    for k in fields do
      if keys.contains k then
        specError loc s!"TypedDict '{name}' gives the key '{k}' twice"
        return default
      keys := keys.insert k
    -- A bare member is required when `total` is, which is `True` by default.
    let mut total := true
    if h : kwargs.size > 0 then
      let .isTrue _ := decideProp (kwargs.size = 1)
        | specError loc "TypedDict expects 0 or 1 keywords"; return default
      let (some "total", totalValue) := kwargs[0]
        | specError loc "TypedDict expects total"; return default
      let .boolConst t := totalValue
        | specError loc "TypedDict expects total bool"; return default
      total := t
    -- A member written `Required[T]` is required, one written `NotRequired[T]` is not, and any
    -- other member is required when `total` is, as CPython 3.12's `__required_keys__` says.
    let mut fieldTypes : Array SpecType := #[]
    let mut fieldRequired : Array Bool := #[]
    for (_, v) in fieldsPairs do
      match v with
      | .requiredType tp =>
        fieldTypes := fieldTypes.push tp
        fieldRequired := fieldRequired.push true
      | .notRequiredType tp =>
        fieldTypes := fieldTypes.push tp
        fieldRequired := fieldRequired.push false
      | _ =>
        fieldTypes := fieldTypes.push (← valueAsType loc v)
        fieldRequired := fieldRequired.push total
    return .typeValue <| .typedDict loc fields fieldTypes fieldRequired
  | _ =>
    specError loc s!"Unknown call {repr func}."
    return default

def translateConstant (loc : SourceRange) (value : constant SourceRange) : PySpecM SpecValue := do
  match value with
  | .ConFalse .. =>
    return .boolConst false
  | .ConTrue .. =>
    return .boolConst true
  | .ConNone _ =>
    return .noneConst
  | .ConPos _ ⟨_, n⟩ =>
    return .intConst loc (Int.ofNat n)
  | .ConNeg _ ⟨_, n⟩ =>
    return .intConst loc (Int.negOfNat n)
  | .ConString _ ⟨_, name⟩ =>
    return .stringConst loc name
  | _ =>
    specError loc s!"Could not interpret constant {value}"
    return default

def translateSubscript (paramLoc : SourceRange) (paramType : String)
      (sargs  : SpecValue) : PySpecM SpecValue := do
  match ← getNameValue? paramType with
  | none =>
    specError paramLoc s!"Unknown parameterized type {paramType}."
    return default
  | some (.typeValue tpp) =>
    let some tpId := tpp.asIdent
      | specError paramLoc s!"Expected type name"
        return default
    if tpId == .builtinsDict then
        .typeValue <$> (fixedTranslator .typingDict 2 |>.callback paramLoc sargs)
    else
      specError paramLoc s!"Unsupported type {repr tpId}"
      return default
  | some (.metaType tpId) =>
    let t := metadataProcessor tpId
    .typeValue <$> t.callback paramLoc sargs
  | some .typingRequired =>
    .requiredType <$> valueAsType paramLoc sargs
  | some .typingNotRequired =>
    .notRequiredType <$> valueAsType paramLoc sargs
  | some .typingUnpack =>
    .typeValue <$> valueAsType paramLoc sargs
  | some _ =>
    specError paramLoc s!"Expected {paramType} to be a type."
    return default

def translateDictKey (loc : SourceRange) (mk : opt_expr SourceRange) : PySpecM String := do
  let .some_expr _ k := mk
    | specError loc s!"Dict key missing"; return default
  match k with
  | .Constant _ (.ConString _ ⟨_, key⟩) _ =>
    pure key
  | _ =>
    specError loc s!"Dict key value mismatch"
    return default

mutual

def pyKeywordValue (k : keyword SourceRange) : PySpecM (Option String × SpecValue) := do
  let arg : Option String :=
        match k.arg with
        | ⟨_, none⟩ => none
        | ⟨_, some ⟨_, e⟩⟩ => some e
  pure (arg, ← pySpecValue k.value)
termination_by 2 * sizeOf k
decreasing_by
  cases k
  simp +arith [keyword.value]

def pySpecValue (expr : expr SourceRange) : PySpecM SpecValue := do
  match h : expr with
  | .BinOp loc x op y => do
    match op with
    | .BitOr _ =>
      let (okx, vx) ← runChecked <| pySpecValue x
      let (oky, vy) ← runChecked <| pySpecValue y
      -- CPython can't evaluate `|` of a string, such as `"Foo" | int`, or of two `None`s.
      if (← read).evaluated && (vx matches .stringConst .. || vy matches .stringConst ..
          || (vx matches .noneConst && vy matches .noneConst)) then
        specError loc "this | raises a TypeError when CPython evaluates it"
        return default
      let tx ← if okx then valueAsType x.ann vx else pure default
      let ty ← if oky then valueAsType y.ann vy else pure default
      return .typeValue <| .union loc tx ty
    | _ =>
      specError loc s!"Unsupported binary operator {repr op}"
      return default
  | .Call loc pyFunc ⟨_, pyArgs⟩ ⟨_, pyKeywords⟩ =>
    let (success, (func, args, kwargs)) ← runChecked <| do
      let func ← pySpecValue pyFunc
      let args ← pyArgs.attach.mapM fun ⟨e, em⟩ => pySpecValue e
      let kwargs ← pyKeywords.attach.mapM fun ⟨k, km⟩ => pyKeywordValue k
      return (func, args, kwargs)
    if success then
      translateCall loc func args kwargs
    else
      return default
  -- `kind` is the string prefix `u`, which changes nothing in Python 3.
  | .Constant constLoc value _ =>
    translateConstant constLoc value
  | .Dict loc ⟨_, keys⟩ ⟨_, values⟩ =>
    let .isTrue size_eq := decideProp (keys.size = values.size)
      | specError loc s!"Dict key value mismatch"; return default
    let  m : Array (String × SpecValue) ← Array.ofFnM fun (⟨i, _⟩ : Fin keys.size) => do
      let key ← translateDictKey loc keys[i]
      let v ← pySpecValue values[i]
      pure ⟨key, v⟩
    return .dictValue m
  | .Name _ ⟨_, ident⟩ (.Load _) =>
    let some v := ←getNameValue? ident
      | specError expr.ann s!"Unknown identifier {ident}."; return default
    pure v
  | .Attribute _ (.Name _ ⟨_, modName⟩ (.Load _)) ⟨_, attrName⟩ (.Load _) =>
    let qualName := s!"{modName}.{attrName}"
    let some v := ←getNameValue? qualName
      | specError expr.ann s!"Unknown identifier {qualName}."; return default
    pure v
  | .Subscript _ (.Name paramLoc ⟨_, paramType⟩ (.Load _)) subscriptArgs _ =>
    let (success, sargs) ← runChecked <| pySpecValue subscriptArgs
    if success then
      translateSubscript paramLoc paramType sargs
    else
      pure default
  | .Subscript _ (.Attribute paramLoc (.Name _ ⟨_, modName⟩ (.Load _)) ⟨_, attrName⟩ (.Load _))
      subscriptArgs _ =>
    -- `typing.Optional[int]` reads as `Optional[int]`, through the qualified name that
    -- `import typing` binds. The typing rebinding check makes that name keep its meaning.
    unless (← get).typingModules.contains modName do
      specError expr.ann s!"Could not interpret {expr}"; return default
    let (success, sargs) ← runChecked <| pySpecValue subscriptArgs
    if success then
      translateSubscript paramLoc s!"{modName}.{attrName}" sargs
    else
      pure default
  | .Tuple ann ⟨_, pyElts⟩ _ctx =>
    let elts ← pyElts.attach.mapM fun ⟨e, em⟩ => pySpecValue e
    return .tuple elts
  | _ =>
    specError expr.ann s!"Could not interpret {expr}"
    return default
termination_by 2 * sizeOf expr
decreasing_by
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic
  · decreasing_tactic

end

def pySpecType (e : expr SourceRange) : PySpecM SpecType := do
  let (success, v) ← runChecked <| pySpecValue e
  if success then
    valueAsType e.ann v
  else
    return default

-- Check expression is compatible with value
def pyDefaultValue (val : expr SourceRange) (_tp : SpecType) : PySpecM Unit := do
  match val with
  | .Constant _ c _ =>
    match c with
    | .ConNone _ =>
      pure ()
    | _ =>
      specError val.ann s!"Unexpected value {toString val}"
  | _ =>
    specError val.ann s!"Unexpected value {toString val}"

def pySpecArg (usedNames : Std.HashSet String)
              (selfType : Option String)
              (arg : arg StrataDDM.SourceRange)
              (de : Option (expr SourceRange)) : PySpecM Arg := do
  let .mk_arg loc ⟨_, name⟩ ⟨typeLoc, type⟩ ⟨_, comment⟩ := arg
  if name ∈ usedNames then
    specError loc s!"Argument {name} already declared."
  if loc.isNone then
    specError loc s!"internal: argument {name} has no source location"
  if !typeLoc.isNone then
    specError loc s!"internal: the annotation of argument {name} has a source location"
  let tp ←
    match selfType with
    | none =>
      match type with
      | none =>
        specError loc s!"Missing argument to {name}"
        pure default
      | some tp => pySpecType tp
    | some cl =>
      if type.isSome then
        specError loc s!"Unexpected argument to {name}"
      pure <| .ident loc ((← read).currentModule.mkIdent cl) #[]
  if comment.isSome then
    specError loc s!"{name}: type comments are not supported"
  let argDefault ←
    match de with
    | none => pure none
    | some d =>
      pyDefaultValue d tp
      pure (some .none)
  return {
    name := name
    type := tp
    default := argDefault
  }

/-- Semantic role of an expression translated by `transExpr`. The role controls
    constructs whose meaning depends on evaluation state without coupling the
    expression grammar to individual decorators. -/
inductive SpecExprRole where
  | preState
  | postState
  | frame
  | invariant
  | initializer
deriving BEq

def SpecExprRole.allowsFieldAccess : SpecExprRole → Bool
  | .postState | .frame | .invariant | .initializer => true
  | .preState => false

def SpecExprRole.allowsOld : SpecExprRole → Bool
  | .postState => true
  | _ => false

def SpecExprRole.description : SpecExprRole → String
  | .preState => "pre-state predicates"
  | .postState => "post-state predicates"
  | .frame => "frame targets"
  | .invariant => "invariants"
  | .initializer => "initializers"

/-- Names bound by an assignment target, including nested patterns. -/
partial def collectBoundNames (t : expr StrataDDM.SourceRange)
    (acc : Std.HashSet String) : Std.HashSet String :=
  match t with
  | .Name _ ⟨_, n⟩ _ => acc.insert n
  | .Tuple _ ⟨_, elts⟩ _ | .List _ ⟨_, elts⟩ _ =>
    elts.foldl (init := acc) fun a e => collectBoundNames e a
  | .Starred _ inner _ => collectBoundNames inner acc
  | _ => acc

/-- Names bound in the enclosing scope by walrus targets (PEP 572);
    lambda bodies are not descended. -/
partial def collectWalrusNames (e : expr StrataDDM.SourceRange)
    (acc : Std.HashSet String) : Std.HashSet String :=
  let comps (gens : Array (comprehension StrataDDM.SourceRange))
      (acc : Std.HashSet String) : Std.HashSet String :=
    gens.foldl (init := acc) fun a g =>
      match g with
      | .mk_comprehension _ _ iter ⟨_, ifs⟩ _ =>
        ifs.foldl (init := collectWalrusNames iter a) fun a e => collectWalrusNames e a
  match e with
  | .NamedExpr _ target value =>
    collectWalrusNames value (collectBoundNames target acc)
  | .Lambda .. | .Name .. | .Constant .. => acc
  | .BinOp _ l _ r => collectWalrusNames r (collectWalrusNames l acc)
  | .BoolOp _ _ ⟨_, values⟩ =>
    values.foldl (init := acc) fun a e => collectWalrusNames e a
  | .UnaryOp _ _ operand => collectWalrusNames operand acc
  | .IfExp _ test body orelse =>
    collectWalrusNames orelse (collectWalrusNames body (collectWalrusNames test acc))
  | .Compare _ left _ ⟨_, comparators⟩ =>
    comparators.foldl (init := collectWalrusNames left acc) fun a e => collectWalrusNames e a
  | .Call _ func ⟨_, args⟩ ⟨_, kwargs⟩ =>
    let a := collectWalrusNames func acc
    let a := args.foldl (init := a) fun a e => collectWalrusNames e a
    kwargs.foldl (init := a) fun a kw => collectWalrusNames kw.value a
  | .Dict _ ⟨_, keys⟩ ⟨_, values⟩ =>
    let a := keys.foldl (init := acc) fun a k =>
      match k with
      | .some_expr _ e => collectWalrusNames e a
      | .missing_expr _ => a
    values.foldl (init := a) fun a e => collectWalrusNames e a
  | .Set _ ⟨_, elts⟩ | .Tuple _ ⟨_, elts⟩ _ | .List _ ⟨_, elts⟩ _ =>
    elts.foldl (init := acc) fun a e => collectWalrusNames e a
  | .ListComp _ elt ⟨_, gens⟩ | .SetComp _ elt ⟨_, gens⟩ | .GeneratorExp _ elt ⟨_, gens⟩ =>
    comps gens (collectWalrusNames elt acc)
  | .DictComp _ key value ⟨_, gens⟩ =>
    comps gens (collectWalrusNames value (collectWalrusNames key acc))
  | .Await _ inner | .YieldFrom _ inner => collectWalrusNames inner acc
  | .Yield _ ⟨_, value⟩ =>
    value.elim acc (collectWalrusNames · acc)
  | .FormattedValue _ value _ ⟨_, fmtSpec⟩ =>
    let a := collectWalrusNames value acc
    fmtSpec.elim a (collectWalrusNames · a)
  | .Interpolation _ value _ _ ⟨_, fmtSpec⟩ =>
    let a := collectWalrusNames value acc
    fmtSpec.elim a (collectWalrusNames · a)
  | .JoinedStr _ ⟨_, values⟩ | .TemplateStr _ ⟨_, values⟩ =>
    values.foldl (init := acc) fun a e => collectWalrusNames e a
  | .Subscript _ obj slice _ =>
    collectWalrusNames slice (collectWalrusNames obj acc)
  | .Attribute _ obj _ _ => collectWalrusNames obj acc
  | .Starred _ inner _ => collectWalrusNames inner acc
  | .Slice _ ⟨_, lower⟩ ⟨_, upper⟩ ⟨_, step⟩ =>
    let a := lower.elim acc (collectWalrusNames · acc)
    let a := upper.elim a (collectWalrusNames · a)
    step.elim a (collectWalrusNames · a)

/-- The names that the expression `e` reads, outside lambda bodies, as the parser gives them. -/
partial def collectNames (e : expr StrataDDM.SourceRange)
    (acc : Std.HashSet String) : Std.HashSet String :=
  let comps (gens : Array (comprehension StrataDDM.SourceRange))
      (acc : Std.HashSet String) : Std.HashSet String :=
    gens.foldl (init := acc) fun a g =>
      match g with
      | .mk_comprehension _ _ iter ⟨_, ifs⟩ _ =>
        ifs.foldl (init := collectNames iter a) fun a e => collectNames e a
  match e with
  | .NamedExpr _ target value =>
    collectNames value (collectBoundNames target acc)
  | .Name _ ⟨_, name⟩ _ => acc.insert name
  | .Lambda .. | .Constant .. => acc
  | .BinOp _ l _ r => collectNames r (collectNames l acc)
  | .BoolOp _ _ ⟨_, values⟩ =>
    values.foldl (init := acc) fun a e => collectNames e a
  | .UnaryOp _ _ operand => collectNames operand acc
  | .IfExp _ test body orelse =>
    collectNames orelse (collectNames body (collectNames test acc))
  | .Compare _ left _ ⟨_, comparators⟩ =>
    comparators.foldl (init := collectNames left acc) fun a e => collectNames e a
  | .Call _ func ⟨_, args⟩ ⟨_, kwargs⟩ =>
    let a := collectNames func acc
    let a := args.foldl (init := a) fun a e => collectNames e a
    kwargs.foldl (init := a) fun a kw => collectNames kw.value a
  | .Dict _ ⟨_, keys⟩ ⟨_, values⟩ =>
    let a := keys.foldl (init := acc) fun a k =>
      match k with
      | .some_expr _ e => collectNames e a
      | .missing_expr _ => a
    values.foldl (init := a) fun a e => collectNames e a
  | .Set _ ⟨_, elts⟩ | .Tuple _ ⟨_, elts⟩ _ | .List _ ⟨_, elts⟩ _ =>
    elts.foldl (init := acc) fun a e => collectNames e a
  | .ListComp _ elt ⟨_, gens⟩ | .SetComp _ elt ⟨_, gens⟩ | .GeneratorExp _ elt ⟨_, gens⟩ =>
    comps gens (collectNames elt acc)
  | .DictComp _ key value ⟨_, gens⟩ =>
    comps gens (collectNames value (collectNames key acc))
  | .Await _ inner | .YieldFrom _ inner => collectNames inner acc
  | .Yield _ ⟨_, value⟩ =>
    value.elim acc (collectNames · acc)
  | .FormattedValue _ value _ ⟨_, fmtSpec⟩ =>
    let a := collectNames value acc
    fmtSpec.elim a (collectNames · a)
  | .Interpolation _ value _ _ ⟨_, fmtSpec⟩ =>
    let a := collectNames value acc
    fmtSpec.elim a (collectNames · a)
  | .JoinedStr _ ⟨_, values⟩ | .TemplateStr _ ⟨_, values⟩ =>
    values.foldl (init := acc) fun a e => collectNames e a
  | .Subscript _ obj slice _ =>
    collectNames slice (collectNames obj acc)
  | .Attribute _ obj _ _ => collectNames obj acc
  | .Starred _ inner _ => collectNames inner acc
  | .Slice _ ⟨_, lower⟩ ⟨_, upper⟩ ⟨_, step⟩ =>
    let a := lower.elim acc (collectNames · acc)
    let a := upper.elim a (collectNames · a)
    step.elim a (collectNames · a)


/-- The identifiers in the string constants of the annotation `e`, as the forward reference
`"A"` names `A`. -/
partial def stringAnnotationNames (e : expr StrataDDM.SourceRange)
    (acc : Std.HashSet String) : Std.HashSet String :=
  match e with
  | .Constant _ (.ConString _ ⟨_, str⟩) _ =>
    let isIdent (c : Char) := c.isAlphanum || c == '_' || c.toNat > 127
    let add (a : Std.HashSet String) (w : List Char) : Std.HashSet String :=
      match w.reverse with
      | [] => a
      | c :: _ => if c.isDigit then a else a.insert (String.ofList w.reverse)
    let (a, w) := str.toList.foldl (init := (acc, ([] : List Char))) fun (a, w) c =>
      if isIdent c then (a, c :: w) else (add a w, [])
    add a w
  -- The values of `Literal[...]` are strings, not forward references.
  | .Subscript _ (.Name _ ⟨_, "Literal"⟩ _) _ _ | .Subscript _ (.Attribute _ _ ⟨_, "Literal"⟩ _) _ _ =>
    acc
  | .Subscript _ obj slice _ => stringAnnotationNames slice (stringAnnotationNames obj acc)
  | .BinOp _ l _ r => stringAnnotationNames r (stringAnnotationNames l acc)
  | .Tuple _ ⟨_, elts⟩ _ | .List _ ⟨_, elts⟩ _ =>
    elts.foldl (init := acc) fun a e => stringAnnotationNames e a
  | _ => acc

structure SpecAssertionContext where
  filePath : System.FilePath
  kwargs : Option (String × SpecType) := none
  /-- Local variable type bindings (e.g., quantifier iteration variables). -/
  localTypes : Std.HashMap String SpecType := {}
  /-- Names currently shadowed by quantifier binders. -/
  quantifierBindings : Std.HashSet String := {}
  /-- A method receiver removed from generated Laurel procedure inputs. -/
  unloweredReceiver : Option String := none
  role : SpecExprRole := .preState
  /-- The text of the file being read, from which source ranges are cut. -/
  fileText : String := ""
  /-- Whether each assert met here is also recorded as dropped, as inside an `if` whose
      condition doesn't translate. -/
  dropAsserts : Bool := false
  /-- Whether the statements are read in a scratch state, only to find out what they taint and
      rebind. -/
  scratch : Bool := false
  /-- Whether the module binds `compile` to `re.compile`, and only to it. -/
  compileIsRe : Bool := false
  /-- The names that the module's top-level statements bind, as `moduleBound` of
      `PySpecState` gives them. -/
  moduleBound : Std.HashSet String := {}

private def SpecAssertionContext.bindQuantifier
    (ctx : SpecAssertionContext) (name : String) (tp : SpecType) : SpecAssertionContext :=
  { ctx with
    localTypes := ctx.localTypes.insert name tp
    quantifierBindings := ctx.quantifierBindings.insert name }

/-- State for `SpecAssertionM`. -/
structure SpecAssertionState where
  assertions : Array Assertion := #[]
  postconditions : Array SpecExpr := #[]
  /-- Postconditions from `@admit`, translated to `SpecExpr`. -/
  admittedPostconditions : Array SpecExpr := #[]
  /-- Postconditions from `@admit_raise`, translated to `SpecExpr`. -/
  raisedPostconditions : Array SpecExpr := #[]
  /-- Frame targets from `@modifies`, translated to `SpecExpr`. -/
  modifies : Array SpecExpr := #[]
  /-- Spec-only ghost variables from `@ghost`, with their (optional) initializer
      expressions translated to `SpecExpr`. -/
  ghosts : Array Ghost := #[]
  /-- The clauses dropped so far, in source order. -/
  dropped : Array DroppedClause := #[]
  /-- Class invariants, top to bottom. -/
  invariants : Array ClassInvariant := #[]
  /-- The loop targets bound so far: a `for` target outlives its loop. -/
  rebound : Std.HashSet String := {}
  /-- Whether a statement that PySpec skipped can have changed what a later assert means: an
      assignment, an expression other than a constant, or an `if` condition that doesn't
      translate (a walrus never translates). Then every later assert of the function is recorded, in source order,
      outside the enclosing block too. -/
  tainted : Bool := false
  /-- Whether the expression just read calls a builtin that PySpec interprets, such as `len`,
      in a way that means something else in CPython: with keyword arguments, or through a
      parameter or binder of the same name. -/
  unfaithful : Bool := false
  errors : Array PipelineMessage := #[]
  warnings : Array PipelineMessage := #[]

/-- Monad for extracting pre and post conditions from methods. -/
abbrev SpecAssertionM := ReaderT SpecAssertionContext (StateM SpecAssertionState)

instance : PySpecMClass SpecAssertionM where
  specError loc message := do
    let file := (←read) |>.filePath
    let e : PipelineMessage := { phase := pySpecParsingPhase, message := { fileRange := { file := .file file.toString, range := loc }, message, kind := .pySpecParsingError } }
    modify fun s => { s with errors := s.errors.push e }
  specWarning loc message := do
    let file := (←read) |>.filePath
    let w : PipelineMessage := { phase := pySpecParsingPhase, message := { fileRange := { file := .file file.toString, range := loc }, message, kind := .pySpecParsingWarning } }
    modify fun s => { s with warnings := s.warnings.push w }
  runChecked act := do
    let cnt := (←get).errors.size
    let r ← act
    let new_cnt := (←get).errors.size
    return (cnt = new_cnt, r)
  runNoWarn act := do
    let s := ←get
    let errCnt := s.errors.size
    let warnCnt := s.warnings.size
    let r ← act
    let s' := ←get
    return (errCnt = s'.errors.size ∧ warnCnt = s'.warnings.size, r)

/-- Match a subscript expression `param["field"]` against the kwargs parameter
    name from context, returning `(paramName, fieldName, kwType)` on success. -/
def extractKwargsField (ctx : SpecAssertionContext) (e : expr SourceRange)
    : Option (String × String × SpecType) := do
  match e with
  | .Subscript _ (.Name _ ⟨_, paramName⟩ (.Load _)) (.Constant _ (.ConString _ ⟨_, fieldName⟩) _) (.Load _) =>
    let (kwName, kwTp) ← ctx.kwargs
    if kwName == paramName then
      some (paramName, fieldName, kwTp)
    else
      none
  | _ =>
    none

/-- Run an action that may produce assertions, then wrap each new assertion's
    formula with `implies cond ...` (or `implies (not cond) ...` for else branches). -/
def assumeCondition (cond : SpecExpr) (loc : SourceRange) (act : SpecAssertionM Unit)
    : SpecAssertionM Unit := do
  let prevAssertions := (←get).assertions
  modify fun s => { s with assertions := #[] }
  act
  let newAssertions := (←get).assertions
  let wrapped := newAssertions.map fun a =>
    { a with formula := .implies cond a.formula loc }
  modify fun s => { s with assertions := prevAssertions ++ wrapped }

/-- Build an ordered comparison (`>=`/`<=`) dispatching to the float or int
    constructor based on the operand types.

    `subjType` is the left operand's (subject's) type and `boundType` the right
    operand's (bound's). The comparison is float when *either* side is float (an
    int literal on the other side is coerced to a float literal), and int when
    *either* side is int (covering an `Any`-typed subject compared to an int
    literal bound). When *neither* side is numeric the comparison is not a
    numeric ordering, so it returns `none` and the caller reports an unsupported
    comparison rather than silently emitting an int comparison. -/
private def makeComparison
    (floatCtor intCtor : SpecExpr → SpecExpr → SpecExpr)
    (subj : SpecExpr) (subjType : SpecType) (bound : SpecExpr) (boundType : SpecType)
    : Option SpecExpr :=
  if subjType.isFloatType || boundType.isFloatType then
    -- float comparison; coerce an int-literal operand to float
    match bound with
    | .intLit v loc => some (floatCtor subj (.floatLit (toString v) (loc := loc)))
    | _ => some (floatCtor subj bound)
  else if subjType.isIntType || boundType.isIntType then
    some (intCtor subj bound)
  else
    none

/-- Whether an expression is a field or dictionary read, possibly from the
    pre-state. -/
private def SpecExpr.isFieldRead : SpecExpr → Bool
  | .getIndex .. => true
  | .getItem .. => true
  | .old inner _ => inner.isFieldRead
  | _ => false

private def transCompare (loc : SourceRange)
    (lhsExpr : SpecExpr) (lhsType : SpecType)
    (ops : Array (cmpop SourceRange))
    (comparators : Array (expr SourceRange))
    (transExpr : expr SourceRange → SpecAssertionM (SpecExpr × SpecType))
    : SpecAssertionM (Option SpecExpr) := do
  let .isTrue h₁ := decideProp (ops.size = 1)
    | return none
  let .isTrue h₂ := decideProp (comparators.size = 1)
    | return none
  match lhsExpr with
  -- len(subject) >= N / len(subject) <= N
  | .stringLen _ _ | .len _ _ =>
    let (clean, (boundExpr, _)) ← runNoWarn (transExpr comparators[0])
    if clean then
      match boundExpr with
      | .intLit .. =>
        match ops[0] with
        | .GtE _ => return some (.intGe lhsExpr boundExpr (loc := loc))
        | .LtE _ => return some (.intLe lhsExpr boundExpr (loc := loc))
        | _ => pure ()
      | _ => pure ()
    -- compile("pattern").search(subject) is not None
  | .regexMatch .. =>
    match ops[0], comparators[0] with
    | .IsNot _, .Constant _ (.ConNone _) _ =>
      return some lhsExpr
    | _, _ => pure ()
  | _ => pure ()
  -- subject == "A" (single enum value), otherwise a general equality `a == b`.
  match ops[0] with
  | .Eq _ =>
    match comparators[0] with
    | .Constant _ (.ConString _ ⟨_, strVal⟩) _ =>
      return some (.enumMember lhsExpr #[strVal] (loc := loc))
    | _ =>
      let (clean, (rhsExpr, _)) ← runNoWarn (transExpr comparators[0])
      if clean then
        return some (.pcmp .eq lhsExpr rhsExpr (loc := loc))
      -- Stop here on failure: falling through re-translates `comparators[0]`
      -- below, emitting the same "unsupported expression" warning twice.
      return none
  -- subject != "A": not (subject == "A").
  | .NotEq _ =>
    match comparators[0] with
    | .Constant _ (.ConString _ ⟨_, strVal⟩) _ =>
      return some (.not (.enumMember lhsExpr #[strVal] (loc := loc)) (loc := loc))
    | _ => pure ()
  | _ => pure ()

  -- `x is None` / `x is not None` -> eq/ne against None.
  match ops[0], comparators[0] with
  | .Is _, .Constant _ (.ConNone _) _ =>
    return some (.pcmp .eq lhsExpr (.noneLit loc) (loc := loc))
  | .IsNot _, .Constant _ (.ConNone _) _ =>
    return some (.pcmp .ne lhsExpr (.noneLit loc) (loc := loc))
  | _, _ => pure ()

  -- subject >= N / subject <= N (type-checked: int or float)
  let (clean, (boundExpr, boundType)) ← runNoWarn (transExpr comparators[0])
  if not clean then
    return none

  match ops[0] with
  | .GtE _ =>
    match makeComparison (.floatGe · · (loc := loc)) (.intGe · · (loc := loc))
        lhsExpr lhsType boundExpr boundType with
    | some comparison => return some comparison
    | none =>
      -- Class field types are not yet available in the expression context.
      -- Preserve field-to-field relations where field access is valid; other
      -- nonnumeric comparisons remain unsupported.
      if (← read).role.allowsFieldAccess &&
          lhsExpr.isFieldRead && boundExpr.isFieldRead then
        return some (.pcmp .ge lhsExpr boundExpr (loc := loc))
      return none
  | .LtE _ =>
    match makeComparison (.floatLe · · (loc := loc)) (.intLe · · (loc := loc))
        lhsExpr lhsType boundExpr boundType with
    | some comparison => return some comparison
    | none =>
      if (← read).role.allowsFieldAccess &&
          lhsExpr.isFieldRead && boundExpr.isFieldRead then
        return some (.pcmp .le lhsExpr boundExpr (loc := loc))
      return none
  | .Gt _ => return some (.pcmp .gt lhsExpr boundExpr (loc := loc))
  | .Lt _ => return some (.pcmp .lt lhsExpr boundExpr (loc := loc))
  | .NotEq _ => return some (.pcmp .ne lhsExpr boundExpr (loc := loc))
  -- `x in c` / `x not in c` -> membership.
  | .In _ => return some (.pcmp .isIn lhsExpr boundExpr (loc := loc))
  | .NotIn _ => return some (.pcmp .notIn lhsExpr boundExpr (loc := loc))
  | _ =>
    return none

/-- Emit a warning carrying an explicit `MessageKind`. `specWarning` always uses
    the generic `pySpecParsingWarning` kind, which consumers cannot distinguish;
    use this when a warning has to be recognized programmatically. -/
private def specWarningOfKind (kind : MessageKind) (loc : SourceRange) (message : String)
    : SpecAssertionM Unit := do
  let file := (←read) |>.filePath
  let w : PipelineMessage := { phase := pySpecParsingPhase, message := { fileRange := { file := .file file.toString, range := loc }, message, kind } }
  modify fun s => { s with warnings := s.warnings.push w }

/-- Translate `any(body for x in iterable)` / `all(body for x in iterable)` into
    an existential/universal quantifier respectively. Unsupported quantifier
    shapes are hard errors: silently omitting a requested contract would weaken
    the generated specification. Both single-name domains and the two-name
    `d.items()` domain are accepted. -/
def transQuantCall (loc : SourceRange)
    (callee : String) (kind : QuantKind)
    (args : Array (expr SourceRange))
    (transExpr : expr SourceRange → SpecAssertionM (SpecExpr × SpecType))
    : SpecAssertionM (Option SpecExpr) := do
  -- Peel `any/all(<gen>)` down to a single-`for` comprehension.
  let .isTrue _ := decideProp (args.size = 1)
    | specError loc s!"{callee}: only `{callee}(body for x in iterable)` is supported"
      return none
  let .GeneratorExp _ elt ⟨_, gens⟩ := args[0]
    | specError loc s!"{callee}: argument must be a generator expression"
      return none
  let .isTrue _ := decideProp (gens.size = 1)
    | specError loc s!"{callee}: exactly one `for` clause is supported"
      return none
  let .mk_comprehension _ target iter ⟨_, ifs⟩ _ := gens[0]
  -- Domain is chosen purely from the iterable's static type.
  let (cleanIter, (iterExpr, iterTp)) ← runNoWarn (transExpr iter)
  if not cleanIter || iterExpr.containsPlaceholder then
    specError loc s!"{callee}: iterable could not be translated"
    return none
  let some domainInfo := iterTp.selectQuantDomain
    | specError loc s!"{callee}: iterable type is not a supported collection"
      return none
  -- The Laurel model only has `DictStrAny`, so reject non-`str`-keyed dicts.
  if let some kTp := domainInfo.dictKeyType? then
    unless kTp.isStringLikeType do
      specError loc
        s!"{callee}: dict quantifier requires str keys (only Dict[str, _] is supported)"
      return none
  -- Match the target binder against the domain to determine bindings and domain.
  -- For single-name targets we get one (name, type); for tuple targets we get two.
  let (bindings, domain) ← match target, domainInfo with
    -- Single name over list: `all(P for x in xs)`
    | .Name _ ⟨_, varName⟩ (.Store _), .list elemTp =>
      pure (#[(varName, elemTp)], SpecQuantDomain.overList varName)
    -- Single name over dict keys: `all(P for k in d)` / `d.keys()`
    | .Name _ ⟨_, varName⟩ (.Store _), .dictKeys kTp _ =>
      pure (#[(varName, kTp)], SpecQuantDomain.overDictKeys varName)
    -- Single name over dict values: `all(P for v in d.values())`
    | .Name _ ⟨_, varName⟩ (.Store _), .dictValues _kTp vTp =>
      pure (#[(varName, vTp)], SpecQuantDomain.overDictValues varName)
    -- Tuple over dict items: `all(P for k, v in d.items())`
    | .Tuple _ ⟨_, elts⟩ (.Store _), .dictItems kTp vTp =>
      if h : elts.size = 2 then
        match elts[0], elts[1] with
        | .Name _ ⟨_, kVar⟩ (.Store _), .Name _ ⟨_, vVar⟩ (.Store _) =>
          pure (#[(kVar, kTp), (vVar, vTp)], SpecQuantDomain.overDictItems kVar vVar)
        | _, _ =>
          specError loc s!"{callee}: tuple target must contain simple names"
          return none
      else
        specError loc s!"{callee}: tuple target must have exactly 2 variables"
        return none
    | .Tuple _ _ (.Store _), .list _ =>
      specError loc s!"{callee}: list quantifier expects a single loop variable"
      return none
    | .Name _ _ (.Store _), .dictItems _ _ =>
      specError loc s!"{callee}: dict items quantifier expects `for k, v in d.items()`"
      return none
    | _, _ =>
      specError loc s!"{callee}: quantifier over this collection is not supported"
      return none
  let bindQuantifiers (ctx : SpecAssertionContext) : SpecAssertionContext :=
    bindings.foldl (fun acc (n, tp) => acc.bindQuantifier n tp) ctx
  -- Translate the body with the loop variable(s) bound to their element type(s).
  let (cleanBody, (bodyExpr, _)) ← runNoWarn <|
    withReader bindQuantifiers (transExpr elt)
  if not cleanBody || bodyExpr.containsPlaceholder then
    specError loc s!"{callee}: quantifier body could not be translated"
    return none
  -- Translate `if` guards (at most one supported) into guard expressions.
  let guardExpr ← if ifs.size == 0 then pure none
    else if ifs.size > 1 then
      specError loc s!"{callee}: at most one `if` clause is supported"
      return none
    else
      let (cleanGuard, (gExpr, _)) ← runNoWarn <|
        withReader bindQuantifiers (transExpr ifs[0]!)
      if not cleanGuard || gExpr.containsPlaceholder then
        specError loc s!"{callee}: quantifier guard could not be translated"
        return none
      pure (some gExpr)
  -- Wrap the body with the guard: for `forall`, guard ⟹ body; for `exists`, guard ∧ body.
  let wrappedBody := match guardExpr with
    | none => bodyExpr
    | some guard => match kind with
      | .forall => .implies guard bodyExpr loc
      | .exists => .and guard bodyExpr loc
  return some (.quantifier kind domain iterExpr wrappedBody (loc := loc))

/-- Unified expression translator. Translates a Python expression into a `SpecExpr`
    paired with its inferred `SpecType`. Handles value expressions (variables,
    subscripts, literals, `len`), assertion expressions (`isinstance`, comparisons,
    `"key" in container`, enum equality, regex, BoolOp or-merging), and
    `compile(...).search(...)` call patterns. Falls back to `.placeholder` +
    `typing.Any` with a warning for unrecognized forms. -/
partial def transExpr (e : expr SourceRange)
    : SpecAssertionM (SpecExpr × SpecType) := do
  let loc := e.ann
  let anyType := SpecType.ident loc .typingAny
  let boolType := SpecType.ident loc .builtinsBool
  let intType := SpecType.ident loc .builtinsInt
  let floatType := SpecType.ident loc .builtinsFloat
  -- kwargs subscript: kw["field"]
  if let some (kn, fn, kwTp) := extractKwargsField (←read) e then
    let fieldTp := kwTp.lookupTypedDictField fn
    if fieldTp.isNone && kwTp.isTypedDict then
      specWarning loc s!"kwargs field \"{fn}\" not found in TypedDict"
    return (.getIndex (.var kn (loc := loc)) fn (loc := loc), fieldTp.getD anyType)

  let placeholder := (.placeholder (loc := loc), anyType)
  match e with
  -- Variable name
  | .Name _ ⟨_, name⟩ (.Load _) =>
    if name == "OLD" then
      specError loc "OLD is reserved in specification expressions and must be called: OLD(expr)"
      return placeholder
    let tp := match (←read).localTypes[name]? with
      | some tp => tp
      | none => anyType
    return (.var name (loc := loc), tp)
  -- Nested subscript: x["field"]
  | .Subscript _ inner (.Constant _ (.ConString _ ⟨_, fieldName⟩) _) (.Load _) =>
    let (innerExpr, innerTp) ← transExpr inner
    let fieldTp :=
      innerTp.lookupTypedDictField fieldName <|>
      (innerTp.extractDictKeyValueTypes.bind fun (keyType, valueType) =>
        if keyType.isStringLikeType then some valueType else none)
    if fieldTp.isNone then
      if innerTp.isTypedDict then
        specWarning loc s!"field \"{fieldName}\" not found in TypedDict"
      else if innerTp.extractDictKeyValueTypes.isSome then
        -- A string-keyed dict resolves `fieldTp` above, so this dict has
        -- non-str keys and cannot be read through the string-keyed model.
        specWarning loc
          "subscript subject is not a string-keyed Dict/Mapping/TypedDict"
        return placeholder
      else
        specWarning loc s!"subscript subject is not a TypedDict"
    return (.getIndex innerExpr fieldName (loc := loc), fieldTp.getD anyType)
  -- Dynamic string-keyed dictionary lookup: d[k].
  | .Subscript _ inner key (.Load _) =>
    let (subjectClean, (innerExpr, innerTp)) ← runNoWarn (transExpr inner)
    let (keyClean, (keyExpr, keyTp)) ← runNoWarn (transExpr key)
    if !subjectClean || !keyClean then
      specWarning loc s!"unsupported subscript expression: {eformat e.toAst}"
      return placeholder
    let valueTp :=
      if let some (dictKeyTp, dictValueTp) := innerTp.extractDictKeyValueTypes then
        if dictKeyTp.isStringLikeType then some dictValueTp else none
      else if innerTp.isTypedDict then
        some anyType
      else
        none
    let some valueTp := valueTp
      | specWarning loc
          "subscript subject is not a string-keyed Dict/Mapping/TypedDict"
        return placeholder
    unless keyTp.isStringLikeType do
      specWarning loc "dictionary subscript key must have type str"
      return placeholder
    return (.getItem innerExpr keyExpr (loc := loc), valueTp)
  -- Attribute access becomes a `getIndex` field read. Method receiver fields
  -- are rejected in post-state contracts because Laurel strips that receiver.
  | .Attribute _ inner ⟨_, attrName⟩ (.Load _) =>
    let ctx ← read
    if ctx.role == .postState then
      if let some receiver := ctx.unloweredReceiver then
        if let .Name _ ⟨_, name⟩ (.Load _) := inner then
          if name == receiver && !ctx.quantifierBindings.contains name then
            specWarningOfKind .pySpecDroppedAssertion loc
              s!"method receiver field access `{receiver}.{attrName}` is not supported \
                in post-state PySpec contracts; contract dropped"
            return placeholder
    if ctx.role.allowsFieldAccess then
      let (innerExpr, innerTp) ← transExpr inner
      let fieldTp := innerTp.lookupTypedDictField attrName
      return (.getIndex innerExpr attrName (loc := loc), fieldTp.getD anyType)
    else
      specWarning loc s!"unsupported expression: {eformat e.toAst}"
      return placeholder
  -- Binary arithmetic `lhs <op> rhs` -> the matching arithmetic ctor.
  | .BinOp _ lhs op rhs => do
    let binArith (ctor : SpecExpr → SpecExpr → SourceRange → SpecExpr)
        : SpecAssertionM (SpecExpr × SpecType) := do
      let (lclean, (lhsExpr, _)) ← runNoWarn (transExpr lhs)
      let (rclean, (rhsExpr, _)) ← runNoWarn (transExpr rhs)
      if lclean && rclean then
        return (ctor lhsExpr rhsExpr loc, intType)
      specWarning loc s!"unsupported binary operation: {eformat e.toAst}"
      return placeholder
    match op with
    | .Add _ => binArith (.add · · ·)
    | .Sub _ => binArith (.sub · · ·)
    | .Mult _ => binArith (.mul · · ·)
    | .FloorDiv _ => binArith (.floorDiv · · ·)
    | .Mod _ => binArith (.mod · · ·)
    | .Pow _ => binArith (.pow · · ·)
    -- TODO: LShift/RShift and bitwise ops (BitAnd/BitOr/BitXor, Invert) unsupported.
    | _ =>
      specWarning loc s!"unsupported expression: {eformat e.toAst}"
      return placeholder
  -- Integer literal
  | .Constant _ (.ConPos _ ⟨_, n⟩) _ =>
    return (.intLit (Int.ofNat n) (loc := loc), intType)
  | .Constant _ (.ConNeg _ ⟨_, n⟩) _ =>
    return (.intLit (Int.negOfNat n) (loc := loc), intType)
  -- Boolean / None literals
  | .Constant _ (.ConTrue _) _ =>
    return (.boolLit true (loc := loc), boolType)
  | .Constant _ (.ConFalse _) _ =>
    return (.boolLit false (loc := loc), boolType)
  | .Constant _ (.ConNone _) _ =>
    return (.noneLit (loc := loc), SpecType.noneType loc)
  -- Float literal
  | .Constant _ (.ConFloat _ ⟨_, s⟩) _ =>
    return (.floatLit s (loc := loc), floatType)
  -- UnaryOp(USub, literal) — negative literals
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos _ ⟨_, n⟩) _) =>
    return (.intLit (Int.negOfNat n) (loc := loc), intType)
  | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat _ ⟨_, s⟩) _) =>
    return (.floatLit s!"-{s}" (loc := loc), floatType)
  -- UnaryOp(USub) on a non-literal -> `.neg` (PNeg); placed after the literal arms above.
  | .UnaryOp _ (.USub _) operand =>
    let (clean, (operandExpr, operandTp)) ← runNoWarn (transExpr operand)
    if clean then
      return (.neg operandExpr (loc := loc), operandTp)
    specWarning loc s!"unsupported unary minus: {eformat e.toAst}"
    return placeholder
  -- String literal (extract value for use in messages)
  | .Constant _ (.ConString _ ⟨_, _s⟩) _ =>
    return (.placeholder (loc := loc), SpecType.ident loc .builtinsStr)
  -- Call expressions: OLD(...), len(...), isinstance(...)
  | .Call _ (.Name _ ⟨_, funcName⟩ (.Load _)) ⟨_, args⟩ ⟨_, kwargs⟩ =>
    if funcName == "OLD" then
      if !kwargs.isEmpty then
        specError loc "OLD takes no keyword arguments"
        return placeholder
      else if args.size != 1 then
        specError loc s!"OLD expected 1 argument, got {args.size}"
        return placeholder
      let role := (←read).role
      if !role.allowsOld then
        specError loc
          s!"OLD(...) is only allowed in post-state predicates (@ensures, @admit or @admit_raise), not {role.description}"
        return placeholder
      else if h : args.size = 1 then
        let (innerExpr, innerTp) ← transExpr args[0]
        if innerExpr.hasFreeVar Native.resultBinder then
          specError loc
            "OLD(result) is meaningless: the return value does not exist in the pre-state"
          return placeholder
        return (.old innerExpr (loc := loc), innerTp)
      else
        return placeholder
    -- PySpec reads these calls as the builtins' meaning, which a keyword argument, or a
    -- parameter or module binding of the same name, changes.
    if ["len", "isinstance", "any", "all"].contains funcName then
      let ctx ← read
      if !kwargs.isEmpty || ctx.localTypes.contains funcName ||
          ctx.quantifierBindings.contains funcName || ctx.moduleBound.contains funcName then
        modify ({ · with unfaithful := true })
    if funcName == "len" then
      if h : args.size = 1 then
        let (subjExpr, subjTp) ← transExpr args[0]
        if subjTp.isStringLikeType then
          return (.stringLen subjExpr (loc := loc), intType)
        return (.len subjExpr (loc := loc), intType)
      else
        specWarning loc s!"len expected 1 argument, got {args.size}"
        return placeholder
    if funcName == "isinstance" then
      if h : args.size = 2 then
        let (clean, (subjExpr, _)) ← runNoWarn (transExpr args[0])
        if clean then
          match args[1] with
          | .Name _ ⟨_, typeName⟩ (.Load _) =>
            -- A parameter or a binder of that name is the class that CPython tests.
            let ctx ← read
            if ctx.localTypes.contains typeName || ctx.quantifierBindings.contains typeName then
              modify ({ · with unfaithful := true })
            return (.isInstanceOf subjExpr typeName (loc := loc), boolType)
          | _ =>
            specWarning loc s!"isinstance: unsupported type argument"
            return placeholder
    -- Quantifier builtins: `any(body for x in iterable)` → ∃,
    -- `all(body for x in iterable)` → ∀.
    if funcName == "any" then
      match ← transQuantCall loc "any" .exists args transExpr with
      | some quant => return (quant, boolType)
      | none => return placeholder
    if funcName == "all" then
      match ← transQuantCall loc "all" .forall args transExpr with
      | some quant => return (quant, boolType)
      | none => return placeholder
    specWarning loc s!"unsupported call: {funcName}(...)"
    return placeholder
  -- compile("pattern").search(subject) — translate to regexMatch. Matched before
  -- the generic method-view arm below: its attribute object is a nested `.Call`,
  -- which the view arm's bare-`dictExpr` object also matches, so order matters.
  | .Call _ (.Attribute _ (.Call _ (.Name _ ⟨_, compileName⟩ (.Load _)) ⟨_, compileArgs⟩
      ⟨_, compileKw⟩) ⟨_, searchAttr⟩ (.Load _)) ⟨_, searchArgs⟩ ⟨_, searchKw⟩ =>
    if compileName == "compile" && searchAttr == "search" then
      -- Without `from re import compile`, the name is the builtin `compile`.
      let ctx ← read
      if !compileKw.isEmpty || !searchKw.isEmpty || !ctx.compileIsRe ||
          ctx.localTypes.contains compileName || ctx.quantifierBindings.contains compileName then
        modify ({ · with unfaithful := true })
      if h₃ : compileArgs.size = 1 then
        if h₄ : searchArgs.size = 1 then
          match compileArgs[0] with
          | .Constant _ (.ConString _ ⟨_, pattern⟩) _ =>
            let (clean, (subjExpr, _)) ← runNoWarn (transExpr searchArgs[0])
            if clean then
              return (.regexMatch subjExpr pattern (loc := loc), boolType)
          | _ => pure ()
    specWarning loc s!"unsupported method call expression"
    return placeholder
  -- d.items() / d.keys() / d.values() — dict views. Each translates to the dict
  -- subject expression, retyped as `ItemsView`/`KeysView`/`ValuesView` so that
  -- quantifier-domain selection is driven by the type rather than by matching
  -- the view method syntactically downstream.
  | .Call _ (.Attribute _ dictExpr ⟨_, viewName⟩ (.Load _)) ⟨_, viewArgs⟩ ⟨_, viewKw⟩ =>
    unless viewKw.isEmpty do modify ({ · with unfaithful := true })
    let mkView (loc : SourceRange) (kTp vTp : SpecType) : Option SpecType :=
      match viewName with
      | "items"  => some (SpecType.itemsView loc kTp vTp)
      | "keys"   => some (SpecType.keysView loc kTp vTp)
      | "values" => some (SpecType.valuesView loc kTp vTp)
      | _        => none
    if (mkView loc anyType anyType).isNone then
      -- Not a dict view (e.g. `x.bit_length()`); emit the same generic
      -- "unsupported expression" warning as the catch-all arm rather than a
      -- view-specific message, so unrelated method calls translate uniformly.
      specWarning loc s!"unsupported expression: {eformat e.toAst}"
      return placeholder
    if viewArgs.size != 0 then
      specWarning loc s!"{viewName}: .{viewName}() call should have no arguments"
      return placeholder
    let (clean, (dictSubj, dictTp)) ← runNoWarn (transExpr dictExpr)
    if not clean then
      return placeholder
    let some (kTp, vTp) := dictTp.extractDictKeyValueTypes
      | specWarning loc s!"{viewName}: .{viewName}() subject is not a Dict/Mapping type"
        return placeholder
    let some viewTp := mkView loc kTp vTp
      | return placeholder
    return (dictSubj, viewTp)
  -- Compare: "key" in container, then dispatch to transCompare
  | .Compare _ lhs ⟨_, ops⟩ ⟨_, comparators⟩ =>
    -- "key" in container
    if h₁ : ops.size = 1 then
      if h₂ : comparators.size = 1 then
        match ops[0], lhs with
        | .In _, .Constant _ (.ConString _ ⟨_, key⟩) _ =>
          let (clean, (containerExpr, _)) ← runNoWarn (transExpr comparators[0])
          if clean then
            return (.containsKey containerExpr key (loc := loc), boolType)
          -- Stop here: `transCompare` would translate the container again, and warn twice.
          specWarning loc s!"unsupported comparison: {eformat e.toAst}"
          return placeholder
        | .NotIn _, .Constant _ (.ConString _ ⟨_, key⟩) _ =>
          let (clean, (containerExpr, _)) ← runNoWarn (transExpr comparators[0])
          if clean then
            return (.not (.containsKey containerExpr key (loc := loc)) (loc := loc), boolType)
          specWarning loc s!"unsupported comparison: {eformat e.toAst}"
          return placeholder
        | _, _ => pure ()
    let (clean, (lhsExpr, lhsType)) ← runNoWarn (transExpr lhs)
    if clean then
      match ← transCompare loc lhsExpr lhsType ops comparators transExpr with
      | some expr => return (expr, boolType)
      | none => pure ()
    specWarning loc s!"unsupported comparison: {eformat e.toAst}"
    return placeholder
  -- BoolOp(And): general conjunction
  | .BoolOp _ (.And _) ⟨_, values⟩ =>
    let (clean, branches) ← runNoWarn <|
      values.attach.mapM fun ⟨v, _⟩ => transExpr v
    if clean then
      match branches.toList with
      | (b0, _) :: rest =>
        let conj := rest.foldl (init := b0) fun acc (b, _) => SpecExpr.and acc b (loc := loc)
        return (conj, boolType)
      | [] => pure ()
    specWarning loc s!"unsupported and-expression: {eformat e.toAst}"
    return placeholder
  -- BoolOp(Or): try to merge enum values, else general disjunction
  | .BoolOp _ (.Or _) ⟨_, values⟩ =>
    let (clean, branches) ← runNoWarn <|
      values.attach.mapM fun ⟨v, _⟩ => transExpr v
    if clean then
      -- Merge only when every branch is an `enumMember` on one subject.
      let merged : Option (SpecExpr × Array String) := match branches.toList with
        | (SpecExpr.enumMember subj vals _, _) :: rest =>
          rest.foldlM (init := (subj, vals)) fun (s, vs) (b, _) =>
            match b with
            | SpecExpr.enumMember s' vs' _ => if s.softBEq s' then some (s, vs ++ vs') else none
            | _ => none
        | _ => none
      if let some (subj, vals) := merged then
        return (.enumMember subj vals (loc := loc), boolType)
      match branches.toList with
      | (b0, _) :: rest =>
        let disj := rest.foldl (init := b0) fun acc (b, _) => SpecExpr.or acc b (loc := loc)
        return (disj, boolType)
      | [] => pure ()
    specWarning loc s!"unsupported or-expression: {eformat e.toAst}"
    return placeholder
  -- UnaryOp(Not): boolean negation
  | .UnaryOp _ (.Not _) operand =>
    let (clean, (inner, _)) ← runNoWarn (transExpr operand)
    if clean then
      return (.not inner (loc := loc), boolType)
    specWarning loc s!"unsupported not-expression: {eformat e.toAst}"
    return placeholder
  | _ =>
    specWarning loc s!"unsupported expression: {eformat e.toAst}"
    return placeholder

/-- Message text for an `assert` whose formula could not be translated. The
    warning is classified by `MessageKind.pySpecDroppedAssertion`; match on that
    kind rather than on this text. -/
def droppedAssertionWarning := "unsupported expression in assert; dropped"

/-- The names a quantifier domain binds. -/
def domainBinders : SpecQuantDomain → List String
  | .overList x | .overDictKeys x | .overDictValues x => [x]
  | .overDictItems k v => [k, v]

/-- The text of the file at `loc`, as written. -/
def sourceText (loc : SourceRange) : SpecAssertionM String :=
  return String.Pos.Raw.extract (← read).fileText loc.start loc.stop

/-- Record that the clause of kind `kind` at `loc` was dropped. -/
def recordDropped (kind : DroppedKind) (loc : SourceRange) : SpecAssertionM Unit := do
  let source ← sourceText loc
  modify fun s => { s with dropped := s.dropped.push { kind, source, loc } }

/-- Record that the names `names` are rebound from here on. -/
def recordRebound (names : Std.HashSet String) : SpecAssertionM Unit :=
  modify fun s => { s with rebound := names.fold (init := s.rebound) fun r n => r.insert n }

/-- Whether `e` reads a loop target bound before it, in any position: a variable, a function
or a type, as `for len in ns: …` makes `len(s)` read the loop target. -/
def readsRebound (e : expr SourceRange) : SpecAssertionM Bool := do
  let names := collectNames e {}
  return (← get).rebound.toList.any names.contains

mutual

def blockStmt (s : stmt SourceRange) : SpecAssertionM Unit := do
  match s with
  | .Assign .. =>
    specWarning s.ann "skipped Assign in function body"
    modify ({ · with tainted := true })
  | .AnnAssign .. =>
    specWarning s.ann "skipped AnnAssign in function body"
    modify ({ · with tainted := true })
  | .Expr _ (.Constant ..) =>
    pure () -- a constant, such as `...` or a docstring, changes nothing
  | .Expr .. =>
    specWarning s.ann "skipped Expr in function body"
    modify ({ · with tainted := true })
  | .Assert _ test msg =>
    modify ({ · with unfaithful := false })
    let (clean, (formula, _)) ← runNoWarn (transExpr test)
    if !clean || formula.containsPlaceholder then
      specWarningOfKind .pySpecDroppedAssertion test.ann droppedAssertionWarning
      recordDropped .assert test.ann
      return
    else
    -- The assert's meaning in the source depends on what PySpec didn't read. It stays a
    -- precondition, so that ToLaurel's input doesn't change.
    if (← read).dropAsserts || (← get).tainted || (← readsRebound test) || (← get).unfaithful then
      recordDropped .assert test.ann
    let message ← match msg with
      | ⟨_, some (.Constant _ (.ConString _ ⟨_, str⟩) _)⟩ => pure #[MessagePart.str str]
      | ⟨_, some (.JoinedStr _ ⟨_, values⟩)⟩ =>
        values.attach.mapM fun ⟨v, _⟩ =>
          match v with
          | .Constant _ (.ConString _ ⟨_, str⟩) _ => pure (MessagePart.str str)
          | .FormattedValue _ value _ _ => do
            let (clean, (expr, _)) ← runNoWarn (transExpr value)
            let source ← sourceText value.ann
            if clean then return MessagePart.expr expr source
            else return MessagePart.untranslated source
          | other => do
            specWarning other.ann "unsupported f-string part"
            pure (MessagePart.str "")
      | ⟨_, none⟩ => pure #[]
      | ⟨_, some e⟩ =>
        specWarning e.ann "assert message is not a string literal"
        pure #[]
    modify fun s => { s with
      assertions := s.assertions.push { message, formula }
    }
  | .Return .. =>
    specWarning s.ann "skipped Return in function body"
  | .Raise .. =>
    specWarning s.ann "skipped Raise in function body"
  | .ClassDef .. =>
    specError s.ann s!"Inner classes are not supported."
  | .For _ target iter ⟨_, body⟩ ⟨_, orelse⟩ ⟨_, type_comment⟩ =>
    if type_comment.isSome then
      specError s.ann "For: type_comment not supported"
      return
    if orelse.size > 0 then
      specError s.ann "For: else clause not supported"
      return
    -- Preserve the legacy generated-spec form while all()/any() adoption rolls
    -- out. Domain choice is type-directed; target syntax is validated afterward.
    modify ({ · with unfaithful := false })
    let (clean, (iterExpr, iterTp)) ← runNoWarn (transExpr iter)
    if not clean || iterExpr.containsPlaceholder then
      specError s.ann "For: iterable could not be translated"
      return
    -- An iterable that names a rebound loop target, that PySpec reads unfaithfully, or a
    -- statement before the loop that can change what an assert means, changes what the
    -- loop's asserts mean.
    let iterRebound := (← get).tainted || (← readsRebound iter) || (← get).unfaithful
    let some domainInfo := iterTp.selectQuantDomain
      | specError s.ann "For: iterable type is not a supported collection"
        return
    if let some kTp := domainInfo.dictKeyType? then
      unless kTp.isStringLikeType do
        specError s.ann
          "For: dict quantifier requires str keys (only Dict[str, _] is supported)"
        return
    -- Run the loop body with its binders typed, then wrap each assertion in a
    -- universal over the selected domain. Multiple assertions remain separate
    -- preconditions, matching the legacy generated PySpec behavior.
    let quantifyBody (seed : SpecAssertionContext → SpecAssertionContext)
        (domain : SpecQuantDomain) : SpecAssertionM Unit := do
      -- The loop's own targets are fresh in its body.
      let outerRebound := (← get).rebound
      modify fun st => { st with
        rebound := (domainBinders domain).foldl (·.erase ·) st.rebound }
      -- A body with a statement that can change what an assert means changes what every
      -- assert of the body means: each iteration after the first runs after that statement.
      -- The body is read once in a scratch state, in the same context, to find out. A scratch
      -- read needs only what the body taints and rebinds, and that doesn't depend on which
      -- asserts are recorded as dropped. So a loop met during a scratch read skips its own
      -- scratch read.
      let (bodyTaints, bodyRebound) ← if (← read).scratch then pure (false, {}) else do
        let saved ← get
        let _ ← runChecked <| withReader (fun ctx => { seed ctx with scratch := true })
          (blockStmts body)
        let found := ((← get).tainted, (← get).rebound)
        set saved
        pure found
      -- A name that the body rebinds, such as an inner loop's target, has its last value in the
      -- next iteration, so the body's asserts read it rebound.
      modify fun st => { st with
        rebound := bodyRebound.fold (init := st.rebound) fun r n =>
          if (domainBinders domain).contains n then r else r.insert n }
      let prevAssertions := (←get).assertions
      let warningStart := (←get).warnings.size
      modify fun st => { st with assertions := #[] }
      let (errorFree, ()) ← runChecked <| withReader
        (fun ctx => let ctx := seed ctx
                    if iterRebound || bodyTaints then { ctx with dropAsserts := true } else ctx)
        (blockStmts body)
      modify fun st => { st with
        rebound := outerRebound.fold (init := st.rebound) fun r n => r.insert n }
      let bodyState ← get
      let newWarnings := bodyState.warnings.extract warningStart bodyState.warnings.size
      let droppedAssertion := newWarnings.any fun w => w.kind == .pySpecDroppedAssertion
      if !errorFree || droppedAssertion then
        specError s.ann "For: loop body could not be fully translated"
        modify fun st => { st with assertions := prevAssertions }
      else
        let wrapped := bodyState.assertions.map fun a =>
          { a with formula := .quantifier .forall domain iterExpr a.formula s.ann }
        modify fun st => { st with assertions := prevAssertions ++ wrapped }
    match domainInfo with
    | .list elemTp =>
      match target with
      | .Name _ ⟨_, varName⟩ (.Store _) =>
        quantifyBody (fun ctx => ctx.bindQuantifier varName elemTp)
          (.overList varName)
      | _ => specError s.ann "For: list quantifier expects a single loop variable"
    | .dictItems kTp vTp =>
      match target with
      | .Tuple _ ⟨_, elts⟩ (.Store _) =>
        if elts.size != 2 then
          specError s.ann "For: dict unpacking requires exactly 2 variables"
        else
          match elts[0]!, elts[1]! with
          | .Name _ ⟨_, keyVar⟩ (.Store _), .Name _ ⟨_, valVar⟩ (.Store _) =>
            quantifyBody
              (fun ctx => (ctx.bindQuantifier keyVar kTp).bindQuantifier valVar vTp)
              (.overDictItems keyVar valVar)
          | _, _ =>
            specError s.ann "For: dict unpacking requires Name targets"
      | _ => specError s.ann "For: dict quantifier expects `for k, v in d.items()`"
    | .dictKeys kTp _vTp =>
      match target with
      | .Name _ ⟨_, keyVar⟩ (.Store _) =>
        quantifyBody (fun ctx => ctx.bindQuantifier keyVar kTp)
          (.overDictKeys keyVar)
      | _ => specError s.ann "For: dict keys quantifier expects a single loop variable"
    | .dictValues _kTp vTp =>
      match target with
      | .Name _ ⟨_, valVar⟩ (.Store _) =>
        quantifyBody (fun ctx => ctx.bindQuantifier valVar vTp)
          (.overDictValues valVar)
      | _ => specError s.ann "For: dict values quantifier expects a single loop variable"
  | .If _ pred ⟨_, t⟩ ⟨_, f⟩ =>
    modify ({ · with unfaithful := false })
    let (clean, (cond, _)) ← runNoWarn (transExpr pred)
    -- An assert under a condition that doesn't translate is recorded as dropped: if the
    -- condition raises, the call fails before the assert runs, so the assert without its
    -- condition is too weak.
    let condRebound := (← readsRebound pred) || (← get).tainted || (← get).unfaithful
    let dropping := (fun ctx : SpecAssertionContext =>
      if clean && !cond.containsPlaceholder && !condRebound then ctx
      else { ctx with dropAsserts := true })
    withReader dropping do
      if clean then
        assumeCondition cond pred.ann <| blockStmts t
        if f.size > 0 then
          assumeCondition (.not cond pred.ann) pred.ann <| blockStmts f
      else
        blockStmts t
        if f.size > 0 then
          blockStmts f
    -- A condition that doesn't translate runs code that PySpec doesn't see, and that code
    -- can change what a later assert reads, as `if xs.pop() > 3: …` does.
    if !clean || cond.containsPlaceholder then
      modify ({ · with tainted := true })
  | .Pass _ =>
    pure ()
  | _ => specError s.ann s!"Unsupported statement: {eformat s.toAst}"
termination_by sizeOf s

def blockStmts (as : Array (stmt SourceRange)) : SpecAssertionM Unit := do
  as.attach.forM fun ⟨b, _⟩ => do
    blockStmt b
    -- A loop's target outlives it, and so does what its body may have changed: an assert
    -- after the loop reads the target's last value.
    if let .For _ target _ _ _ _ := b then
      recordRebound (collectBoundNames target {})
termination_by sizeOf as
decreasing_by decreasing_tactic

end

def collectAssertions (decls : ArgDecls) (_returnType : SpecType)
    (action : SpecAssertionM Unit)
    : PySpecM SpecAssertionState := do
  let errors := (←get).errors
  let warnings := (←get).warnings
  modify fun s => { s with errors := #[], warnings := #[] }
  let filePath := (←read).pythonFile
  -- Ghost types first: a same-named parameter shadows the ghost.
  let ghostTypes : Std.HashMap String SpecType :=
    (←get).elements.foldl (init := {}) fun acc sig =>
      match sig with
      | .ghostDecl g => match g.type with
        | some tp => acc.insert g.name tp
        | none => acc
      | _ => acc
  -- Seed declared parameters; post-state `result` and `**kwargs` use dedicated paths.
  let localTypes : Std.HashMap String SpecType :=
    (decls.args ++ decls.kwonly).foldl (init := ghostTypes) fun acc a =>
      acc.insert a.name a.type
  let fileText := ((← (←read).fileMapsRef.get)[filePath]?.map (·.source)).getD ""
  let moduleBound := (← get).moduleBound
  let compileIsRe :=
    ((← get).nameMap["compile"]? matches some .reCompile) && !moduleBound.contains "compile"
  let ctx : SpecAssertionContext :=
    { filePath
      -- The clause reader takes `kw["f"]` as field `f` of the annotation's type, for either
      -- form. This is right only for `Unpack[T]`: for `**kw: T`, each `kw["f"]` is a whole `T`.
      -- The IR translation's `checkKwargs` rejects `**kw: T` unless `T` is `Any`.
      kwargs := decls.kwargs.map fun (n, k) => (n, k.type)
      localTypes
      fileText
      compileIsRe
      moduleBound }
  let ((), as) := action ctx { errors, warnings }
  modify fun s => { s with errors := as.errors, warnings := as.warnings }
  pure as

/-- Translate a contract body to `SpecExpr`, or `none` if it can't be fully
    translated: rejected when `transExpr` emits a diagnostic (the `runNoWarn`
    clean flag) or the result contains a `placeholder` anywhere (a buried
    untranslatable subexpression). State-sensitive syntax is governed by the
    semantic expression role. -/
def translateContractValue? (role : SpecExprRole) (e : expr SourceRange)
    : SpecAssertionM (Option SpecExpr) := do
  let act : SpecAssertionM (SpecExpr × SpecType) :=
    withReader (fun ctx => { ctx with role }) (transExpr e)
  let (clean, (formula, _)) ← runNoWarn act
  if clean && formula.containsPlaceholder then
    -- Clean translation that still contains a placeholder (e.g. a bare
    -- string-literal predicate, whose `transExpr` branch is silent): surface it.
    specWarningOfKind .pySpecDroppedAssertion e.ann "unsupported expression in contract; dropped"
  return if clean && !formula.containsPlaceholder then some formula else none

/-- Translate a contract body. When it translates faithfully, pass the result to `store`.
    Otherwise record it as a dropped clause of kind `kind`. An unfaithful clause is still
    stored, except an `@admit` or an `@admit_raise`, which is left out with a warning; for a
    clause that doesn't translate, `transExpr` already emitted a diagnostic. -/
def translateContractBody (role : SpecExprRole) (kind : DroppedKind) (e : expr SourceRange)
    (store : SpecExpr → SpecAssertionM Unit) : SpecAssertionM Unit := do
  modify ({ · with unfaithful := false })
  if let some formula ← translateContractValue? role e then
    -- A clause whose meaning differs from the source is recorded. It is still passed on, so
    -- that ToLaurel's input doesn't change, unless it is a free postcondition: it is assumed
    -- after each call, and leaving it out only weakens the model.
    if (← get).unfaithful && kind.isFree then
      specWarningOfKind .pySpecDroppedAssertion e.ann
        s!"@{kind.tag} dropped: PySpec can't read it faithfully, and leaving it out is sound"
    else store formula
    if (← get).unfaithful then recordDropped kind e.ann
  else
    recordDropped kind e.ann

/-- Whether `s` is an `assert`, an `if` or a `for` statement, or nests one at any depth: in a
    block of a compound statement, an `except` handler or a `match` case, or in the body of a
    `def` or a `class`. -/
def hasAssertIfOrFor (s : stmt SourceRange) : Bool :=
  match s with
  | .Assert .. | .If .. | .For .. => true
  | .FunctionDef _ _ _ ⟨_, b⟩ .. | .AsyncFunctionDef _ _ _ ⟨_, b⟩ .. | .ClassDef _ _ _ _ ⟨_, b⟩ ..
  | .With _ _ ⟨_, b⟩ _ | .AsyncWith _ _ ⟨_, b⟩ _ =>
    b.attach.any fun ⟨c, _hc⟩ => hasAssertIfOrFor c
  | .While _ _ ⟨_, b⟩ ⟨_, o⟩ | .AsyncFor _ _ _ ⟨_, b⟩ ⟨_, o⟩ _ =>
    b.attach.any (fun ⟨c, _hc⟩ => hasAssertIfOrFor c) ||
      o.attach.any (fun ⟨c, _hc⟩ => hasAssertIfOrFor c)
  | .Try _ ⟨_, b⟩ ⟨_, hs⟩ ⟨_, o⟩ ⟨_, f⟩ | .TryStar _ ⟨_, b⟩ ⟨_, hs⟩ ⟨_, o⟩ ⟨_, f⟩ =>
    b.attach.any (fun ⟨c, _hc⟩ => hasAssertIfOrFor c) ||
      hs.attach.any (fun ⟨h, _hh⟩ => match h, _hh with
        | .ExceptHandler _ _ _ ⟨_, hb⟩, _hh => hb.attach.any fun ⟨c, _hc⟩ => hasAssertIfOrFor c) ||
      o.attach.any (fun ⟨c, _hc⟩ => hasAssertIfOrFor c) ||
      f.attach.any (fun ⟨c, _hc⟩ => hasAssertIfOrFor c)
  | .Match _ _ ⟨_, cs⟩ =>
    cs.attach.any fun ⟨m, _hm⟩ => match m, _hm with
      | .mk_match_case _ _ _ ⟨_, mb⟩, _hm => mb.attach.any fun ⟨c, _hc⟩ => hasAssertIfOrFor c
  | _ => false
termination_by sizeOf s
decreasing_by
  all_goals
    have := Array.sizeOf_lt_of_mem _hc
    (try have := Array.sizeOf_lt_of_mem _hh)
    (try have := Array.sizeOf_lt_of_mem _hm)
    simp only [stmt.FunctionDef.sizeOf_spec, stmt.AsyncFunctionDef.sizeOf_spec,
      stmt.ClassDef.sizeOf_spec, stmt.With.sizeOf_spec, stmt.AsyncWith.sizeOf_spec,
      stmt.While.sizeOf_spec, stmt.AsyncFor.sizeOf_spec, stmt.Try.sizeOf_spec,
      stmt.TryStar.sizeOf_spec, stmt.Match.sizeOf_spec, excepthandler.ExceptHandler.sizeOf_spec,
      match_case.mk_match_case.sizeOf_spec, StrataDDM.Ann.mk.sizeOf_spec] at *
    omega

/-- Reject the arguments of the call `form` that run when the module is imported, but that
PySpec doesn't read. -/
def rejectUnreadArguments (form : Decorators.DecoratorForm) : PySpecM Unit := do
  for (loc, what) in form.unreadArguments do
    specError loc s!"{what} in {form.display}(...) runs when the module is imported, and PySpec \
      doesn't read it"

def pySpecFunctionArgs (fnLoc : SourceRange)
                       (className : Option String)
                       (funName : String)
                       (arguments : arguments SourceRange)
                       (body : Array (stmt SourceRange))
                       (decorators : Array (expr SourceRange))
                       (returns : Option (expr SourceRange))
                       (fieldAssigns : Bool := false) : PySpecM FunctionDecl := do
  let scheme := Native.methodScheme (Decorators.functionParamNames arguments)
  let mut overload : Bool := false
  let mut nativeBundle : Native.MethodBundle := scheme.init
  -- The native scheme absorbs `@requires` etc.; anything it declines (e.g.
  -- `@overload`) falls through to the existing value-resolution path.
  for pyd in decorators do
    let absorbed ←
      match Decorators.DecoratorForm.ofExpr? pyd with
      | some form =>
        rejectUnreadArguments form
        match ← scheme.absorb form nativeBundle with
        | some bundle' => nativeBundle := bundle'; pure true
        | none => pure false
      | none => pure false
    unless absorbed do
      let (success, d) ← runChecked <| pySpecValue pyd
      if success then
        match d with
        | .typingOverload => overload := true
        | _ => specError pyd.ann s!"Decorator {repr d} not supported."

  let .mk_arguments _ ⟨_, posonly⟩ ⟨_, posArgs⟩ ⟨_, vararg⟩ ⟨_, kwonly⟩ ⟨_, kw_defaults⟩ ⟨_, kwarg⟩ ⟨_, defaults⟩ := arguments
  if posonly.size > 0 then
    specError fnLoc s!"{funName}: positional-only parameters are not supported"
    return default
  if vararg.isSome then
    specError fnLoc s!"{funName}: *args is not supported"
    return default
  let argc := posArgs.size

  let .up defaults_bnd ←
    if h : defaults.size ≤ posArgs.size then
      pure <| PULift.up.{1, 0} h
    else
      specError fnLoc s!"internal: bad index"; return default

  let .isTrue kw_bnd := decideProp (kwonly.size = kw_defaults.size)
    | specError fnLoc s!"Keyword only arguments must have defaults."; return default
  let min_default := argc - defaults.size
  let isMethod := className.isSome
  if isMethod ∧ argc = 0 then
    specError fnLoc "Method expecting self argument"
  let mut usedNames : Std.HashSet String := {}
  let mut specArgs : Array Arg := .emptyWithCapacity argc
  for ⟨i, ib⟩ in Fin.range argc do
    let a := posArgs[i]
    -- Arguments with defaults occur at end
    let d : Option _ :=
      if p : i ≥ min_default then
        some defaults[i - min_default]
      else
        none
    let self_type :=
            match className with
            | some cl => if i = 0 then some cl else none
            | none => none
    let ba ← pySpecArg usedNames self_type a d
    usedNames := usedNames.insert ba.name
    specArgs := specArgs.push ba
  let mut kwSpecArgs : Array Arg := .emptyWithCapacity kwonly.size
  for ⟨i, ib⟩ in Fin.range kwonly.size do
    let a := kwonly[i]
    -- Arguments with defaults occur at end
    let d : Option _ :=
        match kw_defaults[i] with
        | .some_expr _ v => some v
        | .missing_expr _ => none
    let ba ← pySpecArg usedNames none a d
    usedNames := usedNames.insert ba.name
    kwSpecArgs := kwSpecArgs.push ba
  -- Handle **kwargs: store parameter name and type
  let mut kwargsOpt : Option (String × KwargsType) := none
  match kwarg with
  | none => pure ()
  | some kwargArg =>
    let .mk_arg kwargLoc ⟨_, kwargParamName⟩ ⟨_, kwargType⟩ _ := kwargArg
    match kwargType with
    | some typeExpr =>
      let tp ← pySpecType typeExpr
      kwargsOpt := some (kwargParamName, .each tp)
      -- `pySpecType` erases `Unpack`, so read it from the annotation itself: `Unpack[TD]`, or
      -- `typing.Unpack[TD]` through a name that `import typing` binds.
      let unpackName? : PySpecM (Option String) := do
        match typeExpr with
        | .Subscript _ (.Name _ ⟨_, n⟩ (.Load _)) _ _ => return some n
        | .Subscript _ (.Attribute _ (.Name _ ⟨_, m⟩ (.Load _)) ⟨_, a⟩ (.Load _)) _ _ =>
          return if (← get).typingModules.contains m then some s!"{m}.{a}" else none
        | _ => return none
      if let some n ← unpackName? then
        if let some .typingUnpack ← getNameValue? n then
          kwargsOpt := some (kwargParamName, .unpacked tp)
    | none => specError kwargLoc s!"**kwargs requires type annotation"
  let argDecls : ArgDecls :=
    { args := specArgs, kwonly := kwSpecArgs, kwargs := kwargsOpt }
  let returnType : SpecType ←
        match returns with
        | none => pure <| .ident fnLoc .typingAny
        | some tp => pySpecType tp
  -- `@ghost` types resolve here in `PySpecM` (where `pySpecType` lives); their
  -- `init=` expressions are translated below in the assertion monad. Resolve
  -- the type paired with its ghost so name/type/init never drift apart.
  let ghostsWithTypes : Array (Native.RawGhost × Option SpecType) ←
    nativeBundle.ghosts.mapM fun g => do
      return (g, ← withReader ({ · with evaluated := true }) (g.type.mapM pySpecType))
  let unloweredReceiver :=
    if isMethod then specArgs[0]?.map (·.name) else none
  let as ← collectAssertions argDecls returnType <|
      withReader (fun ctx => { ctx with unloweredReceiver }) <| do
    if overload then
      -- The body of an `@overload` stub is not read, so an assert in it, at any depth, would
      -- be dropped.
      if body.any hasAssertIfOrFor then
        let qualName := match className with
          | some cl => s!"{cl}.{funName}"
          | none => funName
        specError fnLoc s!"{qualName}: an @overload stub cannot have assert, if or for \
          statements"
      -- Overload stubs should have `...` as their only body statement, besides the field
      -- assignments of an `__init__` stub.
      let stubBody := if fieldAssigns then body.filter (!· matches .Assign ..) else body
      unless (fieldAssigns && stubBody.isEmpty) || (stubBody.size = 1 &&
             stubBody[0]! matches .Expr _ (.Constant _ (.ConEllipsis _) _)) do
        specWarning fnLoc "overload body is not `...`"
    -- With `fieldAssigns`, the caller reads the top-level assignments as fields and warns on
    -- the others; each can still change what a later assert means, so it taints the function.
    else if fieldAssigns then
      for s in body do
        if s matches .Assign .. then modify ({ · with tainted := true })
        else blockStmts #[s]
    else blockStmts body
    let pushBodies (role : SpecExprRole) (kind : DroppedKind) (bodies : Array (expr SourceRange))
        (store : SpecExpr → SpecAssertionState → SpecAssertionState) : SpecAssertionM Unit :=
      bodies.forM fun body =>
        translateContractBody role kind body fun f => modify (store f)
    pushBodies .preState .requires nativeBundle.requires fun f s =>
      { s with assertions := s.assertions.push { message := #[], formula := f } }
    -- Both post-state forms bind `result` and admit generic `OLD(expr)` reads,
    -- so they share one wrapper that binds `result` in scope.
    withReader (fun ctx => { ctx with
        localTypes := ctx.localTypes.insert Native.resultBinder returnType }) <| do
      pushBodies .postState .ensures nativeBundle.ensures fun f s =>
        { s with postconditions := s.postconditions.push f }
      pushBodies .postState .admit nativeBundle.admitted fun f s =>
        { s with admittedPostconditions := s.admittedPostconditions.push f }
    -- A raising exit has no result; its clauses bind the raised exception instead.
    withReader (fun ctx => { ctx with
        localTypes := ctx.localTypes.insert Native.raisedBinder
          (.ident .none .builtinsException) }) <| do
      pushBodies .postState .admitRaise nativeBundle.raised fun f s =>
        { s with raisedPostconditions := s.raisedPostconditions.push f }
    pushBodies .frame .modifies nativeBundle.modifies fun f s =>
      { s with modifies := s.modifies.push f }
    for (kind, loc) in nativeBundle.extra do
      recordDropped kind loc
    for (g, gtype) in ghostsWithTypes do
      -- CPython evaluates `init=` when it imports the model, but PySpec reads it when the
      -- function is called.
      if let some iE := g.init then
        unless iE matches .Constant .. | .UnaryOp _ (.USub _) (.Constant _ (.ConPos ..) _)
            | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat ..) _) do
          recordDropped .ghostInit iE.ann
      let ginit : Option SpecExpr ←
        match g.init with
        | some iE => translateContractValue? .initializer iE
        | none => pure none
      modify fun s => { s with
        ghosts := s.ghosts.push { name := g.name, type := gtype, init := ginit, loc := g.loc } }

  return {
    loc := fnLoc
    nameLoc := fnLoc
    name := funName
    args := argDecls
    returnType
    isOverload := overload
    preconditions := as.assertions
    postconditions := as.postconditions
    admittedPostconditions := as.admittedPostconditions
    raisedPostconditions := as.raisedPostconditions
    modifies := as.modifies
    ghosts := as.ghosts
    dropped := as.dropped
  }

/-- The names of PySpec's own forms, such as `@requires(...)` and `ghost(...)`, which PySpec
recognizes by name. -/
def nativeFormNames : Array String :=
  #["requires", "ensures", "admit", "admit_raise", "modifies", "ghost", "invariant", "exhaustive"]

/-- Reject a binding of one of `nativeFormNames`, or of `Exception`, which a class base reads as
the builtin: PySpec would still read the name its own way, although CPython would use the
model's binding. -/
def checkNativeBinding (loc : SourceRange) (scope : String) (name : String) : PySpecM Unit := do
  if nativeFormNames.contains name then
    specError loc s!"{scope} binds '{name}', which PySpec reads only as its own '{name}' form; \
      a model can't bind this name"
  else if name == "Exception" then
    specError loc s!"{scope} binds 'Exception', which PySpec reads as the builtin in a class's \
      bases; a model can't bind this name"

/-- The expressions of the class-body statement `s` that CPython evaluates in the class body,
and that PySpec reads at module level: annotations, default values, decorators and bases. -/
def classScopeExprs (s : stmt SourceRange) : Array (expr SourceRange) :=
  let argExprs (a : arguments SourceRange) : Array (expr SourceRange) :=
    let .mk_arguments _ ⟨_, posonly⟩ ⟨_, pos⟩ ⟨_, vararg⟩ ⟨_, kwonly⟩ ⟨_, kwDefaults⟩ ⟨_, kwarg⟩
      ⟨_, defaults⟩ := a
    let params := posonly ++ pos ++ kwonly ++ vararg.toArray ++ kwarg.toArray
    let annotations := params.filterMap fun p => let .mk_arg _ _ ⟨_, t⟩ _ := p; t
    let kwDefaults := kwDefaults.filterMap fun
      | .some_expr _ v => some v
      | .missing_expr _ => none
    annotations ++ defaults ++ kwDefaults
  match s with
  | .AnnAssign _ _ annotation _ _ => #[annotation]
  | .FunctionDef _ _ args _ ⟨_, decorators⟩ ⟨_, returns⟩ _ _ =>
    decorators ++ argExprs args ++ returns.toArray
  | .ClassDef _ _ ⟨_, bases⟩ ⟨_, keywords⟩ _ ⟨_, decorators⟩ _ =>
    decorators ++ bases ++ keywords.map (·.value)
  | _ => #[]

/-- The literal of a class field's value: an int, bool, float or `None`, a number possibly
negated. -/
def fieldLiteral? (e : expr SourceRange) : Option SpecExpr :=
  match e with
  | .Constant loc (.ConPos _ ⟨_, n⟩) _ => some (.intLit (Int.ofNat n) loc)
  | .Constant loc (.ConNeg _ ⟨_, n⟩) _ => some (.intLit (Int.negOfNat n) loc)
  | .UnaryOp loc (.USub _) (.Constant _ (.ConPos _ ⟨_, n⟩) _) => some (.intLit (Int.negOfNat n) loc)
  | .Constant loc (.ConFloat _ ⟨_, f⟩) _ => some (.floatLit f loc)
  | .UnaryOp loc (.USub _) (.Constant _ (.ConFloat _ ⟨_, f⟩) _) => some (.floatLit s!"-{f}" loc)
  | .Constant loc (.ConTrue _) _ => some (.boolLit true loc)
  | .Constant loc (.ConFalse _) _ => some (.boolLit false loc)
  | .Constant loc (.ConNone _) _ => some (.noneLit loc)
  | _ => none

/-! ### Private names

In a class body, CPython renames a private name, `__x` in the class `C`, to `_C__x`: in names,
attribute names, `def`, `class` and parameter names, annotations and defaults, also inside the
body's functions and lambdas. It doesn't rename string constants, the keyword names of a call, or
the body of a nested class, which renames with its own class name. PySpec reads every name as
written, so it rejects each one that CPython would rename. -/

/-- `n` at `loc`, if CPython renames it in the class `cls`. -/
private def privateAt (cls : String) (n : String) (loc : SourceRange) :
    Array (String × SourceRange) :=
  if StrataPython.Dyn.PyScope.mangle (some cls) n != n then #[(n, loc)] else #[]

mutual

/-- The names in `e` that CPython renames in the class `cls`. -/
private partial def exprPrivateNames (cls : String) (e : expr SourceRange) :
    Array (String × SourceRange) :=
  let go := exprPrivateNames cls
  let all (es : Array (expr SourceRange)) := es.flatMap go
  let comps (gens : Array (comprehension SourceRange)) := gens.flatMap fun
    | .mk_comprehension _ target iter ⟨_, ifs⟩ _ => go target ++ go iter ++ all ifs
  match e with
  | .BoolOp _ _ ⟨_, values⟩ => all values
  | .NamedExpr _ target value => go target ++ go value
  | .BinOp _ l _ r => go l ++ go r
  | .UnaryOp _ _ operand => go operand
  | .Lambda _ args body => argsPrivateNames cls args ++ go body
  | .IfExp _ test body orelse => go test ++ go body ++ go orelse
  | .Dict _ ⟨_, keys⟩ ⟨_, values⟩ =>
    keys.flatMap (fun | .some_expr _ k => go k | .missing_expr _ => #[]) ++ all values
  | .Set _ ⟨_, elts⟩ | .Tuple _ ⟨_, elts⟩ _ | .List _ ⟨_, elts⟩ _ => all elts
  | .ListComp _ elt ⟨_, gens⟩ | .SetComp _ elt ⟨_, gens⟩ | .GeneratorExp _ elt ⟨_, gens⟩ =>
    go elt ++ comps gens
  | .DictComp _ key value ⟨_, gens⟩ => go key ++ go value ++ comps gens
  | .Await _ inner | .YieldFrom _ inner => go inner
  | .Yield _ ⟨_, value⟩ => value.elim #[] go
  | .Compare _ left _ ⟨_, comparators⟩ => go left ++ all comparators
  | .Call _ func ⟨_, args⟩ ⟨_, kwargs⟩ =>
    go func ++ all args ++ kwargs.flatMap fun | .mk_keyword _ _ v => go v
  | .FormattedValue _ value _ ⟨_, fmtSpec⟩ => go value ++ fmtSpec.elim #[] go
  | .Interpolation _ value _ _ ⟨_, fmtSpec⟩ => go value ++ fmtSpec.elim #[] go
  | .JoinedStr _ ⟨_, values⟩ | .TemplateStr _ ⟨_, values⟩ => all values
  | .Constant .. => #[]
  | .Attribute loc value ⟨_, attr⟩ _ => go value ++ privateAt cls attr loc
  | .Subscript _ value slice _ => go value ++ go slice
  | .Starred _ value _ => go value
  | .Name loc ⟨_, n⟩ _ => privateAt cls n loc
  | .Slice _ ⟨_, lower⟩ ⟨_, upper⟩ ⟨_, step⟩ =>
    lower.elim #[] go ++ upper.elim #[] go ++ step.elim #[] go

/-- The parameter names, annotations and defaults in `args` that CPython renames in `cls`. -/
private partial def argsPrivateNames (cls : String) (args : arguments SourceRange) :
    Array (String × SourceRange) :=
  let arg : arg SourceRange → Array (String × SourceRange)
    | .mk_arg loc ⟨_, n⟩ ⟨_, ann⟩ _ => privateAt cls n loc ++ ann.elim #[] (exprPrivateNames cls)
  match args with
  | .mk_arguments _ ⟨_, posonly⟩ ⟨_, posArgs⟩ ⟨_, vararg⟩ ⟨_, kwonly⟩ ⟨_, kwDefaults⟩ ⟨_, kwarg⟩
      ⟨_, defaults⟩ =>
    (posonly ++ posArgs ++ kwonly).flatMap arg ++ vararg.elim #[] arg ++ kwarg.elim #[] arg ++
      kwDefaults.flatMap (fun | .some_expr _ d => exprPrivateNames cls d | .missing_expr _ => #[])
      ++ defaults.flatMap (exprPrivateNames cls)

/-- The names in the statement `s` of the class `cls`'s body, or of a method's body, that CPython
renames. A nested class contributes its name and its header, not its body. A statement kind that
PySpec rejects, in a class body or in a method body, contributes nothing. -/
private partial def stmtPrivateNames (cls : String) (s : stmt SourceRange) :
    Array (String × SourceRange) :=
  let go := exprPrivateNames cls
  let body (ss : Array (stmt SourceRange)) := ss.flatMap (stmtPrivateNames cls)
  match s with
  | .FunctionDef loc ⟨_, n⟩ args ⟨_, b⟩ ⟨_, decorators⟩ ⟨_, returns⟩ _ _ =>
    privateAt cls n loc ++ argsPrivateNames cls args ++ decorators.flatMap go ++
      returns.elim #[] go ++ body b
  | .ClassDef loc ⟨_, n⟩ ⟨_, bases⟩ ⟨_, keywords⟩ _ ⟨_, decorators⟩ _ =>
    privateAt cls n loc ++ bases.flatMap go ++ keywords.flatMap (fun | .mk_keyword _ _ v => go v)
      ++ decorators.flatMap go
  | .AnnAssign _ target annotation ⟨_, value⟩ _ => go target ++ go annotation ++ value.elim #[] go
  | .Assign _ ⟨_, targets⟩ value _ => targets.flatMap go ++ go value
  | .Expr _ value => go value
  | .Assert _ test ⟨_, msg⟩ => go test ++ msg.elim #[] go
  | .If _ test ⟨_, b⟩ ⟨_, orelse⟩ => go test ++ body b ++ body orelse
  | .For _ target iter ⟨_, b⟩ ⟨_, orelse⟩ _ => go target ++ go iter ++ body b ++ body orelse
  | .Return _ ⟨_, value⟩ => value.elim #[] go
  | .Raise _ ⟨_, exc⟩ ⟨_, cause⟩ => exc.elim #[] go ++ cause.elim #[] go
  | _ => #[]

end

/-- Resolve an array of base class expressions into PythonIdents. -/
private def resolveBaseClasses (bases : Array (expr SourceRange))
    : PySpecM (Array PythonIdent) := do
  let mut result : Array PythonIdent := #[]
  for base in bases do
    match base with
    | .Name _ ⟨_, name⟩ _ =>
      if name == "Exception" then
        result := result.push .builtinsException
      else
        match ← getNameValue? name with
        | some (.typeValue tp) =>
          match tp.asIdent with
          | some pyIdent =>
            result := result.push pyIdent
          | none =>
            specError base.ann s!"Unknown base class '{name}'"
        | _ =>
          specError base.ann s!"Unknown base class '{name}'"
    | _ => specError base.ann s!"Unsupported base class expression"
  return result

/-- A class's decorators: whether `@exhaustive` is among them, and its `@invariant`s.
    `@exhaustive` is a bare structural marker; `@invariant(lambda b: …)` goes to the native
    class scheme. Everything else is an error. -/
def classDecorators (decorators : Array (expr SourceRange)) :
    PySpecM (Bool × Native.ClassBundle) := do
  let classScheme := Native.classScheme
  let mut isExhaustive := false
  let mut classBundle : Native.ClassBundle := classScheme.init
  for cd in decorators do
    match Decorators.DecoratorForm.ofExpr? cd with
    | none => specError cd.ann "Unsupported class decorator expression."
    | some form =>
      rejectUnreadArguments form
      if !form.isCall && form.name == "exhaustive" && form.qualifier == none then
        isExhaustive := true
      else
        match ← classScheme.absorb form classBundle with
        | some b => classBundle := b
        | none => specError cd.ann s!"Class decorator @{form.display} not supported."
  return (isExhaustive, classBundle)

/-- Read the body of the class `className`. `moduleBound` holds the names that the module bound
before the class statement, and `preBound` the names of this class and of the classes around it
that had a binding before their class statement. -/
partial def pySpecClassBody (loc : SourceRange) (className : String)
    (bases : Array PythonIdent)
    (body : Array (stmt StrataDDM.SourceRange))
    (classInvariants : Array Native.RawInvariant := #[])
    (moduleBound : Std.HashSet String := {}) (preBound : Std.HashSet String := {}) :
    PySpecM ClassDef := do
  for stmt in body do
    for (n, nloc) in stmtPrivateNames className stmt do
      specError nloc s!"the class body of {className} uses the private name '{n}', which \
        CPython renames to '{StrataPython.Dyn.PyScope.mangle (some className) n}'"
  let mut usedNames : Std.HashSet String := {}
  let mut fields : Array ClassField := #[]
  -- The class of each field that an `__init__` assignment declares.
  let mut initFieldClasses : Std.HashMap String String := {}
  let mut classVars : Array ClassVariable := #[]
  let mut subclasses : Array ClassDef := #[]
  let mut methods : Array FunctionDecl := #[]
  -- The names that the class body has bound so far.
  let mut bodyBound : Std.HashSet String := {}
  for stmt in body do
    let bound : Option String := match stmt with
      | .FunctionDef _ ⟨_, n⟩ .. | .ClassDef _ ⟨_, n⟩ .. => some n
      | .Assign _ ⟨_, #[.Name _ ⟨_, n⟩ _]⟩ _ _ => some n
      | .AnnAssign _ (.Name _ ⟨_, n⟩ _) _ ⟨_, some _⟩ _ => some n
      | _ => none
    if let some n := bound then checkNativeBinding stmt.ann s!"the class body of {className}" n
    -- CPython evaluates these expressions in the class body, where they read the body's own
    -- bindings, but PySpec reads their names at module level.
    for e in classScopeExprs stmt do
      let names := stringAnnotationNames e (collectNames e {})
      for n in names.toList do
        if bodyBound.contains n then
          specError e.ann s!"the class body of {className} reads '{n}', which it binds itself; \
            PySpec reads the module's '{n}' instead"
        -- The name of a class whose statement is still running reads the binding that the name
        -- had before it, but PySpec reads the class. A quoted name stays a string in CPython.
        else if preBound.contains n && (collectNames e {}).contains n then
          specError e.ann s!"the class body of {className} reads '{n}', which CPython reads as \
            the '{n}' bound before the class statement; write \"{n}\" to name the class"
    if let some n := bound then bodyBound := bodyBound.insert n
    match stmt with
    | .Expr _ (.Constant ..) => pure () -- a constant runs no code; a docstring only sets `__doc__`
    | .Expr _ _ =>
      specError stmt.ann s!"an expression statement in the class body of {className} is not \
        supported, because it may change what the model means; only a constant is allowed"
    | .AnnAssign _ target annotation ⟨_, value⟩ _ =>
      match target with
      | .Name _ ⟨_, fieldName⟩ _ =>
        let fieldType ← pySpecType annotation
        -- Any value other than a literal may run code when the class is created.
        let lit ← match value with
          | none => pure none
          | some v => match fieldLiteral? v with
            | some l => pure (some l)
            | none =>
              specError v.ann s!"the value of the field {fieldName} of {className} is not \
                supported; only an int, bool, float or None literal is allowed"
              pure none
        fields := fields.push
          { name := fieldName, type := fieldType, source := .body lit, loc := stmt.ann }
      | _ => specError stmt.ann s!"Unsupported field target"
    | .ClassDef innerLoc ⟨_, innerClassName⟩ ⟨_, innerBases⟩ ⟨_, innerKeywords⟩ ⟨_, innerStmts⟩
                ⟨_, innerDecorators⟩ ⟨_, innerTypeParams⟩ =>
      if innerKeywords.size > 0 then
        specError innerLoc s!"{innerClassName}: class keywords, such as metaclass=, are not supported"
        continue
      if innerTypeParams.size > 0 then
        specError innerLoc s!"{innerClassName}: type parameters are not supported"
        continue
      let (innerExhaustive, innerBundle) ← classDecorators innerDecorators
      let innerBaseIdents ← resolveBaseClasses innerBases
      -- PySpec reads a nested class's bare name at module level, as CPython does, so only the
      -- names of the classes around it carry over.
      let innerDef ← pySpecClassBody innerLoc innerClassName innerBaseIdents innerStmts
        innerBundle.invariants moduleBound preBound
      subclasses := subclasses.push { innerDef with exhaustive := innerExhaustive }
    | .Assign _ ⟨_, targets⟩ value _typeAnn =>
      if h : targets.size = 1 then
        match targets[0], value with
        | .Name _ ⟨_, varName⟩ _, .Name _ ⟨_, varValue⟩ _ =>
          classVars := classVars.push { name := varName, value := varValue, loc := stmt.ann }
        | _, _ => specError stmt.ann s!"Unsupported class variable assignment"
      else
        specError stmt.ann s!"Only single target expected in class variable"
    | .Pass .. => pure ()       -- Skip pass statements
    | .FunctionDef loc ⟨_, name⟩  args ⟨_, body⟩ ⟨_, decorators⟩ ⟨_, returns⟩
                   ⟨_, type_comment⟩ ⟨_, type_params⟩ =>
      if type_comment.isSome then
        specWarning loc "FunctionDef: type_comment not supported"
      if type_params.size > 0 then
        specError loc s!"{name}: type parameters are not supported"
        continue
      let isInit := name == "__init__"
      if isInit then
        -- Each `self.f = self._C()` in `__init__` declares the field `f` of type `_C`.
        for initStmt in body do
          match initStmt with
          | .Assign _ ⟨_, targets⟩ value _ =>
            if h : targets.size = 1 then
              match targets[0] with
              | .Attribute _ (.Name _ ⟨_, "self"⟩ (.Load _)) ⟨_, fieldName⟩ (.Store _) =>
                -- Try to resolve type from self._ClassName() pattern
                match value with
                | .Call _ (.Attribute _ (.Name _ ⟨_, "self"⟩ (.Load _))
                    ⟨_, innerClsName⟩ (.Load _)) _ _ =>
                  let pyIdent := (← read).currentModule.mkIdent innerClsName
                  let f : ClassField := {
                    name := fieldName,
                    type := .ident loc pyIdent #[],
                    source := .init s!"{innerClsName}()", loc := initStmt.ann }
                  -- Several `__init__` stubs (`@overload`) may assign the field: it is
                  -- declared once, and the assignments must agree on its class.
                  match initFieldClasses[fieldName]? with
                  | none =>
                    fields := fields.push f
                    initFieldClasses := initFieldClasses.insert fieldName innerClsName
                  | some prev =>
                    if prev != innerClsName then
                      specError initStmt.ann
                        s!"{className}.__init__ assigns self.{fieldName} both \
                          {prev}() and {innerClsName}()"
                | _ =>
                  specWarning initStmt.ann
                    s!"unsupported __init__ assignment value for self.{fieldName}"
              | _ => specWarning initStmt.ann "unsupported __init__ assignment target"
            else
              specWarning initStmt.ann "unsupported __init__ multi-target assignment"
          | _ => pure ()
      -- `__init__` is read like any other method, except for its top-level assignments:
      -- the loop above reads each `self.f = self._C()` as a field and warns on the others.
      let d ← pySpecFunctionArgs (className := some className) loc name args
                                 body decorators returns (fieldAssigns := isInit)
      -- A class defines each method name at most once without `@overload`; it may
      -- have any number of `@overload` stubs of that name.
      unless d.isOverload do
        if name ∈ usedNames then
          specError loc s!"{className}.{name} is already defined"
        usedNames := usedNames.insert name
      methods := methods.push d
    | _ =>
      specError stmt.ann s!"Unknown class statement {stmt}"
  -- Translate `@invariant` predicate bodies via the assertion translator with
  -- field access on, so `self.<field>` becomes a `getIndex` read.
  let invSt ← collectAssertions { args := #[], kwonly := #[] }
      (.ident loc .typingAny) <| do
    for inv in classInvariants do
      modify ({ · with unfaithful := false })
      let formula ← translateContractValue? .invariant inv.body
      -- An invariant that PySpec reads unfaithfully is kept as its source text alone.
      let formula := if (← get).unfaithful then none else formula
      let source ← sourceText inv.lambdaLoc
      let entry : ClassInvariant := { source, binder := inv.binder, formula, loc := inv.lambdaLoc }
      modify fun s => { s with invariants := s.invariants.push entry }
  let invariants := invSt.invariants
  return {
    loc := loc
    name := className
    bases := bases
    fields := fields
    classVars := classVars
    subclasses := subclasses
    methods := methods
    invariants := invariants
  }

def translateImportFrom (mod : ModuleName) (types : Std.HashMap String SpecValue)
      (names : Array (alias SourceRange)) : PySpecM Unit := do
  -- Check if module is a builtin (in prelude) - if so, don't generate extern declarations
  let isBuiltinModule := mod ∈ preludeSig.rank
  for a in names do
    let name := a.name
    match types[name]? with
    | none =>
      specError a.ann s!"{name} is not defined in module {mod}."
    | some tpv =>
      let asname := a.asname.getD name
      setNameValue asname tpv
      -- Generate extern declaration for imported types (but not for builtin modules)
      if !isBuiltinModule then
        if let .typeValue _ := tpv then
          pushSignature (.externTypeDecl asname (mod.mkIdent name))

def getModifiedTime (f : System.FilePath) : IO IO.FS.SystemTime := do
  let md ← f.metadata
  pure <| md.modified

/--
Create a value map for module from signatures.
-/
def signatureValueMap (mod : ModuleName) (sigs : Array Signature) : Std.HashMap String SpecValue :=
  let addType (m : Std.HashMap String SpecValue) (sig : Signature) :=
        match sig with
        | .classDef d =>
          m.insert d.name (.typeValue (.ident d.loc (mod.mkIdent d.name)))
        | .typeDef d =>
          m.insert d.name (.typeValue (.ident d.loc (mod.mkIdent d.name)))
        | .externTypeDecl name source =>
          m.insert name (.typeValue (.ident default source))
        | .functionDecl .. => m
        -- A module ghost defines no type/value name, so it contributes nothing.
        | .ghostDecl .. => m
  sigs.foldl (init := {}) addType

def checkOverloadBody (stmt : stmt SourceRange) : PySpecM Unit := do
  match stmt with
  | .Expr _ (.Constant _ (.ConEllipsis _) _) => pure ()
  | _ => specError stmt.ann s!"Expected ellipsis"


public def isNewer (path : System.FilePath) (existing : IO.FS.Metadata) : BaseIO Bool := do
  match ← path.metadata |>.toBaseIO with
    | .ok strataMetadata =>
      pure <| strataMetadata.modified > existing.modified
    | .error _ =>
      pure false

/-- Resolve a possibly-relative module name to an absolute one.
    For level-N relative imports, drops (N-1) components from the current
    module prefix and prepends the remainder.  E.g. `from ..X import Y`
    (level 2) in package `a.b.c` resolves to `a.b.X`. -/
def resolveRelativeModuleName (loc : SourceRange) (relName : String) (level : Int)
    : PySpecM ModuleName := do
  let some m := ModuleName.ofString? relName
    | specError loc s!"Invalid module name {relName}"
      return default
  if level == 0 then
    return m
  let some pfx := (←read).currentModulePrefix
    | specError loc "Cannot use a relative import from a top-level module with no package"
      return default
  let drop := level.toNat - 1
  let some base := pfx.parent (n := drop)
    | specError loc <|
        s!"Relative import (level {level}) goes beyond the top-level package; " ++
        s!"the current module is only {pfx.components.size} package level(s) deep"
      return default
  return base ++ m

/-- Whether a module-level statement is a bare `ghost(...)` declaration call. -/
private def moduleGhostForm? (s : stmt StrataDDM.SourceRange)
    : Option Decorators.DecoratorForm :=
  match s with
  | .Expr _ value =>
    match Decorators.DecoratorForm.ofExpr? value with
    | some form =>
      if form.qualifier == none && form.isCall && form.name == "ghost" then
        some form
      else
        none
    | none => none
  | _ => none

/-- The name bindings one import statement contributed. -/
private def importDelta (before : Std.HashMap String SpecValue)
    (explicit : Array String) : PySpecM (Array (String × SpecValue)) := do
  let after := (←get).nameMap
  let mut caps : Array (String × SpecValue) := #[]
  for (k, v) in after do
    if !before.contains k then
      caps := caps.push (k, v)
  for n in explicit do
    if !caps.any (·.1 == n) then
      if let some v := after[n]? then
        caps := caps.push (n, v)
  return caps

/-- The names that the statement `s` binds in its scope: its imports' names, a `def` or
`class` name, assignment targets, walrus targets, and the target of an annotated assignment
with a value. A field without a value, `x: int`, binds nothing. -/
private def stmtBoundNames (s : stmt StrataDDM.SourceRange) : Std.HashSet String :=
  match s with
  | .Import _ ⟨_, names⟩ => names.foldl (init := {}) fun acc a =>
    acc.insert (a.asname.getD (a.name.takeWhile (· != '.')).toString)
  | .ImportFrom _ _ ⟨_, names⟩ _ => names.foldl (init := {}) fun acc a =>
    acc.insert (a.asname.getD a.name)
  | .ClassDef _ ⟨_, n⟩ .. | .FunctionDef _ ⟨_, n⟩ .. => ({} : Std.HashSet String).insert n
  | .Assign _ ⟨_, targets⟩ value _ =>
    collectWalrusNames value (targets.foldl (init := {}) fun acc t => collectBoundNames t acc)
  | .AnnAssign _ target _ ⟨_, some value⟩ _ => collectWalrusNames value (collectBoundNames target {})
  | .Expr _ value => collectWalrusNames value {}
  | _ => {}

/-- What a typing import binds each name to: `typing` itself, or `typing.X`. -/
private def typingImports (s : stmt StrataDDM.SourceRange) : Array (String × String) :=
  match s with
  | .Import _ ⟨_, names⟩ =>
    names.filterMap fun a => if a.name == "typing" then some (a.asname.getD "typing", "typing") else none
  | .ImportFrom _ ⟨_, some ⟨_, "typing"⟩⟩ ⟨_, names⟩ ⟨_, level⟩ =>
    if (level.map (·.value)).getD 0 == 0 then
      names.map fun a => (a.asname.getD a.name, s!"typing.{a.name}")
    else #[]
  | _ => #[]

/-- PySpec reads each name that `import typing` or `from typing import ...` binds as that
import's meaning, wherever the name appears. So any other binding of such a name, before or
after the import, at the module's top level or in a class body, rejects the model: CPython would
see the other binding. Repeating the same typing import is not another binding, and neither is a
field without a value. Bindings inside function bodies don't count. -/
private partial def checkTypingRebinds (body : Array (stmt StrataDDM.SourceRange)) :
    PySpecM Unit := do
  let mut typingNames : Std.HashMap String String := {}
  for s in body do
    for (n, target) in typingImports s do
      unless typingNames.contains n do typingNames := typingNames.insert n target
  modify fun st => { st with
    typingModules := typingNames.fold (init := {}) fun acc n tgt =>
      if tgt == "typing" then acc.insert n else acc }
  if typingNames.isEmpty then return
  let other (s : stmt StrataDDM.SourceRange) (n : String) : PySpecM Unit :=
    specError s.ann s!"'{n}' has another binding than its typing import; PySpec reads it only as the import"
  for s in body do
    match s with
    | .Import _ ⟨_, names⟩ =>
      -- Each alias on its own: `import typing as t, os as t` binds `t` twice.
      for a in names do
        let n := a.asname.getD (a.name.takeWhile (· != '.')).toString
        if let some target := typingNames[n]? then
          unless a.name == "typing" && target == "typing" do other s n
    | .ImportFrom _ ⟨_, pyModule⟩ ⟨_, names⟩ ⟨_, level⟩ =>
      let fromTyping := pyModule.map (·.val) == some "typing" && (level.map (·.value)).getD 0 == 0
      for a in names do
        let n := a.asname.getD a.name
        if let some target := typingNames[n]? then
          unless fromTyping && target == s!"typing.{a.name}" do other s n
    | _ =>
      for n in stmtBoundNames s do
        if typingNames.contains n then other s n
  -- A class body's bindings shadow a typing name in the annotations of that body.
  let rec classBodies (stmts : Array (stmt StrataDDM.SourceRange)) : PySpecM Unit := do
    for s in stmts do
      if let .ClassDef _ _ _ _ ⟨_, inner⟩ _ _ := s then
        for c in inner do
          for n in stmtBoundNames c do
            if typingNames.contains n then
              specError c.ann s!"'{n}' is bound in a class body; PySpec reads it only as the typing import"
        classBodies inner
  classBodies body

mutual

/--
Resolves a Python module by name, returning a map of exported identifiers to
their spec values. Loads either from cached PySpec files or by parsing the
Python source if not in cache.
-/
partial def resolveModule (loc : SourceRange) (mod : ModuleName) :
    PySpecM (Std.HashMap String SpecValue) := do
  let (pythonFile, modPath) ←
        match ← (←read).readModule mod |>.toBaseIO with
        | .ok (path, isInit) =>
          pure (path, ModuleName.ModuleOfPath.mk mod isInit)
        | .error msg =>
          specError loc msg
          return default
  -- Build the output directory for cached .pyspec.st.ion files by mirroring
  -- the module's directory components under the root strata output directory.
  -- E.g., module "service.module" with root "out/" → "out/service/".
  let strataDir := mod.foldlDirs (init := (←read).strataDir) (· / ·)
  let strataFile := strataDir / mod.strataFileName

  let .ok pythonMetadata ← pythonFile.metadata |>.toBaseIO
    | specError loc s!"Could not get file mod time."; return default

  let useStrata : Bool ← isNewer strataFile pythonMetadata
    -- If Strata is newer use it.
  if useStrata then
    match ← readDDM strataFile |>.toBaseIO with
    | .ok sigs =>
      logEvent importEvent s!"Imported {mod} from PySpec file"
      return signatureValueMap mod sigs
    | .error msg =>
      specError loc s!"Could not load Strata file: {msg}"
      return default

  let pythonCmd := (←read).pythonCmd
  let dialectFile := (←read).dialectFile
  let options := { PythonToStrataOptions.ofEventSet (←read).eventSet with env := (←read).pythonEnv }
  let commands ←
    match ← pythonToStrata (pythonCmd := pythonCmd) (options := options)
      dialectFile pythonFile |>.toBaseIO with
    | .ok r => pure r
    | .error msg =>
      specError loc msg
      return default
  let errorCount := (←get).errors.size
  let warningCount := (←get).warnings.size
  let ctx := { (←read) with
    pythonFile := pythonFile
    currentModule := mod
    currentModulePrefix := modPath |>.modulePrefix?
  }
  -- This does state shuffling to ensure warnings and errors maintain
  -- a reference count of 1 (for destructive updates).
  let s := ←get
  set { s with errors := #[], warnings := #[] }
  let initState : PySpecState := { errors := s.errors, warnings := s.warnings }
  let (sigs, t) ← translateModuleAux commands |>.run ctx |>.run initState
  let newWarnings := t.warnings.size - warningCount
  modify fun s => { s with errors := t.errors, warnings := t.warnings }
  if t.errors.size > errorCount then
    return default
  let warnMsg := if newWarnings > 0 then s!" ({newWarnings} warning(s))" else ""
  logEvent importEvent s!"Imported {mod}{warnMsg}"

  if let .error msg ← IO.FS.createDirAll strataDir |>.toBaseIO then
    specError loc s!"Could not create directory {strataDir}:  {msg}"
    return default

  if let .error msg ← writeDDM strataFile sigs |>.toBaseIO then
    specError loc s!"Could not write file {strataFile}:  {msg}"
    return default

  return signatureValueMap mod sigs

partial def parseAndResolveModule (loc : SourceRange) (mod : ModuleName)
    : PySpecM (Option (Std.HashMap String SpecValue)) := do
  match (←get).typeSigs.rank[mod]? with
  | some types =>
    -- CPython imports a module of the search path in place of the standard one.
    if mod ∈ preludeSig.rank && toString mod != "builtins" then
      if let some path ← shadowingFile? (←read) mod then
        specError loc s!"the search path has the module {path}, which CPython imports in place \
          of the standard '{mod}'; PySpec reads only the standard '{mod}'"
    return types
  | none =>
    let (success, r) ← runChecked <| resolveModule loc mod
    let r := if success then some r else none
    modify fun s => { s with typeSigs := s.typeSigs.insert mod r }
    return r

/-- Resolve a module and register its exports under `"{asname}.{name}"`.
    If resolution fails, register `asname` as an opaque extern type. -/
partial def resolveAndRegisterModule (loc : SourceRange)
    (mod : ModuleName) (asname : String) : PySpecM Unit := do
  if let some types ← parseAndResolveModule loc mod then
    for (name, tpv) in types do
      setNameValue s!"{asname}.{name}" tpv
  else
    let source := mod.mkIdent asname
    let tpv : SpecValue := .typeValue (.ident loc source)
    setNameValue asname tpv
    pushSignature (.externTypeDecl asname source)

/-- Handle a bare `import module` statement by resolving the module and
    registering its exported names under the qualified `module.name` pattern. -/
partial def translateImport (loc : SourceRange)
    (names : Array (alias SourceRange)) : PySpecM Unit := do
  for a in names do
    let asname := a.asname.getD a.name
    match ModuleName.ofString? a.name with
    | .some mod => resolveAndRegisterModule loc mod asname
    | none => specError loc s!"Invalid module name {a.name}"

/-- Handle a `from [..] module import name` statement. Supports absolute
    imports (level 0) and multi-level relative imports (level ≥ 1).
    `pyModule` is the module string (already unwrapped from the annotation).
    `level` is the raw import level from the AST. -/
partial def translateImportFromStmt (loc : SourceRange)
    (pyModule : Option (Ann String SourceRange))
    (names : Array (alias SourceRange))
    (level : Option (int SourceRange)) : PySpecM Unit := do

  let lvl := match level with
    | some lvlE => lvlE.value
    | none => 0

  match pyModule with
  | some ⟨_, relMod⟩ =>
    -- from X import Y  (level 0) or  from .X import Y  (level 1)
    let mod ← resolveRelativeModuleName loc relMod lvl
    if let some types ← parseAndResolveModule loc mod then
      translateImportFrom mod types names
    else
      -- Module resolution failed; register imported names as opaque extern
      -- types so that downstream references don't produce unknown-identifier
      -- errors.
      for a in names do
        let name := a.name
        let asname := a.asname.getD name
        let source := mod.mkIdent name
        let tpv : SpecValue := .typeValue (.ident loc source)
        setNameValue asname tpv
        pushSignature (.externTypeDecl asname source)
  | none =>
    -- from . import X — resolve each name as a sibling module and register
    -- its exports under the qualified "name.export" pattern.
    for a in names do
      let relMod := a.name
      let asname := a.asname.getD relMod
      let mod ← resolveRelativeModuleName loc relMod lvl
      resolveAndRegisterModule loc mod asname

/-- Register a module-scope `ghost(...)` declaration. -/
private partial def translateModuleGhost (form : Decorators.DecoratorForm) : PySpecM Unit := do
  let existing := (←get).elements.filterMap fun
    | .ghostDecl g => some g.name
    | _ => none
  let some raw ← Native.parseGhostForm? "ghost" form existing
    | return
  if raw.name == Native.resultBinder then
    specError form.loc
      s!"ghost: name=\"{raw.name}\" collides with the reserved result binder"
    return
  let type? ← withReader ({ · with evaluated := true }) (raw.type.mapM pySpecType)
  let mut init? : Option SpecExpr := none
  let mut initOk := true
  if let some initExpr := raw.init then
    let errorStart := (←get).errors.size
    let translated ← collectAssertions { args := #[], kwonly := #[] }
        (.ident form.loc .typingAny) do
      match ← translateContractValue? .initializer initExpr with
      | some init =>
        modify fun s => { s with ghosts := s.ghosts.push {
          name := raw.name, type := type?, init := some init, loc := raw.loc
        } }
      | none => pure ()
    match translated.ghosts[0]? with
    | some ghost => init? := ghost.init
    | none =>
      initOk := false
      if (←get).errors.size == errorStart then
        specError initExpr.ann
          s!"ghost: initializer for '{raw.name}' could not be translated"
  -- Register even after a bad initializer so duplicate checks stay stable.
  pushSignature (.ghostDecl {
    name := raw.name
    type := type?
    init := if initOk then init? else none
    loc := raw.loc
  })

/-- Source-ordered pre-pass registering imports and module ghosts, so
    contracts can forward-reference a ghost declared later.

    Invariant: ghosts are always emitted before every other signature,
    regardless of source position, because every ghost must be registered
    before any contract can reference one. Safe because consumers bucket
    signatures by kind, not by array order. -/
private partial def preScanModule (body : Array (stmt StrataDDM.SourceRange)) :
    PySpecM (Std.HashMap Nat (Array (String × SpecValue)) ×
      Std.HashMap Nat (Array Signature) × Std.HashSet Nat) := do
  let mut ghostScope : Std.HashMap String SpecValue := {}
  let mut boundNames : Std.HashSet String := {}
  let mut importBinds : Std.HashMap Nat (Array (String × SpecValue)) := {}
  let mut importSigs : Std.HashMap Nat (Array Signature) := {}
  let mut shadowedGhosts : Std.HashSet Nat := {}
  -- Whether a statement other than `from re import compile` binds `compile`.
  let mut compileOther := false
  for h : i in [0:body.size] do
    let stmt := body[i]
    match stmt with
    | .Import loc ⟨_, names⟩ =>
      let before := (←get).nameMap
      let sigsBefore := (←get).elements.size
      translateImport loc names
      -- A resolvable bare import binds qualified names; capture the delta.
      let explicit := names.map fun a =>
        match a.asname with
        | some as_ => as_
        | none => (a.name.takeWhile (· != '.')).toString
      importBinds := importBinds.insert i (← importDelta before explicit)
      importSigs := importSigs.insert i ((←get).elements.extract sigsBefore)
      for bare in explicit do
        boundNames := boundNames.insert bare
        ghostScope := ghostScope.erase bare
      if explicit.contains "compile" then compileOther := true
    | .ImportFrom loc ⟨_, pyModule⟩ ⟨_, names⟩ ⟨_, level⟩ =>
      let before := (←get).nameMap
      let sigsBefore := (←get).elements.size
      translateImportFromStmt loc pyModule names level
      let explicit := names.map fun a => a.asname.getD a.name
      importBinds := importBinds.insert i (← importDelta before explicit)
      importSigs := importSigs.insert i ((←get).elements.extract sigsBefore)
      for a in names do
        boundNames := boundNames.insert (a.asname.getD a.name)
        ghostScope := ghostScope.erase (a.asname.getD a.name)
        if a.asname.getD a.name == "compile" &&
            !(pyModule.map (·.val) == some "re" && a.name == "compile" &&
              (level.map (·.value)).getD 0 == 0) then
          compileOther := true
    | .ClassDef loc ⟨_, className⟩ _ _ _ _ _ =>
      boundNames := boundNames.insert className
      if className == "compile" then compileOther := true
      ghostScope := ghostScope.erase className
      unless ← shouldSkip className do
        ghostScope := ghostScope.insert className
          (.typeValue (.ident loc ((← read).currentModule.mkIdent className) #[]))
    | .FunctionDef _ ⟨_, funName⟩ .. =>
      boundNames := boundNames.insert funName
      if funName == "compile" then compileOther := true
      ghostScope := ghostScope.erase funName
    | .Assign _ ⟨_, targets⟩ value _ =>
      let assignBound := targets.foldl (init := (∅ : Std.HashSet String)) fun acc t =>
        collectBoundNames t acc
      let assignBound := collectWalrusNames value assignBound
      boundNames := assignBound.fold (init := boundNames) fun s n => s.insert n
      if assignBound.contains "compile" then compileOther := true
      -- Rebinding drops the scratch binding first.
      ghostScope := assignBound.fold (init := ghostScope) fun m n => m.erase n
      if let #[.Name _ ⟨_, name⟩ _] := targets then
        let saved ← get
        modify fun s =>
          { s with nameMap := ghostScope.fold (init := s.nameMap) fun m k v => m.insert k v }
        let (success, v) ← runChecked <| pySpecValue value
        set saved
        if success then
          ghostScope := ghostScope.insert name v
    | .Expr _ value =>
      if let some form := moduleGhostForm? stmt then
        if boundNames.contains "ghost" then
          shadowedGhosts := shadowedGhosts.insert i
        else
          let savedNames := (←get).nameMap
          modify fun s =>
            { s with nameMap := ghostScope.fold (init := s.nameMap) fun m k v => m.insert k v }
          rejectUnreadArguments form
          translateModuleGhost form
          modify fun s => { s with nameMap := savedNames }
      -- A walrus target binds at module scope.
      let walrusBound := collectWalrusNames value {}
      boundNames := walrusBound.fold (init := boundNames) fun s n => s.insert n
      if walrusBound.contains "compile" then compileOther := true
      ghostScope := walrusBound.fold (init := ghostScope) fun m n => m.erase n
    | _ => pure ()
  modify fun s => { s with
    moduleBound := if compileOther then boundNames else boundNames.erase "compile" }
  return (importBinds, importSigs, shadowedGhosts)

partial def translate (body : Array (stmt StrataDDM.SourceRange)) : PySpecM Unit := do
  -- Restore `nameMap`: nothing may resolve a name bound only by a later import.
  -- Import-created signatures are also unwound (ghost registrations stay) and
  -- replayed at their own position, so signature order stays source order.
  --
  -- Ghosts are the exception: see the invariant documented on `preScanModule` above.
  let namesBefore := (←get).nameMap
  let sigsBefore := (←get).elements.size
  checkTypingRebinds body
  let (importBinds, importSigs, shadowedGhosts) ← preScanModule body
  modify fun s => { s with
    nameMap := namesBefore
    elements := (s.elements.extract 0 sigsBefore) ++
      ((s.elements.extract sigsBefore).filter fun
        | .ghostDecl _ => true
        | _ => false) }
  -- The names that the module body has bound so far.
  let mut moduleBound : Std.HashSet String := {}
  for h : i in [0:body.size] do
    let stmt := body[i]
    for n in stmtBoundNames stmt do
      checkNativeBinding stmt.ann "the model" n
    let boundBefore := moduleBound
    moduleBound := (stmtBoundNames stmt).fold (init := moduleBound) fun acc n => acc.insert n
    match stmt with
    | .Assign loc ⟨_, targets⟩ value _typeAnn =>
      let (success, v) ← runChecked <| withReader ({ · with evaluated := true }) <| pySpecValue value
      if not success then
        continue
      let .isTrue eq := decideProp (targets.size = 1)
        | specError loc s!"Only single target expected."; continue
      let .Name nameLoc ⟨_, name⟩ _ := targets[0]
        | specError loc s!"Unsupported target {targets[0]}"; continue
      assert! !nameLoc.isNone
      setNameValue name v
      match v with
      | .typeValue tp =>
        recordTypeDef loc name
        let d : TypeDef := {
          loc := loc
          nameLoc := nameLoc
          name := name
          definition := tp
        }
        pushSignature <| .typeDef d
      | _ =>
        specWarning loc s!"skipped non-type Assign ({name})"
    | .Expr _ (.Constant ..) => pure () -- a constant runs no code; a docstring only sets `__doc__`
    | .Expr .. =>
      -- Unshadowed `ghost(...)` forms were registered by the pre-scan. Any other expression,
      -- such as `setattr(typing, "Unpack", dict)` or `1 // 0`, runs code that PySpec doesn't
      -- read.
      if (moduleGhostForm? stmt).isNone || shadowedGhosts.contains i then
        specError stmt.ann "an expression statement at module level is not supported, because \
          it may change what the model means; only a constant or a ghost(...) form is allowed"
    | .FunctionDef loc
                   ⟨_funNameLoc, funName⟩
                   args
                   ⟨bodyLoc, body⟩
                   ⟨decoratorsLoc, decorators⟩
                   ⟨returnsLoc, returns⟩
                   ⟨typeCommentLoc, typeComment⟩
                   ⟨typeParamsLoc, typeParams⟩ =>
      if hasOverloadDecorator decorators = false ∧ (←shouldSkip funName) then
        logEvent "skip" s!"Skipping function {funName}"
        continue
      for (field, fieldLoc) in [("body", bodyLoc), ("decorator list", decoratorsLoc),
          ("return annotation", returnsLoc), ("type comment", typeCommentLoc),
          ("type parameter list", typeParamsLoc)] do
        if !fieldLoc.isNone then
          specError loc s!"internal: the {field} of function {funName} has a source location"
      if typeComment.isSome then
        specError loc s!"{funName}: type comments are not supported"
        continue
      if typeParams.size > 0 then
        specError loc s!"{funName}: type parameters are not supported"
        continue
      let d ← pySpecFunctionArgs (className := none) loc funName args body decorators returns
      pushSignature (.functionDecl d)
    | .Import .. | .ImportFrom .. =>
      -- Replay the pre-scanned bindings and signatures at the import's position.
      for (n, v) in importBinds.getD i #[] do
        setNameValue n v
      for sig in importSigs.getD i #[] do
        if !(sig matches .ghostDecl _) then
          pushSignature sig
    | .ClassDef loc ⟨classNameLoc, className⟩ ⟨_, bases⟩ ⟨_, keywords⟩ ⟨_, stmts⟩ ⟨_, decorators⟩ ⟨_, typeParams⟩ =>
      if ←shouldSkip className then
        logEvent "skip" s!"Skipping class {className}"
        continue
      if !classNameLoc.isNone then
        specError loc s!"internal: the name of class {className} has a source location"
      if keywords.size > 0 then
        specError loc s!"{className}: class keywords, such as metaclass=, are not supported"
        continue
      if typeParams.size > 0 then
        specError loc s!"{className}: type parameters are not supported"
        continue
      let (isExhaustive, classBundle) ← classDecorators decorators
      let baseIdents ← resolveBaseClasses bases
      let (success, _) ← runChecked <| recordTypeDef loc className
      -- Add the class to nameMap so it can be used in forward references
      setNameValue className (.typeValue (.ident loc ((← read).currentModule.mkIdent className) #[]))
      let bound : Std.HashSet String :=
        if builtinNames.contains className || boundBefore.contains className then {className}
        else {}
      let d ← pySpecClassBody loc className baseIdents stmts classBundle.invariants boundBefore
        bound
      let d := { d with exhaustive := isExhaustive }
      if success then
        pushSignature (.classDef d)
    | _ => specError stmt.ann s!"Unknown statement {stmt}"

partial def translateModuleAux (body : Array (stmt StrataDDM.SourceRange))
  : PySpecM (Array Signature) := do
  let ctx ← read
  let start ← IO.monoNanosNow
  translate body
  let s ← get
  for ⟨cl, t⟩ in s.typeReferences do
    if let .unresolved loc := t then
      specError loc s!"Class {cl} not defined."
  let stop ← IO.monoNanosNow
  let elapsedMs := (stop - start) / 1000000
  baseLogEvent ctx.eventSet "perf" s!"translating {ctx.pythonFile}: {elapsedMs}ms"
  return s.elements

end

/-- Translates Python AST statements to PySpec signatures with dependency resolution. -/
def translateModule
    (dialectFile searchPath strataDir pythonFile : System.FilePath)
    (fileMap : Lean.FileMap)
    (body : Array (stmt StrataDDM.SourceRange))
    (currentModule : ModuleName)
    (pythonCmd : String := "python")
    (events : Std.HashSet EventType := {})
    (skipNames : Std.HashSet PythonIdent := {})
    (currentModulePrefix : Option ModuleName := none)
    (pythonEnv : Option (Array (String × Option String)) := none) :
    BaseIO (FileMaps × Array Signature × Array PipelineMessage × Array PipelineMessage) := do
  let fmm : FileMaps := {}
  let fmm := fmm.insert pythonFile fileMap
  let fileMapsRef : IO.Ref FileMaps ← IO.mkRef fmm
  let ctx : PySpecContext := {
    eventSet := events
    skipNames := skipNames
    pythonCmd := pythonCmd
    pythonEnv := pythonEnv
    dialectFile := dialectFile.toString
    baseSearchPath := searchPath
    currentModulePrefix := currentModulePrefix
    fileMapsRef := fileMapsRef
    strataDir := strataDir
    pythonFile := pythonFile
    currentModule := currentModule
  }
  let (res, s) ← translateModuleAux body |>.run ctx |>.run { warnings := #[], errors := #[] }
  let fmm ← fileMapsRef.get
  pure (fmm, res, s.errors, s.warnings)

/-- Translates a Python source file to PySpec signatures. Main entry point for translation. -/
public def translateFile
    (dialectFile strataDir pythonFile searchPath : System.FilePath)
    (moduleName : ModuleName)
    (pythonCmd : String := "python")
    (events : Std.HashSet EventType := {})
    (skipNames : Std.HashSet PythonIdent := {})
    (pythonEnv : Option (Array (String × Option String)) := none)
    : EIO String (Array Signature × Array String) := do
  let mod := moduleName
  -- Compute the package prefix for relative import resolution.
  let modulePrefix : Option ModuleName :=
    if pythonFile.fileName == some "__init__.py" then
      some moduleName
    else
      moduleName.parent
  let contents ←
        match ← IO.FS.readFile pythonFile |>.toBaseIO with
        | .ok b => pure b
        | .error msg =>
          match msg with
          | .inappropriateType .. =>
            throw s!"{pythonFile} must be a file."
          | _ =>
            throw s!"{pythonFile} could not be read: {msg}"
  let options := { PythonToStrataOptions.ofEventSet events with env := pythonEnv }
  let body ←
    match ← pythonToStrata (pythonCmd := pythonCmd) (options := options)
      dialectFile pythonFile |>.toBaseIO with
    | .ok r => pure r
    | .error msg => throw msg
  let (fmm, sigs, errors, warnings) ←
      translateModule
        (pythonCmd := pythonCmd)
        (pythonEnv := pythonEnv)
        (events := events)
        (skipNames := skipNames)
        (dialectFile := dialectFile)
        (searchPath := searchPath)
        (currentModulePrefix := modulePrefix)
        (strataDir := strataDir)
        (pythonFile := pythonFile)
        (.ofString contents)
        body
        mod
  let ppErr (e : PipelineMessage) : EIO String String :=
        match fmm[e.file]? with
        | none =>
          throw s!"No location information for {e.file}"
        | some fm =>
          pure s!"{e.loc.format e.file fm}: {e.message.message}"
  if errors.size > 0 then
    let msg := "Translation errors:\n"
    let msg ←
      errors.foldlM (init := msg) fun msg e =>
        return s!"{msg}{← ppErr e}\n"
    throw msg
  pure (sigs, ← warnings.mapM ppErr)

end StrataPython.Specs
