/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython
public meta import StrataPython.Admission
public meta import StrataPython.AstWalk
public meta import StrataPython.ReadPython
public meta import StrataDDM.Util.IO
public meta import StrataPythonTest.Util.Python
public meta import StrataPythonTest.Dyn.TestUtil

/-! # The AST walk visits every node

The checks of `StrataPythonTestExtra/AdmissionWalkTest.lean`, which runs them compiled, through the
executable `admissionTests walk` (`Scripts/admissionTests.lean`).

For every `.py` file of the admission and translator corpora, the statements and expressions that
`AstWalk.nodes` lists must be exactly those that CPython's `ast.walk` visits, counted with
multiplicity (`StrataPythonTest/Admission/ast_nodes.py` prints them). The walk of PyLate v0's
relabelled copy of the AST must also match it node by node (`Admission.nodeMap`).

On the same files, the admission pass's one-pass views of the scopes must agree with the
definitions for one scope (`scopesDiff?`), and the identifiers that `AstWalk.identifiers` lists
must be exactly the str values that CPython's AST holds in its fields, other than a constant's
value and kind, type comments and type-ignore tags, with dotted names split at the dots, counted
with multiplicity
(`StrataPythonTest/Admission/ast_identifiers.py` prints them). The fields that hold an identifier
somewhere in the files must be all those of `identifierFields`, so a corpus that stops using one
fails the test. `StrataPythonTest/Admission/identifier_tests/positions.py` holds every identifier
position.

A file that CPython's parser refuses has no AST. The test fails unless the refused files are
exactly `refusedFiles`.

The expected values are CPython 3.12's: other versions parse other files and have other AST fields.
So the test runs with CPython 3.12 and fails without it; `SKIP_PYTHON_TESTS=1` skips it.
-/

namespace StrataPython.AdmissionWalkTest

open StrataPython.Dyn.TestUtil (compilePython firstDiff)
open StrataDDM (SourceRange)
open StrataPython.AstWalk (Node nodes)

/-- A node as `ast_nodes.py` prints it: its class name, and a `Name`'s identifier. -/
private meta def Node.text : Node SourceRange → String
  | .stmt s => match s with
    | .FunctionDef .. => "FunctionDef" | .AsyncFunctionDef .. => "AsyncFunctionDef"
    | .ClassDef .. => "ClassDef" | .Return .. => "Return" | .Delete .. => "Delete"
    | .Assign .. => "Assign" | .TypeAlias .. => "TypeAlias" | .AugAssign .. => "AugAssign"
    | .AnnAssign .. => "AnnAssign" | .For .. => "For" | .AsyncFor .. => "AsyncFor"
    | .While .. => "While" | .If .. => "If" | .With .. => "With" | .AsyncWith .. => "AsyncWith"
    | .Match .. => "Match" | .Raise .. => "Raise" | .Try .. => "Try" | .TryStar .. => "TryStar"
    | .Assert .. => "Assert" | .Import .. => "Import" | .ImportFrom .. => "ImportFrom"
    | .Global .. => "Global" | .Nonlocal .. => "Nonlocal" | .Expr .. => "Expr"
    | .Pass .. => "Pass" | .Break .. => "Break" | .Continue .. => "Continue"
  | .expr e => match e with
    | .BoolOp .. => "BoolOp" | .NamedExpr .. => "NamedExpr" | .BinOp .. => "BinOp"
    | .UnaryOp .. => "UnaryOp" | .Lambda .. => "Lambda" | .IfExp .. => "IfExp"
    | .Dict .. => "Dict" | .Set .. => "Set" | .ListComp .. => "ListComp"
    | .SetComp .. => "SetComp" | .DictComp .. => "DictComp" | .GeneratorExp .. => "GeneratorExp"
    | .Await .. => "Await" | .Yield .. => "Yield" | .YieldFrom .. => "YieldFrom"
    | .Compare .. => "Compare" | .Call .. => "Call" | .FormattedValue .. => "FormattedValue"
    | .Interpolation .. => "Interpolation" | .JoinedStr .. => "JoinedStr"
    | .TemplateStr .. => "TemplateStr" | .Constant .. => "Constant"
    | .Attribute .. => "Attribute" | .Subscript .. => "Subscript" | .Starred .. => "Starred"
    | .Name _ n _ => s!"Name {n.val}" | .List .. => "List" | .Tuple .. => "Tuple"
    | .Slice .. => "Slice"

/-- Where the admission pass's one-pass views of a module's scopes differ from the definitions for
one scope, if anywhere. For each function's and class's body, `scopeTable` must give what
`scopeBindings`, `declaredOutside` and `scopeClasses` give on the body, and the names that
`global` and those that `nonlocal` declare in its own statements. For each node,
`enclosingLocals` must give the names that `localScope?` gives the scopes that enclose it and that
a node before it opens, a class's only when it is the innermost of them, and that class's names
as its `classNames`. -/
private meta def scopesDiff? (stmts : Array (StrataPython.stmt SourceRange)) : Option String :=
  let ns := nodes stmts
  let table := Admission.scopeTable ns
  let sorted (s : Std.HashSet String) := s.toList.mergeSort (· ≤ ·)
  let key (r : SourceRange) := (r.start.byteIdx, r.stop.byteIdx)
  let source : Admission.BindingSource → String
    | .cls => "class" | .fn => "def" | .importModule p => s!"import {p}"
    | .importMember m x => s!"from {m} import {x}" | .assign v => s!"= {key v.ann}"
    | .other => "other"
  let text (b : Admission.Binding) := s!"{b.name} {key b.range} {b.isDef} {b.fromImport} " ++
    s!"{b.decorators.map (key ·.ann)} {source b.source}"
  let stmtKey (s : StrataPython.stmt SourceRange) := key s.ann
  let bodies := ns.findSome? fun n =>
    let body? := match n with
      | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
        some (body.val, true)
      | .stmt (.ClassDef _ _ _ _ body ..) => some (body.val, false)
      | _ => none
    body?.bind fun (body, isFunction) => (Admission.blockRange? body).bind fun r =>
      let bns := nodes body
      let inner := Admission.outermost (bns.filterMap Admission.innerScope?)
      let globals : Std.HashSet String := bns.foldl (fun s n => match n with
        | .stmt (.Global gr xs) =>
          if Admission.withinAny inner gr then s else xs.val.foldl (·.insert ·.val) s
        | _ => s) {}
      let nonlocals : Std.HashSet String := bns.foldl (fun s n => match n with
        | .stmt (.Nonlocal nr xs) =>
          if Admission.withinAny inner nr then s else xs.val.foldl (·.insert ·.val) s
        | _ => s) {}
      let differs := match table.get? (key r) with
        | none => some "no entry"
        | some t =>
          if t.bindings.map text != (Admission.scopeBindings body (declaredLocal := isFunction)).map text
          then some "bindings"
          else if sorted t.outside != sorted (Admission.declaredOutside body) then some "outside"
          else if sorted t.globals != sorted globals then some "globals"
          else if sorted t.nonlocals != sorted nonlocals then some "nonlocals"
          else if t.classes.map stmtKey != (Admission.scopeClasses body).map stmtKey then
            some "classes"
          else none
      differs.map (s!"scopeTable: the body at bytes {key r}: " ++ ·)
  -- Each scope with the index of the node that opens it, and whether it is a class's body.
  let scopes := ns.zipIdx.filterMap fun (n, i) =>
    (Admission.localScope? n).map (·, i, n matches .stmt (.ClassDef ..))
  let locals := (ns.zip (Admission.enclosingLocals ns)).zipIdx.findSome? fun ((n, l), i) =>
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- The scopes that enclose the node, outermost first; a class's counts only for its own body.
    let around := scopes.filter fun (s, j, _) => j < i && s.encloses r
    let innermost := (around.back?).map (·.2.1)
    let expected : Std.HashSet String := around.foldl (fun acc (s, j, isClass) =>
      if isClass && innermost != some j then acc else s.names.fold (·.insert ·) acc) {}
    let expectedClass : Std.HashSet String := match around.back? with
      | some (s, _, true) => s.names
      | _ => {}
    if l.names.toList.mergeSort (· ≤ ·) == sorted expected &&
        l.classNames.toList.mergeSort (· ≤ ·) == sorted expectedClass then none
    else some s!"enclosingLocals: the node at bytes {key r}"
  bodies <|> locals

private meta def corpora : List System.FilePath :=
  ["StrataPythonTest" / "Admission" / "admission_tests",
   "StrataPythonTest" / "Admission" / "identifier_tests",
   "StrataPythonTest" / "Admission" / "aws_scripts",
   "StrataPythonTest" / "Dyn" / "dyn_tests"]

/-- The fields of CPython 3.12's AST that hold identifiers, as `ast_identifiers.py` names them. -/
private meta def identifierFields : List String :=
  ["Attribute.attr", "ClassDef.name", "ExceptHandler.name", "FunctionDef.name",
   "AsyncFunctionDef.name", "Global.names", "ImportFrom.module", "MatchAs.name",
   "MatchClass.kwd_attrs", "MatchMapping.rest", "MatchStar.name", "Name.id", "Nonlocal.names",
   "ParamSpec.name", "TypeVar.name", "TypeVarTuple.name", "alias.asname", "alias.name", "arg.arg",
   "keyword.arg"].mergeSort (· ≤ ·)

/-- The corpus files that CPython 3.12's parser refuses: `template_string.py` holds a 3.14
t-string. -/
public meta def refusedFiles : List System.FilePath :=
  ["StrataPythonTest/Admission/admission_tests/r20_syntax_errors/template_string.py"]

/-- The `.py` files of the corpora, in the order of their paths. -/
public meta def corpusFiles : IO (Array System.FilePath) := do
  let mut files : Array System.FilePath := #[]
  for dir in corpora do
    -- Package-directory tests hold their modules in subdirectories.
    for f in ← dir.walkDir do
      if f.extension == some "py" then files := files.push f
  return files.qsort (·.toString < ·.toString)

/-- What one file gives: `none` if CPython refuses it, else a difference, if any, and the fields
that held an identifier. -/
private abbrev CaseResult := Option (Option String × List String)

/-- Compare the walk with `ast.walk`, and the identifiers with CPython's AST, on one file. -/
private meta def runCase (pythonCmd tmpDir pyFile : System.FilePath) : IO CaseResult := do
  -- A file that CPython's parser refuses has no AST to walk (a `refuse` admission test).
  let parses ← IO.Process.output {
    cmd := toString pythonCmd
    args := #["-c", "import ast, sys; ast.parse(open(sys.argv[1], 'rb').read())", pyFile.toString] }
  if parses.exitCode ≠ 0 then return none
  let fail (m : String) : IO CaseResult := pure (some (some s!"{pyFile}: {m}", []))
  -- The walk is checked on every AST, also of the corpus programs that CPython's compiler refuses.
  let ionPath ← compilePython pythonCmd pyFile tmpDir (compileCheck := false)
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  let stmts ← match StrataPython.readPythonStrataBytes ionPath.toString bytes with
    | .ok stmts => pure stmts
    | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"
  let walked := "\n".intercalate ((nodes stmts).toList.map Node.text |>.mergeSort (· ≤ ·))
  let out ← IO.Process.output {
    cmd := toString pythonCmd
    args := #[((("StrataPythonTest" : System.FilePath) / "Admission" / "ast_nodes.py")).toString,
      pyFile.toString] }
  if out.exitCode ≠ 0 then
    throw <| .userError s!"ast_nodes.py failed for {pyFile}: {out.stderr}"
  if let some d := firstDiff walked out.stdout then
    return ← fail s!"the walk differs from ast.walk at {d}"
  -- The admission pass maps PyLate v0's nodes to the AST through the same walk.
  let src := Admission.PyLateV0.Label.Src.of (← IO.FS.readFile pyFile)
  if (StrataPython.Admission.nodeMap src stmts).isNone then
    return ← fail "the walks of the AST and of PyLate v0's copy disagree"
  if let some d := scopesDiff? stmts then return ← fail d
  let listed := "\n".intercalate
    ((AstWalk.identifiers stmts).toList.map (·.1) |>.mergeSort (· ≤ ·))
  let ids ← IO.Process.output {
    cmd := toString pythonCmd
    args := #[((("StrataPythonTest" : System.FilePath) / "Admission" / "ast_identifiers.py")).toString,
      pyFile.toString] }
  if ids.exitCode ≠ 0 then
    throw <| .userError s!"ast_identifiers.py failed for {pyFile}: {ids.stderr}"
  let (expected, fields) := match ids.stdout.splitOn "--\n" with
    | [e, f] => (e, (f.splitOn "\n").filter (!·.isEmpty))
    | _ => (ids.stdout, [])
  if let some d := firstDiff listed expected then
    return ← fail s!"the identifiers differ from CPython's AST at {d}"
  return some (none, fields)

/-- Run the checks on every file of the corpora, each file as a task, print how many files agree,
then each failure, in the order of the files, and throw if any check fails. -/
public meta def runAll : IO Unit := StrataPython.withPythonVersions 12 12 fun pythonCmd => do
  let files ← corpusFiles
  let (agreed, failures, refused, fields) ← IO.FS.withTempDir fun tmpDir => do
    -- One directory per file: two corpora may hold files with the same stem.
    let tasks ← files.zipIdx.mapM fun (f, i) => do
      let dir := tmpDir / toString i
      IO.FS.createDirAll dir
      IO.asTask (runCase pythonCmd dir f)
    let mut agreed := 0
    let mut failures : Array String := #[]
    let mut refused : Array System.FilePath := #[]
    let mut fields : Std.HashSet String := {}
    for (f, t) in files.zip tasks do
      match ← IO.wait t with
      | .ok none => refused := refused.push f
      | .ok (some (none, fs)) =>
        agreed := agreed + 1
        fields := fs.foldl (·.insert ·) fields
      | .ok (some (some m, _)) => failures := failures.push m
      | .error err => failures := failures.push s!"{f}: {err}"
    return (agreed, failures, refused, fields)
  let compared := files.size - refused.size
  IO.println s!"AdmissionWalkTest: {agreed}/{compared} files agree; \
    {refused.size} refused by CPython's parser: {refused.toList}"
  if refused.toList != refusedFiles then
    throw <| IO.userError s!"AdmissionWalkTest: the parser refused {refused.toList}, \
      expected {refusedFiles}"
  let seen := fields.toList.mergeSort (· ≤ ·)
  if failures.isEmpty && seen != identifierFields then
    throw <| IO.userError s!"AdmissionWalkTest: the corpora's identifier fields are {seen}, \
      expected {identifierFields}"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"AdmissionWalkTest: {failures.size} failure(s)"

end StrataPython.AdmissionWalkTest
