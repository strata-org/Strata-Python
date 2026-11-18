/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # Admission pass tests

Runs `Admission.check` over every test listed in `StrataPythonTest/Admission/admission_tests.txt`.

The list has one line per test:

```
a01_plain | admit |
r01_dynamic_code | reject | dynamic-code
```

The columns are the test under `StrataPythonTest/Admission/admission_tests/`: a `.py` file
without its extension, or a directory whose `.py` files are the program's modules; then `admit` or `reject`, and the IDs of the rules that reject it.  A test passes when its
rule IDs are exactly the listed ones (none for `admit`), and its verdict equals
`NAME.expected.admission` beside `NAME.py`: the rejections, one per line, then the
analysis-based rules left unchecked, then those that are checked.

A test marked `refuse` instead holds modules that CPython 3.12's compiler refuses: the parser
(`py_to_strata`) refuses each one with its SyntaxError, so no such module reaches the pass. Its
golden lists each file with the error's message, and the rules that reject the module's AST when
it comes without the parser's check (or that the pass admits it).

A test may give PySpec specs in `NAME.specs`, one line `module: name, name` each.
The test also checks that `collectionAttrs` and `objectAttrs` give the names of the running
CPython's `dir()` of each builtin collection and of `object`, and that `cpythonModules` holds the
names of its own modules.
Every `.py` file and directory in `admission_tests/` must be listed, and every golden must belong to a listed
test.  Set `ADMISSION_UPDATE=1` to rewrite the goldens.
-/

namespace StrataPython.AdmissionTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython firstDiff)

private meta def root : System.FilePath := "StrataPythonTest" / "Admission"

private meta def listFile : System.FilePath := root / "admission_tests.txt"

/-- The directory holding the tests and their goldens. -/
private meta def testDir : System.FilePath := root / "admission_tests"

private meta def goldenSuffix : String := ".expected.admission"

/-- One line of the list. -/
private structure Entry where
  path : String
  admit : Bool
  rules : List String
  /-- The parser refuses every module of the test. -/
  refuse : Bool := false

/-- The test's name: the file stem, used as its module name. -/
private meta def Entry.name (e : Entry) : String :=
  (System.FilePath.mk e.path).fileName.getD e.path

/-- Parse the list. -/
private meta def readList : IO (Array Entry) := do
  let mut entries := #[]
  for line in (← IO.FS.readFile listFile).splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let cols := (line.splitOn "|").map (·.trimAscii.toString)
    let [path, verdict, rules] := cols
      | throw <| IO.userError s!"{listFile}: malformed line: {line}"
    let admit ← match verdict with
      | "admit" => pure true
      | "reject" | "refuse" => pure false
      | _ => throw <| IO.userError s!"{listFile}: bad verdict: {line}"
    let rules := (rules.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    entries := entries.push { path, admit, rules, refuse := verdict == "refuse" }
  return entries

/-- Parse a `.py` file to statements. -/
private meta def parse (pythonCmd tmpDir pyFile : System.FilePath) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) := do
  let ionPath ← compilePython pythonCmd pyFile tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .ok stmts => pure stmts
  | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"

/-- The specs a test declares in `NAME.specs`, one line `module: name, name` each. -/
private meta def readSpecs (file : System.FilePath) : IO (List (String × List String)) := do
  if !(← file.pathExists) then return []
  return ((← IO.FS.readFile file).splitOn "\n").filterMap fun line =>
    match line.splitOn ":" with
    | [m, ns] => some (m.trimAscii.toString,
        (ns.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
    | _ => none

/-- Run a `refuse` test: the parser must refuse each of its `files` with a SyntaxError (exit code
100), and the messages must equal the golden. -/
private meta def runRefusal (pythonCmd tmpDir : System.FilePath) (update : Bool) (e : Entry)
    (dir : System.FilePath) (files : Array System.FilePath) : IO (Option String) := do
  let mut dump := ""
  for (f, i) in files.zipIdx do
    let fileTmp := tmpDir / e.name / toString i
    IO.FS.createDirAll fileTmp
    let dialectFile := fileTmp / "dialect.st.ion"
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    let out ← IO.Process.output {
      cmd := toString pythonCmd
      args := #["-m", "strata_python.gen", "py_to_strata", "--dialect", dialectFile.toString,
                f.toString, (fileTmp / "out.st.ion").toString] }
    let rel := (f.toString.drop (dir.toString.length + 1)).toString
    if out.exitCode != 100 then
      return some s!"{e.path}: the parser gives exit code {out.exitCode} on {rel}, not a refusal"
    let msg := ((out.stderr.trimAscii.toString.splitOn "\n").getLastD "").trimAscii.toString
    -- What the pass says on the module's AST, parsed with the compile check off, as when it
    -- comes from a `.ion` file: the rules that reject it. Only CPython's parser refusing the
    -- module too (exit code 100) leaves no AST; any other failure fails the test.
    let astFile := fileTmp / "ast.st.ion"
    let ast ← IO.Process.output {
      cmd := toString pythonCmd
      args := #["-m", "strata_python.gen", "py_to_strata", "--dialect", dialectFile.toString,
                "--no-compile-check", f.toString, astFile.toString] }
    if ast.exitCode != 0 && ast.exitCode != 100 then
      return some s!"{e.path}: the parser gives exit code {ast.exitCode} on {rel} with the compile check off"
    let pass ← if ast.exitCode == 100 then pure "CPython's parser refuses it too" else do
      let bytes ← StrataDDM.Util.readBinInputSource astFile.toString
      match StrataPython.readPythonStrataBytes astFile.toString bytes with
      | .ok stmts =>
        let v := StrataPython.Admission.check #[{ name := "m", stmts, source := ← IO.FS.readFile f }]
        let rules := ((v.rejections.map (·.rule.id)).qsort (· < ·)).toList.eraseDups
        pure (if rules.isEmpty then "the pass admits it"
          else s!"the pass rejects it by {", ".intercalate rules}")
      | .error err => throw <| .userError s!"{e.path}: the AST of {rel} can't be read: {err}"
    -- The message ends with the file's path: keep only its name.
    dump := dump ++ s!"{rel}: {msg.replace f.toString rel}; on its AST, {pass}\n"
  let golden := testDir / s!"{e.path}{goldenSuffix}"
  if update then
    IO.FS.writeFile golden dump
  else if !(← golden.pathExists) then
    return some s!"{e.path}: missing {golden}"
  else if let some d := firstDiff dump (← IO.FS.readFile golden) then
    return some s!"{e.path}: differs from {golden} at {d}"
  return none

/-- Run one test: `none` if it passes, the failure otherwise. A test is `NAME.py`, one module
named `NAME`, or a directory `NAME/` whose `.py` files are the modules: `a/b.py` is module
`a.b`, and `a/__init__.py` is package `a`. -/
private meta def runCase (pythonCmd tmpDir : System.FilePath) (update : Bool) (e : Entry) :
    IO (Option String) := do
  let dir := testDir / e.path
  let isDir ← dir.isDir
  let files ← if isDir then
      pure ((← dir.walkDir).filter (·.extension == some "py") |>.qsort (·.toString < ·.toString))
    else pure #[testDir / s!"{e.path}.py"]
  if e.refuse then return ← runRefusal pythonCmd tmpDir update e dir files
  let mut modules : Array StrataPython.Admission.Module := #[]
  let mut maps := #[]
  for (f, i) in files.zipIdx do
    -- One directory per file: stems repeat across packages (`__init__`).
    let fileTmp := tmpDir / e.name / toString i
    IO.FS.createDirAll fileTmp
    let rel := ((f.toString.drop (dir.toString.length + 1)).dropEnd 3).toString
    let segs := rel.splitOn "/"
    let isPackage := segs.getLast? == some "__init__"
    let name := if !isDir then e.name
      else ".".intercalate (if isPackage then segs.dropLast else segs)
    let source ← IO.FS.readFile f
    modules := modules.push { name, stmts := ← parse pythonCmd fileTmp f, isPackage, source }
    maps := maps.push (name, Lean.FileMap.ofString source)
  let specs ← readSpecs (testDir / s!"{e.path}.specs")
  let verdict := StrataPython.Admission.check modules specs
  let fileMap (m : String) := (maps.find? (·.1 == m)).map (·.2)
  let rejections := verdict.rejections
  let rules := rejections.toList.map (·.rule.id)
  if e.admit != rejections.isEmpty then
    return some s!"{e.path}: {if e.admit then "rejected" else "admitted"}, but is marked \
      `{if e.admit then "admit" else "reject"}`"
  unless rules.all e.rules.contains && e.rules.all rules.contains do
    return some s!"{e.path}: rejected by [{", ".intercalate rules.eraseDups}], expected \
      [{", ".intercalate e.rules}]"
  let modTag (m : String) := if modules.size == 1 then "" else s!"{m} "
  let dump := String.join (rejections.toList.map fun r =>
      modTag r.module ++ r.format (fileMap r.module) ++ "\n") ++
    String.join (verdict.unchecked.toList.map fun u =>
      s!"{modTag u.module}unchecked {u.rule.id}: {u.reason}\n") ++
    String.join (verdict.checked.toList.map fun c =>
      s!"{modTag c.module}checked {c.rule.id}\n")
  let golden := testDir / s!"{e.path}{goldenSuffix}"
  if update then
    IO.FS.writeFile golden dump
  else if !(← golden.pathExists) then
    return some s!"{e.path}: missing {golden}"
  else if let some d := firstDiff dump (← IO.FS.readFile golden) then
    return some s!"{e.path}: differs from {golden} at {d}"
  return none

/-- Whether `collectionAttrs` gives, for each builtin collection of `collectionOwnAttrs`, the names
of the running CPython's `dir()` of it, and `objectAttrs` those of `dir(object)`. -/
private meta def checkCollectionAttrs (pythonCmd : System.FilePath) : IO (Option String) := do
  let keys := StrataPython.Admission.collectionOwnAttrs.map (·.1)
  let out ← IO.Process.output { cmd := pythonCmd.toString, args := #["-c",
    "import builtins, collections, sys\n" ++
    "for k in sys.argv[1].split(','):\n" ++
    "    m, _, n = k.rpartition('.')\n" ++
    "    t = getattr(collections if m else builtins, n)\n" ++
    "    print(k, ' '.join(sorted(dir(t))))\n" ++
    "print('object', ' '.join(sorted(dir(object))))", ",".intercalate keys] }
  let mut bad : Array String := #[]
  for line in out.stdout.trimAscii.toString.splitOn "\n" do
    let k :: names := (line.trimAscii.toString.splitOn " ") | continue
    let ours := if k == "object" then StrataPython.Admission.objectAttrs
      else StrataPython.Admission.collectionAttrs k
    unless ours.mergeSort (· ≤ ·) == names do bad := bad.push k
  if out.exitCode != 0 then return some s!"the dir() of the collections failed: {out.stderr}"
  if bad.isEmpty then return none
  return some s!"collectionAttrs or objectAttrs differ from the running CPython's dir() for {bad.toList}"

/-- Whether `cpythonModules` holds every top-level name of the running CPython's own modules:
its standard library, its builtin and frozen modules, and the modules that `site` imports. It may
hold more, e.g. the builtin modules of another build. -/
private meta def checkCpythonModules (pythonCmd : System.FilePath) : IO (Option String) := do
  let out ← IO.Process.output { cmd := pythonCmd.toString, args := #["-c",
    "import sys, _imp; print('\\n'.join(sorted(set(sys.stdlib_module_names) | " ++
      "set(sys.builtin_module_names) | {n.split('.')[0] for n in _imp._frozen_module_names()} | " ++
      "{'sitecustomize', 'usercustomize'})))"] }
  let actual := (out.stdout.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
  match actual.filter (!StrataPython.Admission.cpythonModules.contains ·) with
  | [] => return none
  | missing => return some s!"cpythonModules lacks these modules of the running CPython: {missing}"

#eval withPython fun pythonCmd => do
  let update := (← IO.getEnv "ADMISSION_UPDATE").isSome
  let entries ← readList
  let mut failures : Array String := (← checkCpythonModules pythonCmd).toArray ++
    (← checkCollectionAttrs pythonCmd).toArray
  let listed := entries.map (·.path)
  for f in ← testDir.readDir do
    if f.path.extension == some "py" || (← f.path.isDir) then
      unless listed.contains (f.path.fileStem.getD "") do
        failures := failures.push s!"{f.path}: not listed"
    else if f.fileName.endsWith goldenSuffix then
      unless listed.contains (f.fileName.dropEnd goldenSuffix.length).toString do
        failures := failures.push s!"{f.path}: golden for no listed test"
  let results ← IO.FS.withTempDir fun tmpDir =>
    entries.mapM fun e => do
      try runCase pythonCmd tmpDir update e
      catch err => pure (some s!"{e.path}: {err}")
  failures := failures ++ results.filterMap id
  IO.println s!"AdmissionTest: {entries.size - (results.filterMap id).size}/{entries.size} pass"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"AdmissionTest: {failures.size} failure(s)"

end StrataPython.AdmissionTest
