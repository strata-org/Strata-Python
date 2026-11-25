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

A test may give PySpec specs in `NAME.specs`, one line `module: name, name` each. A class is
written with its bases, `name(base base)`.
The test also checks that `collectionAttrs` and `objectAttrs` give the names of the running
CPython's `dir()` of each builtin collection and of `object`, that `cpythonModules` holds the
names of its own modules, and that `builtinNonTypes` holds the names of its builtins that aren't
classes.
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

/-- The specs a test declares in `NAME.specs`, one line `module: name, name` each, and the
classes among the names, written `name(base base)`, with their bases. -/
private meta def readSpecs (file : System.FilePath) :
    IO (List (String × List String) × List (String × String × List String)) := do
  if !(← file.pathExists) then return ([], [])
  let lines := ((← IO.FS.readFile file).splitOn "\n").filterMap fun line =>
    match line.splitOn ":" with
    | [m, ns] => some (m.trimAscii.toString,
        (ns.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
    | _ => none
  let classes := lines.flatMap fun (m, ns) => ns.filterMap fun n =>
    match n.splitOn "(" with
    | [c, bases] => some (m, c, ((bases.dropEnd 1).toString.splitOn " ").filter (!·.isEmpty))
    | _ => none
  return (lines.map fun (m, ns) => (m, ns.map fun (n : String) => (n.splitOn "(").headD n), classes)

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
  let (specs, specClasses) ← readSpecs (testDir / s!"{e.path}.specs")
  let verdict := StrataPython.Admission.check modules specs specClasses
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

/-- Whether `builtinNonTypes` holds exactly the names of the running CPython's builtins that aren't
classes. -/
private meta def checkBuiltinNonTypes (pythonCmd : System.FilePath) : IO (Option String) := do
  let out ← IO.Process.output { cmd := pythonCmd.toString, args := #["-c",
    "import builtins; print('\\n'.join(sorted(n for n, v in vars(builtins).items() " ++
      "if not isinstance(v, type))))"] }
  if out.exitCode != 0 then return some s!"the builtins of the running CPython failed: {out.stderr}"
  let actual := (out.stdout.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
  if StrataPython.Admission.builtinNonTypes.mergeSort (· ≤ ·) == actual then return none
  return some s!"builtinNonTypes differs from the running CPython's builtins that aren't classes"

/-- Whether `inventoryLines` prints what `cpython_inventory.py` prints from the running CPython:
the attributes of each type that the member rules consider, with their owners. -/
private meta def checkInventory (pythonCmd : System.FilePath) : IO (Option String) := do
  let script : System.FilePath := "StrataPythonTest" / "Admission" / "cpython_inventory.py"
  let out ← IO.Process.output { cmd := pythonCmd.toString, args := #["-I", script.toString] }
  if out.exitCode != 0 then return some s!"cpython_inventory.py failed: {out.stderr}"
  let actual := (out.stdout.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
  let ours := StrataPython.Admission.inventoryLines
  if actual == ours then return none
  let missing := actual.filter (!ours.contains ·)
  let extra := ours.filter (!actual.contains ·)
  return some s!"cpythonInventory differs from the running CPython's: it lacks {missing.take 3} \
    and has {extra.take 3}"

/-- Runs `inventory_coverage.py` with `args`, with the types of `baseTypeSet` as the types that a
program's values may have. -/
private meta def runInventoryGate (pythonCmd : System.FilePath) (args : Array String) :
    IO IO.Process.Output :=
  IO.FS.withTempDir fun dir => do
    let known := dir / "known.txt"
    IO.FS.writeFile known ("\n".intercalate StrataPython.Admission.baseTypeSet ++ "\n")
    let script : System.FilePath := "StrataPythonTest" / "Admission" / "inventory_coverage.py"
    IO.Process.output { cmd := pythonCmd.toString,
                        args := #["-I", script.toString, "--known", known.toString] ++ args }

/-- Whether every value that the admitted tests without specs and the admitted translator corpus
programs make under the running CPython, but a class, a module and an instance of a program class,
has a type of `baseTypeSet` (`inventory_coverage.py`), also a value that a program binds to no
name, and whether every module of each program ran. A program without models has that set, and
also `ImportError` when one of its imports may fail (`conditionalTypes`); none of these programs
has such an import, so the check uses the smaller set, and reports an `ImportError` that such a
program would make too. A test with specs imports libraries that CPython lacks, so it isn't run. -/
private meta def checkInventoryCoverage (pythonCmd : System.FilePath) (entries : Array Entry) :
    IO (Option String) := do
  let mut programs : Array String := #[]
  for e in entries do
    if !e.admit || (← (testDir / s!"{e.path}.specs").pathExists) then continue
    let file := testDir / s!"{e.path}.py"
    programs := programs.push (if ← file.pathExists then file.toString else (testDir / e.path).toString)
  let corpus : System.FilePath := "StrataPythonTest" / "Dyn" / "dyn_tests"
  for line in (← IO.FS.readFile ("StrataPythonTest" / "Admission" / "dyn_verdicts.txt")).splitOn "\n" do
    match (line.splitOn "|").map (·.trimAscii.toString) with
    | [n, "admit"] | [n, "admit", _] => programs := programs.push (corpus / s!"{n}.py").toString
    | _ => pure ()
  let out ← runInventoryGate pythonCmd programs
  if out.exitCode == 0 then return none
  return some s!"values of these types are not in baseTypeSet, or these modules didn't run: \
    {out.stdout.trimAscii}{out.stderr}"

/-- Whether `inventory_coverage.py` fails where it must. It reports the slice, a value of a type
that `baseTypeSet` lacks, that `inventory_canary.py` makes and binds to no name, and the slice that
each of these makes only where one part of the gate sees it: `inventory_canary_local.py` as a loop
target, which only the trace of each frame's locals records, `inventory_canary_container.py` in a
list that C code fills, which only the look into containers finds, the directory
`inventory_canary_import` in a module that `main.py` imports, which only the import hook's
instruments record, and the directory `inventory_canary_unimported` in a module that `main.py`
doesn't import, which only the gate's run of that module by an import of it runs. It reports the
slice that each of these makes close to CPython's recursion limit, so that the gate's traced run,
whose instruments add frames, must get as deep as the plain run: `inventory_canary_recursion.py`,
`inventory_canary_bare.py` inside a bare `except`, `inventory_canary_two_recursions.py` between two
recursions, and `inventory_canary_two_calls.py` and `inventory_canary_loop.py` between two calls of
one recursion. It reports that the trace stopped for `inventory_canary_deep.py`, which goes on after
the RecursionError at which CPython removes the trace function, for `inventory_canary_where.py`,
whose runs end with RecursionError in different frames, and for `inventory_canary_unwind.py`, which
makes a value in a `finally` block after that RecursionError; that the traced run of
`inventory_canary_differs.py`, which prints whether a trace function is set, ends differently; and
that the traced runs of `inventory_canary_foreign.py` and `inventory_canary_generator.py` may raise
RecursionError where the plain run doesn't, or not where it does. It reports the slice of
`inventory_canary_percent.py`, which makes one only if the instruments keep the order in which
CPython 3.12 evaluates a %. It reports the slice of `inventory_canary_dict.py` in a dict that C code
fills, of `inventory_canary_function_local.py` in a function's locals, which a trace of the frames'
globals would miss, and of `inventory_canary_package`, a directory with only a package, which the
gate runs by an import of it; the ModuleNotFoundError that `inventory_canary_exception.py` catches,
which only the trace of the exceptions records; and, for `inventory_canary_not_run`, that no frame
of `pkg/sub.py` ran, because the import of its package raises. It reports a program that it can't
run, which a missing file stands for. The paths are relative, as `checkInventoryCoverage` gives
them. -/
private meta def checkInventoryGate (pythonCmd : System.FilePath) : IO (Option String) := do
  let dir : System.FilePath := "StrataPythonTest" / "Admission"
  let path (name : String) := (dir / name).toString
  let names := ["inventory_canary.py", "inventory_canary_local.py", "inventory_canary_container.py",
    "inventory_canary_import", "inventory_canary_unimported",
    "inventory_canary_deep.py", "inventory_canary_recursion.py",
    "inventory_canary_bare.py", "inventory_canary_two_recursions.py",
    "inventory_canary_two_calls.py", "inventory_canary_loop.py", "inventory_canary_differs.py",
    "inventory_canary_where.py", "inventory_canary_unwind.py", "inventory_canary_foreign.py",
    "inventory_canary_generator.py", "inventory_canary_percent.py", "inventory_canary_dict.py",
    "inventory_canary_function_local.py", "inventory_canary_package",
    "inventory_canary_exception.py", "inventory_canary_not_run"]
  let missing := path "inventory_missing.py"
  let out ← runInventoryGate pythonCmd ((names.map path).toArray ++ #[missing])
  let lines := (out.stdout.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
  let slice (name : String) := s!"{path name}: slice"
  let stopped (name : String) := s!"{path name}: the trace of {name} stopped before the run ended"
  let mayRaise (name : String) := s!"{path name}: the traced run of {name} may raise \
    RecursionError where the plain run doesn't, or not where it does"
  let expected := [slice "inventory_canary.py", slice "inventory_canary_local.py",
    slice "inventory_canary_container.py", slice "inventory_canary_import",
    slice "inventory_canary_unimported", stopped "inventory_canary_deep.py",
    slice "inventory_canary_recursion.py", slice "inventory_canary_bare.py",
    slice "inventory_canary_two_recursions.py", slice "inventory_canary_two_calls.py",
    slice "inventory_canary_loop.py",
    s!"{path "inventory_canary_differs.py"}: the traced run of inventory_canary_differs.py ends \
      differently from the plain run (normally and normally, other output)",
    stopped "inventory_canary_where.py", stopped "inventory_canary_unwind.py",
    mayRaise "inventory_canary_foreign.py",
    mayRaise "inventory_canary_generator.py", slice "inventory_canary_percent.py",
    slice "inventory_canary_dict.py", slice "inventory_canary_function_local.py",
    slice "inventory_canary_package",
    s!"{path "inventory_canary_exception.py"}: ModuleNotFoundError",
    s!"{path "inventory_canary_not_run"}: no frame of pkg/sub.py ran (ValueError: no)"]
  let reported := match lines.splitAt expected.length with
    | (found, [notRun]) => found == expected &&
      notRun.startsWith s!"{missing}: no frame of inventory_missing.py ran (FileNotFoundError: "
    | _ => false
  if out.exitCode == 1 && reported then return none
  return some s!"inventory_coverage.py doesn't report the canaries as it must: exit \
    {out.exitCode}, {out.stdout}{out.stderr}"

/-- What the pass sees of `r171_surrogate_constant`'s string `"\ud800"`: the AST export spells the
lone surrogate as the 6 code points of `\ud800`, where CPython has 1, and the rule that rejects such
a constant (`unmodelled-syntax`) looks for that spelling. This changes when the export,
`Python/strata-python`'s `pythonast.py`, keeps the code point. -/
private meta def checkSurrogateExport (pythonCmd tmpDir : System.FilePath) : IO (Option String) := do
  let stmts ← parse pythonCmd tmpDir (testDir / "r171_surrogate_constant.py")
  let codePoints := stmts.findSome? fun
    | .Assign _ _ (.Constant _ (.ConString _ t) _) _ => some (t.val.toList.map Char.toNat)
    | _ => none
  if codePoints == some [92, 117, 100, 56, 48, 48] then return none
  return some s!"r171_surrogate_constant: the parsed \"\\ud800\" has the code points {codePoints}, not \
    [92, 117, 100, 56, 48, 48]"

#eval withPython fun pythonCmd => do
  let update := (← IO.getEnv "ADMISSION_UPDATE").isSome
  let entries ← readList
  let mut failures : Array String := (← checkCpythonModules pythonCmd).toArray ++
    (← checkBuiltinNonTypes pythonCmd).toArray ++
    (← checkCollectionAttrs pythonCmd).toArray ++ (← checkInventory pythonCmd).toArray ++
    (← checkInventoryCoverage pythonCmd entries).toArray ++ (← checkInventoryGate pythonCmd).toArray
  failures := failures ++
    (← IO.FS.withTempDir fun tmpDir => checkSurrogateExport pythonCmd tmpDir).toArray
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
