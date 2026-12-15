/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.Sem.Run
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Diff
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Dyn.TestUtil

/-! # Model modules against CPython

Each program `NAME.py` of `StrataPythonTest/Dyn/model_imports/` runs beside stand-ins for an SDK's
modules, `boto3` and `botocore`, which CPython imports from the same directory. The Python
semantics runs it with those modules as model modules whose attributes' adapters are the functions
of `adapters.py`, translated as the adapters' module (`ModelModules.adapters`) into the program's
IR module. The adapters of `boto3.client` and `boto3.region_of` do what their stand-ins do,
`client`'s under the stand-in's name, which its argument errors show, with a helper that the
adapters' module binds; the other adapters return their arguments, so no program compares the
result of calling them with CPython's. The test judges each run against CPython's trace
(`SemDiff.judge`) and fails on any change of the verdicts pinned in `model_imports/expected.txt`.
A call of a model attribute agrees with CPython, and so does `is` with itself; every other use that
looks at one, `is` with any other value included, stops with a gap, after agreeing with CPython up
to it: the attribute's where the use reaches the model's own check of the value, and its own where
the use is of a built-in that the model doesn't have, such as `format` or `id`. The programs:

* `adapter_own_globals`, `model_class_in_*`, `model_attr_dunder_module`, `wrong_binding`: an
  adapter's helper beside a program global of its name; a model class in an `except` clause and as
  `isinstance`'s class; a model function's `__module__`; and a call;
* `use_*`: one use of a model attribute each, of `boto3.client` or `boto3.region_of`, functions,
  or, in `use_*_class`, of `botocore.client.Config`, a class;
* `unreach_*`: a program that tries to reach the adapters' module or its globals;
* `fixed_*`: a write to a module that the semantics fixes, `builtins` or `typing`, which stops
  with the gap of a write to a model module.

The programs of `StrataPythonTest/Dyn/model_premises/` are the counter-examples of what the set's
writer is trusted with (`RunModels`): each imports a stand-in, or a module of CPython's own
library, that breaks one duty, under a set that lists it, and its pinned verdict is `known`, with
the semantics' own trace pinned beside it (`NAME.known.trace`): the model gives another answer
than CPython's, so the duty is needed. Only the outputs are compared there, as a program that imports
`os` gets CPython's teardown line, after which `SemDiff.judge` compares nothing.

Each program also runs without model modules, with and without the adapters' functions in its
module, and the two traces must be equal: without model modules, the adapters' module changes
nothing. And for each, the world that the run's start makes binds each attribute to its named
adapter (`startBinds`, the checked instance of `modelStart_binds`), and, with two attributes or
more, the same world with the attributes' values rotated by one binds none of them so. CPython's traces are goldens,
`NAME.cpython.trace` beside each program, so the check runs no CPython program; it still needs
Python with `strata_python`, which parses the programs. Set `SEM_UPDATE=1` to rewrite the goldens
and the verdict file.
-/

namespace StrataPython.ModelImportsDiffTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn StrataPython.Dyn.Sem
open Strata.Dyn.Exec.Diff (Entry)
open StrataPython.Dyn.PyTranslate (translate)
open StrataPython (withPython)

/-- The suffix of a CPython golden. -/
private meta def goldenSuffix : String := ".cpython.trace"

/-- The suffix of the golden of the run's own trace, for a program with a documented difference. -/
private meta def knownSuffix : String := ".known.trace"

/-- The model modules of the programs: each stand-in's attributes that a program reads, each with
its adapter in `adapters.py`. -/
private meta def models : RunModels :=
  { modules := #[("boto3", #[⟨"Session", "_ad_Session"⟩, ⟨"client", "client"⟩,
        ⟨"region_of", "_ad_region_of"⟩]),
      ("boto3.session", #[⟨"Session", "_ad_Session"⟩]), ("botocore", #[]),
      ("botocore.client", #[⟨"Config", "_ad_Config"⟩]),
      ("botocore.exceptions", #[⟨"ClientError", "_ad_ClientError"⟩])] }

/-- The model modules of the premises' programs: each module that a program imports, which breaks a
duty of the set's writer, with an attribute only where the duty is an adapter's. -/
private meta def premiseModels : RunModels :=
  { modules := #[("client_sdk", #[⟨"client", "_ad_client"⟩]), ("custom_sdk", #[]), ("os", #[]),
      ("os.path", #[]), ("parent_sdk", #[]), ("parent_sdk.child", #[]), ("posixpath", #[]),
      ("preload_sdk", #[])] }

/-- A directory of programs, beside the stand-ins that CPython imports, `adapters.py`, CPython's
goldens and the verdict file `expected.txt`, whose programs run with the model modules `models`;
with `counterExamples`, each program is a counter-example of a duty of the set's writer
(`counterVerdict`). -/
private structure Suite where
  name : String
  dir : System.FilePath
  models : RunModels
  counterExamples : Bool

private meta def suites : List Suite := [
  ⟨"imports", "StrataPythonTest" / "Dyn" / "model_imports", models, false⟩,
  ⟨"premises", "StrataPythonTest" / "Dyn" / "model_premises", premiseModels, true⟩]

/-- The verdict of the program `name`, a counter-example of a duty of the set's writer, from the
run's trace `ours`, CPython's `theirs` and its documented difference `known`: `known` when the run
ends without a gap or a fault, with an output that is not CPython's and the trace that is pinned;
or why the test fails on it. -/
private meta def counterVerdict (name ours theirs : String) (known : Option Diff.Known) :
    Except String Diff.Verdict := do
  let theirs := ((SemDiff.splitTeardown theirs).map (·.2)).getD theirs
  let some (out, _) := SemDiff.splitOutput ours | throw s!"{name}: the run's trace has no output section"
  let some (out', _) := SemDiff.splitOutput theirs | throw s!"{name}: CPython's trace has no output section"
  if (SemDiff.gapOf ours).isSome || (SemDiff.faultOf ours).isSome then
    throw s!"{name}: the run stops, so it shows no other answer than CPython's\n--- ours\n{ours}"
  if out == out' then throw s!"{name}: the run's output is CPython's, so it is no counter-example"
  let some ⟨reason, pin⟩ := known | throw s!"{name}: a counter-example has no documented difference"
  if pin.any (· != ours) then
    throw s!"{name}: the run's trace differs from its pinned trace\n--- ours\n{ours}"
  return .known reason

/-- The text of the IR module that the Python file `py` translates to as the module `name`. -/
private meta def moduleText (pythonCmd tmp py : System.FilePath) (name : String) : IO String := do
  let ion ← StrataPython.Dyn.TestUtil.compilePython pythonCmd py tmp
  let bytes ← StrataDDM.Util.readBinInputSource ion.toString
  match StrataPython.readPythonStrataBytes ion.toString bytes with
  | .error msg => throw <| .userError s!"{py}: {msg}"
  | .ok stmts =>
    let r := translate name stmts
    unless r.diagnostics.isEmpty do
      throw <| .userError s!"{py}: translation: {"; ".intercalate (r.diagnostics.map (·.message)).toList}"
    return r.module.format {}

/-- The lines of the module text `t` between its header `module NAME {` and its closing `}`. -/
private meta def innerLines (t : String) : List String :=
  let ls := ((t.splitOn "\n").reverse.dropWhile (·.isEmpty)).reverse
  (ls.drop 1).dropLast

/-- One module of the program `prog`'s functions, under its header, and the adapters' `adapters`. -/
private meta def merged (prog adapters : String) : String :=
  "\n".intercalate ((prog.splitOn "\n").take 1 ++ innerLines prog ++ innerLines adapters ++ ["}"])

/-- The world `w` with each attribute of its model table bound to the next one's adapter. -/
private meta def rotated (w : World Run) : World Run :=
  let t := w.modules.models
  let ids := t.attrs.filterMap fun | (_, _, .model _ _ a) => some a | _ => none
  let attrs := t.attrs.mapIdx fun i (m, n, v) => match v with
    | .model m' n' _ => (m, n, .model m' n' ids[(i + 1) % ids.size]!)
    | v => (m, n, v)
  { w with modules := { w.modules with models := { t with attrs } } }

/-- Why the start's world for the module `text` doesn't bind the model modules `rm` to their
adapters, or its rotation does, if either. -/
private meta def bindsCheck (text : String) (rm : RunModels) : IO (Option String) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return some s!"read: {e}"
  | .ok m => match prepare PySem.model m (.str (.str .base "__main__") "<module>") with
    | .error f => return some s!"prepare: {repr f}"
    | .ok ⟨lm, _, _⟩ => match modelStart lm rm with
      | .error e => return some s!"the start refuses: {e}"
      | .ok w =>
        if !startBinds (adapterIndex lm) rm w then return some "the start's world doesn't bind the adapters"
        -- The rotation of one attribute, or of none, is the same world.
        if (ModelModules.flat rm.modules).length ≥ 2 &&
            startBinds (adapterIndex lm) rm (rotated w) then
          return some "the rotated world binds the adapters"
        return none

/-- The trace of the module `text`'s body with the model modules `rm`. -/
private meta def trace (text : String) (rm : RunModels) : IO String := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => throw <| .userError s!"read: {e}"
  | .ok m =>
    let opts : RunOptions := { models := rm }
    return runModuleThen m (.str (.str .base "__main__") "<module>") "__main__" [] opts

/-- The verdict of the program `name` of the suite `suite`, whose pinned verdicts are `pinned`, or
the reason the test fails on it. -/
private meta def runCase (suite : Suite) (pythonCmd : System.FilePath) (update : Bool)
    (adapters : String) (pinned : Array Entry) (name : String) : IO (Except String Entry) :=
  IO.FS.withTempDir fun tmp => do
  let pyFile := suite.dir / s!"{name}.py"
  let golden := suite.dir / s!"{name}{goldenSuffix}"
  let theirs ← if update then SemDiff.cpythonTrace pythonCmd pyFile
    else if ← golden.pathExists then IO.FS.readFile golden
    else return .error s!"{name}: missing {golden}; run with SEM_UPDATE=1"
  if update then IO.FS.writeFile golden theirs
  -- A documented difference holds only for the run's own trace, which its golden pins.
  let pin := suite.dir / s!"{name}{knownSuffix}"
  let known ← match ← SemDiff.knownOf pinned name pin update with
    | .ok k => pure k
    | .error e => return .error e
  let prog ← moduleText pythonCmd tmp pyFile "__main__"
  let ours ← trace (merged prog adapters) suite.models
  -- Without model modules, the adapters' functions in the module change nothing.
  let bare ← trace prog {}
  let withAdapters ← trace (merged prog adapters) {}
  if let some why ← bindsCheck (merged prog adapters) suite.models then
    return .error s!"{name}: {why}"
  unless bare == withAdapters do
    return .error s!"{name}: without model modules, the adapters' functions change the run:\n\
      {bare}\nwith them:\n{withAdapters}"
  let verdict := if suite.counterExamples then counterVerdict name ours theirs known
    else SemDiff.judge name (.trace ours) theirs known
  match verdict with
  | .error e => return .error e
  | .ok v => do
    if update && v matches .known _ then IO.FS.writeFile pin ours
    return .ok ⟨name, v⟩

/-- Runs the suite `suite`, prints its counts, and gives its failures. -/
private meta def runSuite (pythonCmd : System.FilePath) (update : Bool) (suite : Suite) :
    IO (Array String) := IO.FS.withTempDir fun tmp => do
  let verdictFile := suite.dir / "expected.txt"
  let pinned ← if ← verdictFile.pathExists then
      match Diff.parse (← IO.FS.readFile verdictFile) with
      | .ok es => pure es
      | .error e => throw <| .userError s!"{verdictFile}: {e}"
    else pure #[]
  let adapters ← moduleText pythonCmd tmp (suite.dir / "adapters.py") ModelModules.adapters
  let mut names : Array String := #[]
  for f in ← suite.dir.readDir do
    if f.path.extension == some "py" && f.fileName != "adapters.py" then
      names := names.push (f.path.fileStem.getD "")
  names := names.qsort (· < ·)
  let mut failures : Array String := #[]
  -- Every golden belongs to a program, and every pin of a run's own trace to a `known` one.
  let knownNames := pinned.filterMap fun e => match e.verdict with | .known _ => some e.path | _ => none
  for f in ← suite.dir.readDir do
    if f.fileName.endsWith goldenSuffix then
      unless names.contains (f.fileName.dropEnd goldenSuffix.length).toString do
        if update then IO.FS.removeFile f.path
        else failures := failures.push s!"{f.path}: golden for no program"
    if f.fileName.endsWith knownSuffix && !update then
      unless knownNames.contains (f.fileName.dropEnd knownSuffix.length).toString do
        failures := failures.push s!"{f.path}: pinned trace for no documented difference"
  let tasks ← names.mapM fun n => IO.asTask (runCase suite pythonCmd update adapters pinned n)
  let mut now : Array Entry := #[]
  for (n, t) in names.zip tasks do
    match ← IO.wait t with
    | .ok (.ok e) => now := now.push e
    | .ok (.error msg) => failures := failures.push msg
    | .error err => failures := failures.push s!"{n}: {err}"
  if failures.isEmpty then
    for c in ← Diff.checkOrUpdate verdictFile now update do
      failures := failures.push c.render
    if update then
      for f in ← suite.dir.readDir do
        if f.fileName.endsWith knownSuffix then
          let n := (f.fileName.dropEnd knownSuffix.length).toString
          unless now.any fun e => e.path == n && e.verdict matches .known _ do IO.FS.removeFile f.path
  let count (p : Diff.Verdict → Bool) := (now.filter (p ·.verdict)).size
  IO.println s!"ModelImportsDiffTest {suite.name}: {count (· == .agree)} agree, \
    {count (fun | .gap _ => true | _ => false)} gap, {count (fun | .known _ => true | _ => false)} \
    known, of {names.size}"
  return failures

#eval withPython fun pythonCmd => do
  let update := (← IO.getEnv "SEM_UPDATE").isSome
  let mut failures : Array String := #[]
  for suite in suites do
    failures := failures ++ (← runSuite pythonCmd update suite)
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| .userError s!"ModelImportsDiffTest: {failures.size} failure(s)"

end StrataPython.ModelImportsDiffTest
