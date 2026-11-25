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

/-! # How the time of the rules for PySpec models grows

Runs `Admission.check` with PySpec models on generated programs of two sizes, `n` and `4 * n`,
three times each, with the sizes alternating, and takes each size's least time and least
heartbeats, as `AdmissionSpeedTest` does. A pass that is linear in the size does about four times
as much work on `4 * n`, and a quadratic one up to sixteen times. The heartbeat bound is five times
by default (`heartbeatTenths`), and the time bound is eight times by default (`factor`), with 100 ms
of slack. `model_name_chain` binds a chain of `n` module-level names, each to the one before, from a
model class, and has 9 more small modules that use the model: resolving each name anew is quadratic.
The pass rejects each name of the chain, a model class used as a value. `model_class_members` reads
each of the `n` methods of a model class through the class: a lookup that scans the class's
declaration is quadratic. `model_alias_chain_calls` calls the last of a chain of `n` aliases of a
program function `n` times: resolving each callee anew through the chain is quadratic. Its module
makes a `frozenset`, which PyLate v0's reader refuses, so the time is that of the pass's own rules.
`model_callbacks_by_name` passes `n` lists by name to a model function, one per call: looking for
each name's occurrences among all the module's nodes is quadratic.
`model_callbacks_by_comprehension` passes `n` dicts that dict comprehensions build, one per call:
looking for each call's scope among all the scopes of the module, each comprehension one, is
quadratic. `model_callbacks_same_name_display` and `model_callbacks_same_name_comprehension` bind
one name in each of `n` functions, to a display or to a dict comprehension, and pass it to a model
function: reading all the module's occurrences of the name at each call is quadratic.

As in `AdmissionSpeedTest`, the time bound is checked only with `ADMISSION_SPEED_TIME=1`, and the
fastest run of each size must always take less than ten minutes (`timeLimitMs`). On the two
same-name programs, a scan of all the module's occurrences of the name at each call adds only about
one heartbeat for each occurrence that it reads, so their heartbeat bound is 4.1 times
(`heartbeatTenths`): with such a scan, the larger program takes about 4.3 times the heartbeats of
the smaller one, and without it 4.0 times. Their time bound is five times (`factor`): with such a
scan, the larger program takes about six times as long as the smaller one, and without it about four
times.
-/

namespace StrataPython.ModelSpeedTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)
open StrataPython.Specs

/-- A generated program with its models: its modules for size `n`, each as the module's name and
source, and the models for size `n`. -/
private structure SpeedProgram where
  name : String
  n : Nat
  modules : Nat → List (String × String)
  models : Nat → Array StrataPython.Admission.Model.ModelInput
  /-- The most that the time for `4 * n` may be, as a multiple of the time for `n`, with 100 ms of
  slack. Checked only with `ADMISSION_SPEED_TIME=1`. -/
  factor : Nat := 8
  /-- The most that the heartbeats for `4 * n` may be, in tenths of the heartbeats for `n`. -/
  heartbeatTenths : Nat := 50
  /-- Whether the pass admits the program at both sizes. -/
  admitted : Bool := true

private meta def int : SpecType :=
  .ident .none { pythonModule := ModuleName.ofString! "builtins", name := "int" } #[]

/-- A model module `lib` with a class `C` whose methods are `names`, each with the parameter `self`
of type `C`, as PySpec gives it, and returning an `int`. -/
private meta def classModel (names : List String) : Array StrataPython.Admission.Model.ModelInput :=
  let cls : PythonIdent := { pythonModule := ModuleName.ofString! "lib", name := "C" }
  let self : Arg := { name := "self", type := .ident .none cls #[] }
  let methods := names.toArray.map fun m =>
    { (default : FunctionDecl) with name := m, returnType := int, args := { args := #[self], kwonly := #[] } }
  #[{ module := ModuleName.ofString! "lib", version := none,
      sigs := #[.classDef { loc := .none, name := "C", methods }] }]

/-- A model module `lib` with a function `send(items: List[str]) -> int`. -/
private meta def sendModel : Array StrataPython.Admission.Model.ModelInput :=
  let str : SpecType := .ident .none { pythonModule := ModuleName.ofString! "builtins", name := "str" } #[]
  let list : PythonIdent := { pythonModule := ModuleName.ofString! "typing", name := "List" }
  let items : Arg := { name := "items", type := .ident .none list #[str] }
  let send : FunctionDecl :=
    { (default : FunctionDecl) with name := "send", returnType := int, args := { args := #[items], kwonly := #[] } }
  #[{ module := ModuleName.ofString! "lib", version := none, sigs := #[.functionDecl send] }]

/-- A model module `lib` with a function `count(sizes: Dict[str, int]) -> int`. -/
private meta def countModel : Array StrataPython.Admission.Model.ModelInput :=
  let str : SpecType := .ident .none { pythonModule := ModuleName.ofString! "builtins", name := "str" } #[]
  let dict : PythonIdent := { pythonModule := ModuleName.ofString! "typing", name := "Dict" }
  let sizes : Arg := { name := "sizes", type := .ident .none dict #[str, int] }
  let count : FunctionDecl :=
    { (default : FunctionDecl) with name := "count", returnType := int, args := { args := #[sizes], kwonly := #[] } }
  #[{ module := ModuleName.ofString! "lib", version := none, sigs := #[.functionDecl count] }]

/-- A model module `lib` with a function `take(names: Dict[str, bool], n: int) -> int`. -/
private meta def takeModel : Array StrataPython.Admission.Model.ModelInput :=
  let str : SpecType := .ident .none { pythonModule := ModuleName.ofString! "builtins", name := "str" } #[]
  let bool : SpecType := .ident .none { pythonModule := ModuleName.ofString! "builtins", name := "bool" } #[]
  let dict : PythonIdent := { pythonModule := ModuleName.ofString! "typing", name := "Dict" }
  let names : Arg := { name := "names", type := .ident .none dict #[str, bool] }
  let n : Arg := { name := "n", type := int }
  let take : FunctionDecl :=
    { (default : FunctionDecl) with name := "take", returnType := int, args := { args := #[names, n], kwonly := #[] } }
  #[{ module := ModuleName.ofString! "lib", version := none, sigs := #[.functionDecl take] }]

/-- `n` functions, each of which binds the name `d` to `value` and passes it to `lib.take`. -/
private meta def sameName (value : String) (n : Nat) : String :=
  "import lib\n\n\n" ++ String.join ((List.range n).map fun i =>
    s!"def f{i}() -> int:\n    d = " ++ value ++ "\n    return lib.take(d, 1)\n\n\n")

private meta def programs : List SpeedProgram := [
  { name := "model_name_chain", n := 500, admitted := false
    modules := fun n => ("main", "from lib import C\nx0 = C\n" ++
      String.join ((List.range n).map fun i => s!"x{i + 1} = x{i}\n")) ::
      (List.range 9).map fun i => (s!"m{i}", "import lib\ny = lib.C.fetch(lib.C())\n")
    models := fun _ => classModel ["fetch"] },
  { name := "model_class_members", n := 50
    modules := fun n => [("main", "import lib\nc = lib.C()\n" ++
      String.join ((List.range n).map fun i => s!"x{i} = lib.C.m{i}(c)\n"))]
    models := fun n => classModel ((List.range n).map (s!"m{·}")) },
  { name := "model_alias_chain_calls", n := 100
    modules := fun n => [("main", "import lib\nS = frozenset()\n\n\ndef g() -> int:\n    return 1\n\n\n" ++
      "g0 = g\n" ++ String.join ((List.range (n - 1)).map fun i => s!"g{i + 1} = g{i}\n") ++
      String.join ((List.range n).map fun i => s!"x{i} = g{n - 1}()\n"))]
    models := fun _ => classModel ["fetch"] },
  { name := "model_callbacks_by_name", n := 250
    modules := fun n => [("main", "import lib\n\n\ndef main() -> int:\n" ++
      String.join ((List.range n).map fun i => s!"    x{i} = [\"a\"]\n    lib.send(x{i})\n") ++
      "    return 0\n")]
    models := fun _ => sendModel },
  { name := "model_callbacks_by_comprehension", n := 250
    modules := fun n => [("main", "import lib\n\n\ndef main() -> int:\n" ++
      String.join ((List.range n).map fun i =>
        s!"    x{i} = " ++ "{k: 1 for k in [\"a\"]}\n" ++ s!"    lib.count(x{i})\n") ++
      "    return 0\n")]
    models := fun _ => countModel },
  { name := "model_callbacks_same_name_display", n := 500, factor := 5, heartbeatTenths := 41
    modules := fun n => [("main", sameName "{\"a\": True}" n)]
    models := fun _ => takeModel },
  { name := "model_callbacks_same_name_comprehension", n := 500, factor := 5, heartbeatTenths := 41
    modules := fun n => [("main", sameName "{k: True for k in [\"a\"]}" n)]
    models := fun _ => takeModel }]

private meta def parse (pythonCmd tmpDir pyFile : System.FilePath) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) := do
  let ionPath ← compilePython pythonCmd pyFile tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .ok stmts => pure stmts
  | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"

/-- The parsed modules of `prog` at size `n`. -/
private meta def load (pythonCmd tmpDir : System.FilePath) (prog : SpeedProgram) (n : Nat) :
    IO (Array StrataPython.Admission.Module) := do
  let mut out : Array StrataPython.Admission.Module := #[]
  for (name, source) in prog.modules n do
    let dir := tmpDir / s!"{prog.name}-{n}" / name
    IO.FS.createDirAll dir
    let file := dir / "m.py"
    IO.FS.writeFile file source
    out := out.push { name, stmts := ← parse pythonCmd dir file, source }
  return out

/-- One run of `Admission.check` on `modules` with `models`: its time in milliseconds, its
heartbeats, and whether it admits them. -/
private meta def run (modules : Array StrataPython.Admission.Module)
    (models : Array StrataPython.Admission.Model.ModelInput) : IO (Nat × Nat × Bool) := do
  let start ← IO.monoMsNow
  let beats ← IO.getNumHeartbeats
  let verdict := StrataPython.Admission.check (if start == 0 then #[] else modules) models
  -- Print the verdict before the clock is read again, so that it is computed in between.
  let admitted := verdict.admitted
  IO.print (if admitted then "." else "x")
  let beats' ← IO.getNumHeartbeats
  return ((← IO.monoMsNow) - start, beats' - beats, admitted)

/-- The most time, in milliseconds, that the fastest run of each size may take, whether or not the
time bounds are checked. -/
private meta def timeLimitMs : Nat := 600000

#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let mut failures : Array String := #[]
  let timed := (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1"
  for prog in programs do
    let small ← load pythonCmd tmpDir prog prog.n
    let large ← load pythonCmd tmpDir prog (4 * prog.n)
    let mut s := (0, 0, true)
    let mut l := (0, 0, true)
    for i in [0:3] do
      let a ← run small (prog.models prog.n)
      let b ← run large (prog.models (4 * prog.n))
      s := if i == 0 then a else (min s.1 a.1, min s.2.1 a.2.1, a.2.2)
      l := if i == 0 then b else (min l.1 b.1, min l.2.1 b.2.1, b.2.2)
    let ((t1, h1, a1), (t2, h2, a2)) := (s, l)
    IO.println (s!"\n{prog.name}: {t1} ms and {h1} heartbeats for {prog.n}, " ++
      s!"{t2} ms and {h2} heartbeats for {4 * prog.n}")
    if a1 != prog.admitted || a2 != prog.admitted then
      let expected :=
        if prog.admitted then "rejected, expected admitted" else "admitted, expected rejected"
      failures := failures.push s!"{prog.name}: {expected}"
    if timed && t2 > prog.factor * t1 + 100 then
      failures := failures.push (s!"{prog.name}: {t2} ms for {4 * prog.n}, " ++
        s!"more than {prog.factor} times {t1} ms for {prog.n}")
    if max t1 t2 > timeLimitMs then
      failures := failures.push s!"{prog.name}: {max t1 t2} ms, more than {timeLimitMs} ms"
    if 10 * h2 > prog.heartbeatTenths * h1 then
      let bound := s!"{prog.heartbeatTenths / 10}.{prog.heartbeatTenths % 10}"
      failures := failures.push (s!"{prog.name}: {h2} heartbeats for {4 * prog.n}, " ++
        s!"more than {bound} times {h1} for {prog.n}")
  if !failures.isEmpty then
    throw <| IO.userError s!"ModelSpeedTest: {", ".intercalate failures.toList}"
  let checked := if timed then "time and heartbeat bounds" else "heartbeat bound"
  IO.println s!"ModelSpeedTest: every program stays within its {checked}"

end StrataPython.ModelSpeedTest
