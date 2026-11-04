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

/-! # How the admission pass's time grows

Runs `Admission.check` on generated programs of two sizes, `n` and `4 * n`, three times each, with
the sizes alternating, so that a slow phase of the machine slows both, and takes each size's least
time and least heartbeats (`IO.getNumHeartbeats`, which counts the runtime's small allocations). A
pass that is linear in the program's size does about four times as much work on `4 * n`, and a
quadratic one up to sixteen times. The heartbeat ratio is the deterministic check: the machine's
load doesn't change it, so its bound is tight, five times (`heartbeatFactor`). The time ratio is a
loose check for quadratic work that doesn't allocate, once that work dominates the run; at these
sizes only the heartbeat check catches the known regression of `submodule_reads`. The time bound is
eight times (`factor`), the geometric mean of four and sixteen, with 100 ms of slack. A walk that
copies the scopes' names at every node is quadratic on `assignments`, a scan of the top-level
statements at every read of a submodule is quadratic on `submodule_reads`, and a walk of each
function's body for every scope that encloses it is quadratic on `nested_functions`, whose
functions are nested `n` deep: with them, the larger program's heartbeats are about 16, 7 and 13
times the smaller one's. A copy of a function's names for each comprehension or `lambda` in it is
quadratic on `scope_bindings`, about 14 times. The first two programs and `scope_bindings` import
a program module, which keeps any analysis of a module that another one imports out of the time.

When the machine's load changes between the small and the large runs, as it does in a build of the
whole package, the time ratio of linear work can pass its bound. In one such build, a program whose
heartbeats grow about six times took eleven times as long at `4 * n`. So the time bounds are checked
only with `ADMISSION_SPEED_TIME=1`, e.g. on a quiet machine with
`ADMISSION_SPEED_TIME=1 lake env lean StrataPythonTestExtra/AdmissionSpeedTest.lean`. The test
always checks the heartbeat bounds, and that the fastest run of each size takes less than ten
minutes (`timeLimitMs`), so that a program that takes far too long fails in the build too.
-/

namespace StrataPython.AdmissionSpeedTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

/-- A generated program: its modules for size `n`, each as the module's name and source. -/
private structure SpeedProgram where
  name : String
  n : Nat
  modules : Nat → List (String × String)
  /-- The most that the time for `4 * n` may be, as a multiple of the time for `n`, with 100 ms of
  slack. Checked only with `ADMISSION_SPEED_TIME=1`. -/
  factor : Nat := 8
  /-- The most that the heartbeats for `4 * n` may be, as a multiple of the heartbeats for `n`. -/
  heartbeatFactor : Nat := 5

/-- The functions `f0` to `f{n-1}`, each defined in the one before it, each with 10 assignments,
and a call of `f0`. -/
private meta def nestedFunctions (n : Nat) : String :=
  let pad (k : Nat) := "".pushn ' ' (4 * k)
  let opens := (List.range n).map fun i => s!"{pad i}def f{i}(a):\n" ++
    String.join ((List.range 10).map fun j => s!"{pad (i + 1)}x{j} = {j}\n")
  let closes := (List.range n).reverse.map fun i =>
    pad (i + 1) ++ (if i + 1 == n then "return a\n" else s!"return f{i + 1}(a)\n")
  String.join opens ++ String.join closes ++ "\n\nprint(f0(1))\n"

private meta def programs : List SpeedProgram := [
  -- A function with `n` assignments.
  { name := "assignments", n := 500
    modules := fun n => [("a", "y = 1\n"), ("main", "import a\n\n\ndef h():\n" ++
      String.join ((List.range n).map fun i => s!"    x{i} = {i}\n") ++ "    return x0\n\n\nh()\n")] },
  -- `n` top-level reads of a submodule.
  { name := "submodule_reads", n := 1000
    modules := fun n => [("pkg", ""), ("pkg.b", "real = 3\n"),
      ("main", "import pkg.b\n" ++ String.join ((List.range n).map fun i =>
        s!"x{i} = pkg.b.real\n"))] },
  -- `n` functions, each with 10 assignments, each but the first defined in the one before it.
  { name := "nested_functions", n := 10, modules := fun n => [("main", nestedFunctions n)] },
  -- A function with `n` names, each bound once to a dict comprehension, and `n` names, each bound
  -- once to a `lambda` with a parameter.
  { name := "scope_bindings", n := 100
    modules := fun n => [("a", "y = 1\n"), ("main", "import a\n\n\ndef h() -> int:\n" ++
      String.join ((List.range n).map fun i =>
        s!"    x{i} = " ++ "{k: True for k in [\"a\"]}\n" ++ s!"    f{i} = lambda b: b\n") ++
      "    return len(x0)\n\n\nh()\n")] }]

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
  let mods := prog.modules n
  let mut modules : Array StrataPython.Admission.Module := #[]
  for (name, source) in mods do
    let dir := tmpDir / s!"{prog.name}-{n}" / name
    IO.FS.createDirAll dir
    let file := dir / "m.py"
    IO.FS.writeFile file source
    let isPackage := mods.any fun (m, _) => m.startsWith (name ++ ".")
    modules := modules.push { name, stmts := ← parse pythonCmd dir file, isPackage }
  return modules

/-- One run of `Admission.check` on `modules`: its time in milliseconds, its heartbeats, and
whether it admits them. -/
private meta def run (modules : Array StrataPython.Admission.Module) : IO (Nat × Nat × Bool) := do
  let start ← IO.monoMsNow
  let beats ← IO.getNumHeartbeats
  let verdict := StrataPython.Admission.check (if start == 0 then #[] else modules)
  -- Print the verdict before the clock is read again, so that it is computed in between.
  let admitted := verdict.admitted
  IO.print (if admitted then "." else "x")
  let beats' ← IO.getNumHeartbeats
  return ((← IO.monoMsNow) - start, beats' - beats, admitted)

/-- The least time and the least heartbeats of three runs on `small` and three on `large`, which
alternate, and whether the pass admits each. -/
private meta def measure (small large : Array StrataPython.Admission.Module) :
    IO ((Nat × Nat × Bool) × (Nat × Nat × Bool)) := do
  let mut s := (0, 0, true)
  let mut l := (0, 0, true)
  for i in [0:3] do
    let a ← run small
    let b ← run large
    s := if i == 0 then a else (min s.1 a.1, min s.2.1 a.2.1, a.2.2)
    l := if i == 0 then b else (min l.1 b.1, min l.2.1 b.2.1, b.2.2)
  return (s, l)

/-- The most time, in milliseconds, that the fastest run of each size may take, whether or not the
time bounds are checked. -/
private meta def timeLimitMs : Nat := 600000

#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let mut failures : Array String := #[]
  let timed := (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1"
  for prog in programs do
    let ((small, smallBeats, a1), (large, largeBeats, a2)) ←
      measure (← load pythonCmd tmpDir prog prog.n) (← load pythonCmd tmpDir prog (4 * prog.n))
    IO.println (s!"\n{prog.name}: {small} ms and {smallBeats} heartbeats for {prog.n}, " ++
      s!"{large} ms and {largeBeats} heartbeats for {4 * prog.n}")
    if !(a1 && a2) then failures := failures.push s!"{prog.name}: rejected, expected admitted"
    if timed && large > prog.factor * small + 100 then
      failures := failures.push (s!"{prog.name}: {large} ms for {4 * prog.n}, " ++
        s!"more than {prog.factor} times {small} ms for {prog.n}")
    if max small large > timeLimitMs then
      failures := failures.push s!"{prog.name}: {max small large} ms, more than {timeLimitMs} ms"
    if largeBeats > prog.heartbeatFactor * smallBeats then
      failures := failures.push (s!"{prog.name}: {largeBeats} heartbeats for {4 * prog.n}, " ++
        s!"more than {prog.heartbeatFactor} times {smallBeats} for {prog.n}")
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionSpeedTest: {", ".intercalate failures.toList}"
  let checked := if timed then "time and heartbeat bounds" else "heartbeat bound"
  IO.println s!"AdmissionSpeedTest: every program stays within its {checked}"

end StrataPython.AdmissionSpeedTest
