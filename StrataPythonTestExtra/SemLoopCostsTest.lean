/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Ten loops cost at most their targets an iteration

Runs `pydyn run` three times on each of ten loops of 1,000,000 iterations, and three times on each
loop's setup alone, and keeps the smallest CPU time of each program, so that a slower run on a busy
machine doesn't count. A loop's cost an iteration is its program's CPU time minus its setup's,
divided by 1,000,000, so it includes the loop's own step. The loops are an empty loop, `print`, a
`try` whose `except` catches, `l += [i]`, `d[i] = i`, `del d[i]` (its setup is the dict's
writes), `o.x = i`, a call of a Python function, `enumerate` of a list, and `reversed` of a dict
(its setup is the dict's writes). The test fails if a run doesn't end with the outcome `ok`, or
if a loop costs more than its target. Each target is the cost measured when it was set, plus about
25% for the code's layout and the machine (docs/PythonToDyn.md §13.6). The runs take about 10
minutes of CPU time, so the test runs only when `SEM_LOOPS` is set, as the other loops tests do.
-/

namespace StrataPython.SemLoopCostsTest

/-- The loops' number of iterations. -/
private meta def n : Nat := 1000000

/-- The `n` writes of `d[i] = i` into a new dict `d`. -/
private meta def dictWrites : String := s!"d = \{}\nfor i in range({n}):\n    d[i] = i\n"

/-- Each loop's name, its setup, the setup followed by the loop, and its target in ns an
iteration. -/
private meta def loops : List (String × String × String × Nat) := [
  ("empty loop", "", s!"for i in range({n}):\n    pass\n", 6000),
  ("print", "", s!"for i in range({n}):\n    print(i)\n", 39000),
  ("try and except", "", s!"for i in range({n}):\n    try:\n        raise ValueError\n    \
    except ValueError:\n        pass\n", 61000),
  ("list append", "", s!"l = []\nfor i in range({n}):\n    l += [i]\n", 27000),
  ("dict write", "", dictWrites, 21000),
  ("dict deletion", dictWrites, dictWrites ++ s!"for i in range({n}):\n    del d[i]\n", 17000),
  ("attribute write", "class A:\n    pass\no = A()\n",
    s!"class A:\n    pass\no = A()\nfor i in range({n}):\n    o.x = i\n", 32000),
  ("call", "def f(x):\n    return x\n",
    s!"def f(x):\n    return x\nfor i in range({n}):\n    f(i)\n", 28000),
  ("enumerate", s!"l = list(range({n}))\n",
    s!"l = list(range({n}))\nfor i, x in enumerate(l):\n    pass\n", 29000),
  ("reversed dict", dictWrites, dictWrites ++ "for k in reversed(d):\n    pass\n", 21000)]

/-- A Python program that runs `pydyn run FILE` and prints whether it ended with exit code 0 and
the outcome `ok`, and its CPU time in ms (user and system). -/
private meta def cpuTime : String :=
  "import resource, subprocess, sys\n\
   r = subprocess.run(sys.argv[1:], capture_output=True)\n\
   u = resource.getrusage(resource.RUSAGE_CHILDREN)\n\
   ok = r.returncode == 0 and b'\\n--- outcome\\nok\\n' in r.stdout\n\
   print(int(ok), int((u.ru_utime + u.ru_stime) * 1000))\n"

/-- The CPU time in ms of one run of `pydyn run` on `program`; fails unless the run ends with exit
code 0 and the outcome `ok`. -/
private meta def runOnce (python dir : System.FilePath) (program : String) : IO Nat := do
  let file := dir / "loop.py"
  IO.FS.writeFile file program
  let r ← IO.Process.output
    { cmd := python.toString
      args := #["-c", cpuTime, SemDiff.pydynPath.toString, "run", file.toString] }
  match (r.stdout.trimAscii.toString.splitOn " ").map String.toNat? with
  | [some 1, some ms] => return ms
  | _ => throw <| .userError s!"SemLoopCostsTest: a run did not end with the outcome ok:\n\
      {program}\n{r.stdout}{r.stderr}"

/-- Measures each loop and checks it against its target; with `n` = 1,000,000, a difference of
CPU times in ms is a cost in ns an iteration.  It runs every program once, three times over, and
keeps each program's smallest time, so that a spike of the machine's load in one round doesn't
reach all three runs of one program. -/
private meta def run : IO Unit := do
  if (← IO.getEnv "SEM_LOOPS").isNone then
    IO.println "SEM_LOOPS not set; SemLoopCostsTest skips its loops."
    return
  StrataPython.withPython fun python => IO.FS.withTempDir fun dir => do
    -- The programs, each once, so that a setup that two loops share runs once a round.
    let mut programs : List String := []
    for (_, setup, program, _) in loops do
      for p in [setup, program] do
        if !programs.contains p then programs := programs ++ [p]
    let mut times : List (String × Nat) := []
    for _ in [0:3] do
      for p in programs do
        let ms ← runOnce python dir p
        times := match times.lookup p with
          | some t => (p, min t ms) :: times.filter (·.1 != p)
          | none => (p, ms) :: times
    let mut failures : Array String := #[]
    for (name, setup, program, target) in loops do
      let cost := (times.lookup program).getD 0 - (times.lookup setup).getD 0
      IO.println s!"SemLoopCostsTest: {name}: {cost} ns an iteration, target {target} ns"
      if cost > target then failures := failures.push s!"{name}: {cost} ns, more than {target} ns"
    unless failures.isEmpty do
      throw <| .userError s!"SemLoopCostsTest: {", ".intercalate failures.toList}"

#eval run

end StrataPython.SemLoopCostsTest
