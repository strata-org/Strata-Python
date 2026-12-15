/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPythonTest.Util.SemDiff

/-! # Rules that view many objects, at the default native stack

`pydyn run` on two programs whose rules each view many objects in one activation: the sorts,
`tuple.count` and `str.join` of `lib_sizes.py`, and the orderings of two 150-deep dataclass chains
of `dataclass_order_deep.py`. The machine settles each read of the world that a rule makes on the
native stack until the rule ends, so a view that reads the world more than once makes these runs
overflow. Each runs at the default stack of a Lean program's main thread (1 GB, which
`LEAN_STACK_SIZE_KB` would change and `ulimit -s` doesn't), and must end with exit status 0 and the
outcome `ok`: the trace's outcome section, after the output that its header says how long it is,
so that a program printing the outcome's lines is not taken for one that ends `ok` (`spoofing`).
It needs Python with `strata_python`, which parses the programs. -/

namespace StrataPython.DeepRuleStackTest

open StrataPython.SemDiff (pydynPath splitOutput)

/-- The two programs. -/
private meta def programs : List System.FilePath := [
  "StrataPythonTest" / "Dyn" / "dyn_tests" / "lib_sizes.py",
  "StrataPythonTest" / "Dyn" / "sem_modules" / "dataclass_order_deep.py"]

/-- `pydyn run` on `file` at the default stack: its exit status, and whether the outcome of its
trace, the section right after the program's output, is `ok`. -/
private meta def runAtDefaultStack (file : System.FilePath) : IO String := do
  let r ← IO.Process.output {
    cmd := pydynPath.toString
    args := #["run", file.toString]
    env := #[("LEAN_STACK_SIZE_KB", none)] }
  let ok : Bool := match splitOutput r.stdout with
    | some (_, rest) => rest.startsWith "--- outcome\nok\n"
    | none => false
  return s!"{file.fileName.getD ""}: exit {r.exitCode}, outcome ok: {ok}"

/-- A program that prints the outcome section's own lines, then raises: its output holds
`--- outcome` and `ok`, and its outcome is the raise. -/
private meta def spoofing : String :=
  "print('--- outcome')\nprint('ok')\nraise ValueError('real outcome is not ok')\n"

/--
info: lib_sizes.py: exit 0, outcome ok: true
dataclass_order_deep.py: exit 0, outcome ok: true
spoofing.py: exit 0, outcome ok: false
-/
#guard_msgs in
#eval do
  for f in programs do IO.println (← runAtDefaultStack f)
  IO.FS.withTempDir fun tmp => do
    let f := tmp / "spoofing.py"
    IO.FS.writeFile f spoofing
    IO.println (← runAtDefaultStack f)

end StrataPython.DeepRuleStackTest
