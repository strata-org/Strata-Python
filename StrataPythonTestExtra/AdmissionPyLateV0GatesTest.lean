/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

/-! # The gates of the admission pass's PyLate v0

Runs the gates of the admission pass's copy of PyLate v0
(`StrataPython/Admission/PyLateV0/harness/gates.py`) at the tier that `PYLATE_GATES` names, so that
they run beside the other test files. The release build sets `PYLATE_GATES`, `fast` by default, and
afterwards fails unless the result file that this test writes says that every gate passed
(`check_admission_pylate_v0_gates` in `build-tools/bin/custom-build`).

* `PYLATE_GATES` unset, as in a plain `lake test`: the gates don't run, and the test passes.
* `off`: the test passes, and the release prints its warning.
* `fast`, `full` or `fuzz`: the gates run with `PYLATE_GATES_JOBS` worker processes, sixteen or
  `LEAN_NUM_THREADS` if that is fewer, and with `PYLATE_GATES_LIBRARY_PATH` before
  `LD_LIBRARY_PATH`. The test fails unless every gate passes; then it writes
  `.lake/build/admissionPyLateV0Gates.result`: the line `<tier>: N gates, 0 failed`, then the gates'
  own lines, which the release prints.
* Any other value fails.

The gates run the analyzer `.lake/build/bin/admissionPyLateV0`, which the test driver needs, and
CPython (`PYTHON`). -/

meta def resultFile : System.FilePath := ".lake" / "build" / "admissionPyLateV0Gates.result"

/-- The number of gates in the last line of `gates.py`'s output, `N gates, 0 failed, T s total`, if
that line says that at least one gate ran and every gate passed. -/
meta def passedGates (stdout : String) : Option Nat :=
  match ((stdout.splitOn "\n").filter (!·.isEmpty)).getLast? with
  | some last =>
    match last.splitOn " gates, 0 failed, " with
    | [n, _] => n.toNat?.filter (· > 0)
    | _ => none
  | none => none

#guard passedGates "ok   inventory\n\n11 gates, 0 failed, 1.0s total\n" == some 11
#guard passedGates "11 gates, 1 failed, 1.0s total\n" == none
#guard passedGates "FAIL x 11 gates, 0 failed, 1.0s total\n" == none
#guard passedGates "0 gates, 0 failed, 0.0s total\n" == none
#guard passedGates "11 gates, 0 failed, 1.0s total\nlater\n" == none

#eval show IO Unit from do
  if ← resultFile.pathExists then IO.FS.removeFile resultFile
  match ← IO.getEnv "PYLATE_GATES" with
  | none => IO.println "AdmissionPyLateV0GatesTest: PYLATE_GATES is unset, so the gates don't run"
  | some "off" => IO.println "AdmissionPyLateV0GatesTest: PYLATE_GATES=off, so the gates don't run"
  | some tier =>
    unless ["fast", "full", "fuzz"].contains tier do
      throw <| .userError s!"PYLATE_GATES='{tier}' not recognized; use one of: off|fast|full|fuzz"
    let some python ← IO.getEnv "PYTHON"
      | throw <| .userError "PYTHON is unset: the gates need CPython with strata_python installed"
    let threads := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 16
    let jobs := max 1 (min 16 threads)
    let libraries := match ← IO.getEnv "PYLATE_GATES_LIBRARY_PATH", ← IO.getEnv "LD_LIBRARY_PATH" with
      | some lib, some ld => #[("LD_LIBRARY_PATH", some s!"{lib}:{ld}")]
      | some lib, none => #[("LD_LIBRARY_PATH", some lib)]
      | none, _ => #[]
    let out ← IO.Process.output {
      cmd := python
      args := #["StrataPython/Admission/PyLateV0/harness/gates.py", s!"--{tier}"]
      env := #[("PYLATE_GATES_JOBS", some (toString jobs))] ++ libraries }
    match passedGates out.stdout with
    | some n =>
      if out.exitCode == 0 then
        IO.FS.writeFile resultFile (s!"{tier}: {n} gates, 0 failed\n" ++ out.stdout)
        return
    | none => pure ()
    throw <| .userError s!"the gates (--{tier}) failed, exit {out.exitCode}:\n{out.stdout}\n\
      {out.stderr}"
