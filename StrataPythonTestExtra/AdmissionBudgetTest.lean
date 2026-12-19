/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Admission.Budget
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # How PyLate v0's work per charged step grows

Runs the checks of `StrataPythonTest/Admission/Budget.lean`, whose doc says what they check. First
its checks of the steps on one of `n` objects, of the steps that go over the state once, and of the
runs through the program's exception classes, as compiled code, through `admissionTests budget`: its
last line must name the number of each that it checked. Then its heartbeat check, in Lean's
interpreter. It needs CPython, which parses the generated programs. The test runs the executable as
it is in `.lake/build/bin`: `lake test` rebuilds it, but before a direct run of this file, run
`lake build admissionTests`. It writes the measurements to
`.lake/build/testMeasurements/AdmissionBudgetTest.txt`, which the release build prints. -/

open StrataPython (withPython)
open StrataPython.Dyn
open StrataPython.AdmissionBudgetTest
  (checkHeartbeats fanoutCount fewObjects manyObjects onePassCount opaqueCount)

#eval withPython fun _ =>
  TestUtil.runTestExe "admissionTests" (args := #["budget"]) (lastLine := true)
    (output := some (".lake" / "build" / "testMeasurements" / "AdmissionBudgetTest.txt")) do
    return s!"AdmissionBudgetTest: each of the {fanoutCount} steps on one of n objects pays for each \
      of them or skips them, each of the {onePassCount} steps that go over the state once grows at \
      most twice in time per charged step from {fewObjects} to {manyObjects} objects, and each of the \
      {opaqueCount} runs \
      through 640 exception classes charges for them\n"

#eval checkHeartbeats
