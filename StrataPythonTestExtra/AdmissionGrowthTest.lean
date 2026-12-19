/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # How three steps of the admission pass grow with the module

Runs `admissionTests growth`, the checks of `StrataPythonTest/Admission/Growth.lean`, as compiled
code: each step's time on a module four times larger must be at most seven times its time on the
smaller one, and nine times for PyLate v0's lowering. It needs CPython, which parses the generated
modules. The test runs the executable as it is in `.lake/build/bin`: `lake test` rebuilds it, but
before a direct run of this file, run `lake build admissionTests`. It writes the measured times to
`.lake/build/testMeasurements/AdmissionGrowthTest.txt`, which the release build prints. -/

open StrataPython (withPython)
open StrataPython.Dyn

#eval withPython fun _ => TestUtil.runTestExe "admissionTests" (args := #["growth"])
  (lastLine := true)
  (output := some (".lake" / "build" / "testMeasurements" / "AdmissionGrowthTest.txt")) do
  return "AdmissionGrowth: from a module to one 4 times larger, the lowering grows at most 9 \
    times and the other 2 steps at most 7 times\n"
