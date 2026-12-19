/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Admission.Cases
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # Admission pass tests

Runs `admissionTests cases`, which runs the tests of `StrataPythonTest/Admission/Cases.lean` as
compiled code, in parallel. That module's doc says what they check. Its output must be exactly
`AdmissionTest: N/N pass`, for the N tests of `StrataPythonTest/Admission/admission_tests.txt`. Set
`ADMISSION_UPDATE=1` to rewrite the goldens. The test runs the executable as it is in
`.lake/build/bin`: `lake test` rebuilds it, but before a direct run of this file, run
`lake build admissionTests`. -/

open StrataPython (withPython)
open StrataPython.Dyn

#eval withPython fun _ => do
  let n ← StrataPython.AdmissionTest.caseCount
  TestUtil.runTestExe "admissionTests" (args := #["cases"]) do
    return s!"AdmissionTest: {n}/{n} pass\n"
