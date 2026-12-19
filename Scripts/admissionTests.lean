/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataPythonTest.Admission.Budget
import StrataPythonTest.Admission.Cases
import StrataPythonTest.Admission.Growth
import StrataPythonTest.Admission.Speed
import StrataPythonTest.Admission.Walk

-- Not a `module` file: `main` calls the checks, which are `meta` code in StrataPythonTest.

/-! `admissionTests MODE` runs the admission tests' checks of `MODE`, compiled, from the package
root, for the test file of `StrataPythonTestExtra/` that runs them:

* `budget`: the compiled checks of `StrataPythonTest/Admission/Budget.lean`, for
  `AdmissionBudgetTest.lean`;
* `cases`: those of `StrataPythonTest/Admission/Cases.lean`, for `AdmissionTest.lean`;
* `growth`: those of `StrataPythonTest/Admission/Growth.lean`, for `AdmissionGrowthTest.lean`;
* `speed`: the time check of `StrataPythonTest/Admission/Speed.lean`, for `AdmissionSpeedTest.lean`;
* `walk`: those of `StrataPythonTest/Admission/Walk.lean`, for `AdmissionWalkTest.lean`. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["budget"] => StrataPython.AdmissionBudgetTest.runAll; return 0
  | ["cases"] => StrataPython.AdmissionTest.runAll; return 0
  | ["growth"] => StrataPython.AdmissionGrowth.runAll; return 0
  | ["speed"] => StrataPython.AdmissionSpeedTest.runAll; return 0
  | ["walk"] => StrataPython.AdmissionWalkTest.runAll; return 0
  | _ =>
    IO.eprintln "usage: admissionTests budget|cases|growth|speed|walk"
    return 2
