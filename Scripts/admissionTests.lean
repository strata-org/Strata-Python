/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataPythonTest.Admission.Growth

-- Not a `module` file: `main` calls the checks, which are `meta` code in StrataPythonTest.

/-! `admissionTests MODE` runs the admission tests' checks of `MODE`, compiled, from the package
root: `growth` runs those of `StrataPythonTest/Admission/Growth.lean`, which
`StrataPythonTestExtra/AdmissionGrowthTest.lean` runs. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["growth"] => StrataPython.AdmissionGrowth.runAll; return 0
  | _ =>
    IO.eprintln "usage: admissionTests growth"
    return 2
