/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataPythonTest.Dyn.GoldenRefToReg

-- Not a `module` file: `main` calls the checks, which are `meta` code in StrataPythonTest.

/-! `dynGoldenRefToReg` runs ref-to-reg on every translator golden, with the checks of
`StrataPythonTest/Dyn/GoldenRefToReg.lean`. It runs from the package root, and rewrites the
`.ssa.dyn` goldens and the summary with `DYN_UPDATE=1`; `StrataPythonTestExtra/DynRefToRegTest.lean`
runs it. -/

def main : IO Unit := StrataPython.Dyn.GoldenRefToReg.runAll
