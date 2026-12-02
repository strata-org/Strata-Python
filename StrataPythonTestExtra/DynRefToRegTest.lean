/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Dyn.TestUtil
meta import StrataPythonTest.Dyn.GoldenRefToReg

/-! # Ref-to-reg on the translator goldens

Runs `dynGoldenRefToReg`, which promotes the cells of every translator golden and checks the result
with the checks of `StrataPythonTest/Dyn/GoldenRefToReg.lean`, as compiled code. It must pass, and
its summary must count the goldens that `goldenFiles` lists and give the number of promoted cells in
`ref_to_reg.summary`, read after the run. No Python is needed. With `DYN_UPDATE=1`, the executable
rewrites the `.ssa.dyn` goldens and the summary.

The test runs the executable as it is in `.lake/build/bin`: `lake test` rebuilds it, but a direct
run of this file doesn't, so run `lake build dynGoldenRefToReg` first. To update the goldens, run
`DYN_UPDATE=1 lake exe dynGoldenRefToReg`, which rebuilds it. -/

open StrataPython.Dyn

#eval TestUtil.runTestExe "dynGoldenRefToReg" do
  let n := (← GoldenRefToReg.goldenFiles).size
  let summary ← IO.FS.readFile GoldenRefToReg.summaryPath
  let some cells := ((summary.splitOn "\n").head?.getD "").dropPrefix? "promoted cells: "
    | throw <| .userError s!"{GoldenRefToReg.summaryPath} does not start with `promoted cells: `"
  return s!"DynRefToRegTest: {n}/{n} promoted, {cells.toString} cells\n"
