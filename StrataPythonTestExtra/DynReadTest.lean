/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Dyn.TestUtil
meta import StrataPythonTest.Dyn.GoldenRead

/-! # Reading the translator goldens back

Runs `dynGoldenRead`, which reads every Dyn golden back and puts it in canonical form with the
checks of `StrataPythonTest/Dyn/GoldenRead.lean`, as compiled code. It must pass, and its summary
must count the goldens that `goldenFiles` lists. No Python is needed. The test runs the executable
as it is in `.lake/build/bin`: `lake test` rebuilds it, but before a direct run of this file, run
`lake build dynGoldenRead`. -/

open StrataPython.Dyn

#eval TestUtil.runTestExe "dynGoldenRead" do
  let n := (← GoldenRead.goldenFiles).size
  return s!"DynReadTest: {n}/{n} read back and put in canonical form\n"
