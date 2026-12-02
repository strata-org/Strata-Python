/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataPythonTest.Dyn.GoldenRead

-- Not a `module` file: `main` calls the checks, which are `meta` code in StrataPythonTest.

/-! `dynGoldenRead` reads every Dyn golden back and puts it in canonical form, with the checks of
`StrataPythonTest/Dyn/GoldenRead.lean`. It runs from the package root;
`StrataPythonTestExtra/DynReadTest.lean` runs it. -/

def main : IO Unit := StrataPython.Dyn.GoldenRead.runAll
