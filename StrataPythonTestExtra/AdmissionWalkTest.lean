/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Admission.Walk
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The AST walk visits every node

Runs `admissionTests walk`, which runs the checks of `StrataPythonTest/Admission/Walk.lean` as
compiled code. That module's doc says what they check. Its last line must be
`AdmissionWalkTest: C/C files agree; 1 refused by CPython's parser: [F]`, where F is the file that
CPython's parser refuses, and C is the number of `.py` files in the corpora, less that one. The
expected values are CPython 3.12's, so the test runs with CPython 3.12 and fails without it;
`SKIP_PYTHON_TESTS=1` skips it. The test runs the executable as it is in `.lake/build/bin`:
`lake test` rebuilds it, but before a direct run of this file, run `lake build admissionTests`. -/

open StrataPython.Dyn
open StrataPython.AdmissionWalkTest (corpusFiles refusedFiles)

#eval StrataPython.withPythonVersions 12 12 fun _ => do
  let compared := (← corpusFiles).size - refusedFiles.length
  TestUtil.runTestExe "admissionTests" (args := #["walk"]) (lastLine := true) do
    return s!"AdmissionWalkTest: {compared}/{compared} files agree; {refusedFiles.length} refused \
      by CPython's parser: {refusedFiles}\n"
