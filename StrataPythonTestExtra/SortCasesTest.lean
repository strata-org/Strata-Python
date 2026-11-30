/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.Python -- shake: keep

/-! ## The sort cases are CPython 3.12's

`StrataDynTest/Util/SortCases.lean` of the StrataDyn package holds CPython 3.12's runs of
`list.sort`, which `StrataDynTest/Util/SortTest.lean` checks the sort port against. This test
runs the generator, `StrataDynTest/Util/gen_sort_cases.py`, again with CPython 3.12, and fails
if its output differs from the checked-in file. It finds both files in the source directory of
`LEAN_SRC_PATH` that holds them, which `lake test` sets. It skips when the Python it finds is
not 3.12. -/

namespace StrataPython.SortCasesTest

meta section

/-- The file `rel` in the first source directory of `LEAN_SRC_PATH` that holds it. -/
def sourceFile (rel : System.FilePath) : IO System.FilePath := do
  let dirs := ((← IO.getEnv "LEAN_SRC_PATH").getD "").splitOn System.SearchPath.separator.toString
  for d in dirs do
    if d != "" && (← (System.FilePath.mk d / rel).pathExists) then
      return System.FilePath.mk d / rel
  throw <| .userError s!"{rel} is in no directory of LEAN_SRC_PATH"

def main : IO Unit := do
  let casesFile ← sourceFile "StrataDynTest/Util/SortCases.lean"
  let generator ← sourceFile "StrataDynTest/Util/gen_sort_cases.py"
  withPython fun pythonCmd => do
    if (← getPython3Version pythonCmd.toString) != some 12 then
      IO.println s!"skipped: {pythonCmd} is not CPython 3.12"
      return
    let out ← IO.Process.output { cmd := pythonCmd.toString, args := #[generator.toString] }
    if out.exitCode != 0 then
      throw <| .userError s!"{generator} failed:\n{out.stderr}"
    if out.stdout != (← IO.FS.readFile casesFile) then
      throw <| .userError
        s!"{casesFile} differs from the output of {generator}; regenerate it with CPython 3.12"

end

end StrataPython.SortCasesTest

#eval StrataPython.SortCasesTest.main
