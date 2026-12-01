/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Cli

meta section

/-! # The call sites a result line lists

A line for a check inlined at several call sites ends with where it was called
(`StrataPython.Cli.callSitesSuffix`): a call site in the analyzed file by its line and column,
one in another file by its offset, and none for a line with no call sites. -/

namespace StrataPython.CallSitesSuffixTest

/-- The source range `[start, stop)` of `file`. -/
private def range (file : String) (start stop : Nat) : Strata.FileRange :=
  ⟨.file file, ⟨⟨start⟩, ⟨stop⟩⟩⟩

/-- The analyzed file `user.py`, three lines long. -/
private def mfm : Option (String × Lean.FileMap) :=
  some ("user.py", Lean.FileMap.ofString "def f(x):\n    assert x > 0\nf(1)\n")

/-- info: " (called at user.py(3, 0), user.py(1, 4))" -/
#guard_msgs in
#eval StrataPython.Cli.callSitesSuffix [range "user.py" 27 31, range "user.py" 4 5] mfm

-- A call site in another file is given its offset, not a position in the analyzed file.
/-- info: " (called at user.py(3, 0), runtime.lean(50000-50010))" -/
#guard_msgs in
#eval StrataPython.Cli.callSitesSuffix [range "user.py" 27 31, range "runtime.lean" 50000 50010] mfm

/-- info: "" -/
#guard_msgs in
#eval StrataPython.Cli.callSitesSuffix [] mfm

-- A call site with no source range is left out, and a line with only such call sites gets none.
/-- info: " (called at user.py(3, 0))" -/
#guard_msgs in
#eval StrataPython.Cli.callSitesSuffix [⟨.file "user.py", .none⟩, range "user.py" 27 31] mfm

/-- info: "" -/
#guard_msgs in
#eval StrataPython.Cli.callSitesSuffix [⟨.file "user.py", .none⟩] mfm

end StrataPython.CallSitesSuffixTest

end
