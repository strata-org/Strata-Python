/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
meta import StrataPython.Admission

/-! # Tests of the modules that lie on an import cycle (`cyclicModules`) -/

namespace StrataPython.Admission.ImportCyclesTest

open StrataPython.Admission

-- `a` and `b` import each other, `d` imports itself, `c` only imports `a`, and `e` imports
-- nothing.
#guard (cyclicModules (Std.HashMap.ofList [("a", ["b"]), ("b", ["a", "e"]), ("c", ["a"]),
  ("d", ["d"]), ("e", [])])).toList.mergeSort == ["a", "b", "d"]
#guard (cyclicModules {}).isEmpty
-- A longer cycle: `a` imports `b`, `b` imports `c`, and `c` imports `a`.
#guard (cyclicModules (Std.HashMap.ofList [("a", ["b"]), ("b", ["c"]), ("c", ["a"])])).size == 3

end StrataPython.Admission.ImportCyclesTest
