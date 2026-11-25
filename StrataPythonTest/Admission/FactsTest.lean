/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Facts
meta import StrataPython.Admission.Facts

/-! # Unit tests of the admission pass's facts -/

namespace StrataPython.Admission.FactsTest

open StrataDDM (SourceRange)

/-- The node at path `1.0` (innermost index first: `[0, 1]`), with the range 10-20. -/
private def nodes : Std.HashMap (List Nat) NodeInfo :=
  ({} : Std.HashMap (List Nat) NodeInfo).insert [0, 1] { range := ⟨⟨10⟩, ⟨20⟩⟩, exprKind := some "Compare" }

-- A node's own range.
#guard (nearestRange nodes [0, 1]).start.byteIdx == 10 && (nearestRange nodes [0, 1]).stop.byteIdx == 20
-- A synthesized id under it, as a chained comparison's pair `1.0.1000000.2`, gets its range.
#guard (nearestRange nodes [2, 1000000, 0, 1]).stop.byteIdx == 20
-- An id under no node gets no range.
#guard nearestRange nodes [3, 2] == SourceRange.none

end StrataPython.Admission.FactsTest
