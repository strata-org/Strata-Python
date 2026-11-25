/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Builtins

/-! # Properties of the list of builtins

- `CallSignature.binds_distinct`: a call that binds a signature names no parameter twice by
  keyword.
-/

namespace StrataPython.Admission

public section

/-- A call that binds signature `s` (`CallSignature.binds`) gives each keyword name once: its
keywords' names, `none` for a `**`, hold no name twice. -/
theorem CallSignature.binds_distinct (s : CallSignature) (pos : Nat) (starred : Bool)
    (kws : List (Option String)) (h : s.binds pos starred kws = true) :
    (kws.filterMap id).eraseDups.length = (kws.filterMap id).length := by
  simp only [CallSignature.binds, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

end

end StrataPython.Admission
