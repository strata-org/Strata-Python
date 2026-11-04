/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.PyLateV0.Transfers.Expressions

/-! # Properties of the expression transfers

- `unaryLits_lits_length_le`: a unary operator's result has at most `unaryLitBound` literals.
-/

@[expose] public section

namespace StrataPython.Admission.PyLateV0.RuleDriven.Expressions

/-- The literal set that `unaryLits` returns never has more than `unaryLitBound` literals. -/
theorem unaryLits_lits_length_le (op : UnOp) (produced : Tag) (input : AbsVal) :
    (unaryLits op produced input).lits.length ≤ unaryLitBound := by
  unfold unaryLits
  dsimp only
  repeat' split
  all_goals simp_all [V]
  all_goals omega

end StrataPython.Admission.PyLateV0.RuleDriven.Expressions

end
