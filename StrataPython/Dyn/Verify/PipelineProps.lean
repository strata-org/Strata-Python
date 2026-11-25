/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Pipeline
import StrataDyn.Verify.ClaimsProps

set_option autoImplicit false

/-!
# Properties of a verify run's checks

- `nameClash_eq_none_iff`: the modules that the lowering gets pass the name check exactly when no
  two of them share a name.
- `translatorFacts_false`: when the verified tree isn't the admitted tree, the facts that the
  translator takes hold no fact of a class or an expression.
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn.Verify

public section

/-- The names `names` pass the name check exactly when no two are equal. -/
theorem nameClash_eq_none_iff (names : List String) : nameClash names = none ↔ names.Nodup := by
  simp [nameClash, firstRepeated_eq_none_iff]

/-- When the verified tree isn't the admitted tree, the facts that `translatorFacts` gives hold no
fact of a class or an expression, only the module's own attributes. -/
theorem translatorFacts_false (v : Admission.Verdict) :
    (translatorFacts v false).classes.isEmpty = true ∧ (translatorFacts v false).exprs.isEmpty = true := by
  unfold translatorFacts
  split <;> simp

end -- public section

end StrataPython.Dyn.Verify
