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
- `mem_uncoveredRules`: every analysis-based rule that admission doesn't list as checked for the
  script is uncovered, so a rule that admission adds later stops a "proved" too.
- `translatorFacts_false`: when the verified tree isn't the admitted tree, the facts that the
  translator takes hold no fact of a class or an expression.
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn.Verify

public section

/-- The names `names` pass the name check exactly when no two are equal. -/
theorem nameClash_eq_none_iff (names : List String) : nameClash names = none ↔ names.Nodup := by
  simp [nameClash, firstRepeated_eq_none_iff]

/-- An analysis-based rule that the verdict `v` doesn't list as checked for the script is uncovered:
a rule that the verdict leaves out, or lists as unchecked, stops a "proved". -/
theorem mem_uncoveredRules (v : Admission.Verdict) (r : Admission.AnalysisRule)
    (h : ∀ c ∈ v.checked, c.module = scriptModule → c.rule ≠ r) :
    ({ module := scriptModule, rule := r.id } : UncoveredRule) ∈ uncoveredRules v := by
  simp only [uncoveredRules]
  refine Array.mem_map.mpr ⟨r, ?_, rfl⟩
  simp only [List.mem_toArray, List.mem_filter]
  refine ⟨Admission.AnalysisRule.mem_all r, ?_⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Array.any_eq_false, beq_iff_eq]
  intro i hi hr
  have hmem := Array.getElem_mem hi
  rw [Array.mem_filter, beq_iff_eq] at hmem
  exact h _ hmem.1 hmem.2 hr

/-- When the verified tree isn't the admitted tree, the facts that `translatorFacts` gives hold no
fact of a class or an expression, only the module's own attributes. -/
theorem translatorFacts_false (v : Admission.Verdict) :
    (translatorFacts v false).classes.isEmpty = true ∧ (translatorFacts v false).exprs.isEmpty = true := by
  unfold translatorFacts
  split <;> simp

end -- public section

end StrataPython.Dyn.Verify
