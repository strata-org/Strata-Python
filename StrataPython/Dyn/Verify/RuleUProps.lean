/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.RuleU

set_option autoImplicit false

/-!
# Properties of rule U

- `Entry.of_clears_eq_some`: an entry built by `Entry.of` clears its rule only when every one of
  its conditions holds, and its clearance names the rule.
- `entries_clears_eq_none`: every entry needs a passing run of the rule set for scripts that call
  AWS.
- `clearance_eq_none`: without a passing run of the rule set for scripts that call AWS, no entry
  clears any rule.
- `mem_uncoveredRules` (the top-level statement): an analysis-based rule that admission doesn't
  list as checked for the script, and that no entry clears, is uncovered, so it stops a "proved";
  this holds for a rule that admission adds later, too.
- `mem_uncoveredRules_of_awsPassed_eq_false`: without a passing run of that rule set, every rule
  that admission doesn't list as checked for the script is uncovered.
- `mem_uncoveredRules_of_other`: a rule that admission leaves unchecked for another module is
  uncovered.
-/

namespace StrataPython.Dyn.Verify.RuleU

open Strata.Dyn.Verify
open StrataPython.Admission (AnalysisRule)

public section

/-- When the entry for rule `r` with the conditions `needs` gives the clearance `c` on the evidence
`ev`, every condition of `needs ev` holds, and `c` names `r`. -/
theorem Entry.of_clears_eq_some (r : AnalysisRule) (needs : Evidence → List Need) (ev : Evidence)
    (c : Clearance) (h : (Entry.of r needs).clears ev = some c) :
    c.entry = r.id ∧ ∀ n ∈ needs ev, n.holds = true := by
  simp only [Entry.of] at h
  split at h
  · rename_i hall
    cases h
    exact ⟨rfl, List.all_eq_true.mp hall⟩
  · cases h

/-- Every entry needs the rule set for scripts that call AWS to have run and passed: on evidence
`ev` without such a run, no entry gives a clearance. Each entry's first condition is `needAws`. -/
theorem entries_clears_eq_none (ev : Evidence) (h : ev.awsPassed = false) :
    ∀ e ∈ entries, e.clears ev = none := by
  intro e he
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Entry.of, needAws, h]

/-- On evidence `ev` without a passing run of the rule set for scripts that call AWS, no rule is
cleared. -/
theorem clearance_eq_none (r : AnalysisRule) (ev : Evidence) (h : ev.awsPassed = false) :
    clearance r ev = none := by
  unfold clearance
  cases hf : entries.find? (·.rule == r) with
  | none => rfl
  | some e => exact entries_clears_eq_none ev h e (List.mem_of_find?_eq_some hf)

/-- Rule U fails closed: an analysis-based rule `r` that admission's verdict `v` doesn't list as
checked for the script, and that no entry clears on the evidence `ev`, is uncovered for the script,
so it stops a "proved". This holds for a rule that the verdict lists neither as checked nor as
unchecked, and for a rule without an entry. -/
theorem mem_uncoveredRules (v : Admission.Verdict) (ev : Evidence) (r : AnalysisRule)
    (h : ∀ c ∈ v.checked, c.module = scriptModule → c.rule ≠ r) (hc : clearance r ev = none) :
    ({ module := scriptModule, rule := r.id } : UncoveredRule) ∈ uncoveredRules v ev := by
  simp only [uncoveredRules]
  refine Array.mem_filterMap.mpr ⟨(scriptModule, r), ?_, by simp [hc]⟩
  simp only [uncheckedRules, Array.mem_append]
  refine .inl (Array.mem_map.mpr ⟨r, ?_, rfl⟩)
  simp only [List.mem_toArray, List.mem_filter]
  refine ⟨Admission.AnalysisRule.mem_all r, ?_⟩
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Array.any_eq_false, beq_iff_eq]
  intro i hi hr
  have hmem := Array.getElem_mem hi
  rw [Array.mem_filter, beq_iff_eq] at hmem
  exact h _ hmem.1 hmem.2 hr

/-- Without a passing run of the rule set for scripts that call AWS, every analysis-based rule `r`
that admission's verdict `v` doesn't list as checked for the script is uncovered. -/
theorem mem_uncoveredRules_of_awsPassed_eq_false (v : Admission.Verdict) (ev : Evidence) (r : AnalysisRule)
    (h : ∀ c ∈ v.checked, c.module = scriptModule → c.rule ≠ r) (haws : ev.awsPassed = false) :
    ({ module := scriptModule, rule := r.id } : UncoveredRule) ∈ uncoveredRules v ev :=
  mem_uncoveredRules v ev r h (clearance_eq_none r ev haws)

/-- A rule `u` that admission's verdict `v` leaves unchecked for a module other than the script is
uncovered: only `__main__` has entries. -/
theorem mem_uncoveredRules_of_other (v : Admission.Verdict) (ev : Evidence) (u : Admission.Unchecked)
    (hu : u ∈ v.unchecked) (hm : u.module ≠ scriptModule) :
    ({ module := u.module, rule := u.rule.id } : UncoveredRule) ∈ uncoveredRules v ev := by
  simp only [uncoveredRules]
  refine Array.mem_filterMap.mpr ⟨(u.module, u.rule), ?_, by simp [hm]⟩
  simp only [uncheckedRules, Array.mem_append]
  refine .inr (Array.mem_map.mpr ⟨u, ?_, rfl⟩)
  simp [Array.mem_filter, hu, hm]

end -- public section

end StrataPython.Dyn.Verify.RuleU
