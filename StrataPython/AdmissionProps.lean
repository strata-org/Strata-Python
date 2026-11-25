/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission

set_option autoImplicit false

/-! # Properties of the admission pass's verdict on the analysis-based rules

Key results:
- `analysisVerdict_checked`: the verdict on a module checks only the rules that it decides by
  whether a model value may reach the module, `model-special-methods` and `model-callbacks`.
- `analysisVerdict_lists_every_rule`: a verdict that doesn't reject the module lists every
  analysis-based rule for it, as checked or as unchecked.
- `analysisVerdict_computedAttributeName`: the verdict never checks `computed-attribute-name`, and
  lists it as unchecked whenever it doesn't reject the module. What the member rules claim about a
  program with an attribute name that it computes rests on that rule (`baseTypeSet`).

Definitions a reader needs: `runVerdict`, `AnalysisRule.decidedByReach` and `analysisVerdict`
(`Admission.lean`).
-/

namespace StrataPython.Admission

public section

/-- Every rule `r` has an entry for module `m` in the list that gives each rule of
`AnalysisRule.all`, in turn, an entry for `m` with the reason `reason`. -/
private theorem mem_map_all (m : String) (reason : AnalysisRule → String) (r : AnalysisRule) :
    ∃ u ∈ AnalysisRule.all.toArray.map
        (fun rule => ({ module := m, rule, reason := reason rule } : Unchecked)),
      u.module = m ∧ u.rule = r :=
  ⟨{ module := m, rule := r, reason := reason r },
    Array.mem_map.mpr ⟨r, List.mem_toArray.mpr (AnalysisRule.mem_all r), rfl⟩, rfl, rfl⟩

/-- PyLate v0's run checks no rule: `runVerdict` gives no checked rule, for any module and run.
By cases on the run and on each test of `runVerdict`. -/
private theorem runVerdict_checked (m : String) (run : PyLateRun) :
    (runVerdict m run).2.2 = #[] := by
  unfold runVerdict
  split
  · rfl
  · dsimp only
    split <;> rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> (try split) <;> rfl

/-- A verdict of `runVerdict` on module `m` rejects `m`, or gives every rule of `AnalysisRule.all`,
in turn, an entry for `m` in its list of unchecked rules. By cases on the run and on each test of
`runVerdict`. -/
private theorem runVerdict_rejects_or_unchecked (m : String) (run : PyLateRun) :
    (runVerdict m run).1 ≠ #[] ∨ ∃ reason : AnalysisRule → String,
      (runVerdict m run).2.1 = AnalysisRule.all.toArray.map
        (fun rule => ({ module := m, rule, reason := reason rule } : Unchecked)) := by
  unfold runVerdict
  split
  · exact Or.inr ⟨_, rfl⟩
  · dsimp only
    split
    · next h => exact Or.inl (by simpa using h)
    · exact Or.inr ⟨_, rfl⟩
  · dsimp only
    split
    · next h => exact Or.inl (by simpa using h)
    · split
      · exact Or.inr ⟨_, rfl⟩
      · split
        · exact Or.inr ⟨_, rfl⟩
        · split
          · exact Or.inr ⟨_, rfl⟩
          · split
            · exact Or.inr ⟨_, rfl⟩
            · exact Or.inr ⟨_, rfl⟩

/-- A verdict of `runVerdict` that rejects nothing lists every rule as unchecked for module `m`
(`runVerdict_rejects_or_unchecked`). -/
private theorem runVerdict_unchecked (m : String) (run : PyLateRun)
    (hr : (runVerdict m run).1 = #[]) (r : AnalysisRule) :
    ∃ u ∈ (runVerdict m run).2.1, u.module = m ∧ u.rule = r := by
  rcases runVerdict_rejects_or_unchecked m run with h | ⟨reason, h⟩
  · exact absurd hr h
  · rw [h]
    exact mem_map_all m reason r

/-- The verdict on module `m` checks only the rules that it decides by whether a model value may
reach `m` (`AnalysisRule.decidedByReach`), for any run and model reach: PyLate v0's run checks no
rule (`runVerdict_checked`). -/
theorem analysisVerdict_checked (m : String) (run : PyLateRun) (modelReach : Option String) :
    ∀ c ∈ (analysisVerdict m run modelReach).2.2, c.rule.decidedByReach := by
  intro c hc
  have h := runVerdict_checked m run
  unfold analysisVerdict at hc
  revert hc h
  rcases runVerdict m run with ⟨rs, us, cs⟩
  intro hc h
  dsimp only at h hc
  subst h
  split at hc
  · simp at hc
  · split at hc
    · simp at hc
    · simp at hc
      rcases hc with rfl | rfl <;> rfl

/-- A verdict on module `m` that doesn't reject `m` lists every analysis-based rule for `m`, as
checked or as unchecked, for any run and model reach. -/
theorem analysisVerdict_lists_every_rule (m : String) (run : PyLateRun)
    (modelReach : Option String) (hr : (analysisVerdict m run modelReach).1 = #[])
    (r : AnalysisRule) :
    (∃ u ∈ (analysisVerdict m run modelReach).2.1, u.module = m ∧ u.rule = r) ∨
      (∃ c ∈ (analysisVerdict m run modelReach).2.2, c.module = m ∧ c.rule = r) := by
  have hu := runVerdict_unchecked m run
  unfold analysisVerdict at hr ⊢
  revert hr hu
  rcases runVerdict m run with ⟨rs, us, cs⟩
  intro hr hu
  dsimp only at hu hr ⊢
  by_cases hne : rs.isEmpty
  · have hrs : rs = #[] := by simpa using hne
    obtain ⟨u, hu, hm, hrule⟩ := hu hrs r
    simp only [hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases modelReach with
    | some reason =>
      refine Or.inl ⟨_, Array.mem_map.mpr ⟨u, hu, rfl⟩, ?_, ?_⟩ <;> split <;> simp_all
    | none =>
      cases hd : r.decidedByReach
      · exact Or.inl ⟨u, Array.mem_filter.mpr ⟨hu, by simp [hrule, hd]⟩, hm, hrule⟩
      · simp only [AnalysisRule.decidedByReach, Bool.or_eq_true, beq_iff_eq] at hd
        rcases hd with rfl | rfl
        · exact Or.inr ⟨{ module := m, rule := .modelSpecialMethods },
            Array.mem_append.mpr (Or.inr (by simp)), rfl, rfl⟩
        · exact Or.inr ⟨{ module := m, rule := .modelCallbacks },
            Array.mem_append.mpr (Or.inr (by simp)), rfl, rfl⟩
  · simp only [hne, Bool.not_false, ↓reduceIte] at hr
    simp_all

/-- The verdict on module `m` never checks `computed-attribute-name`, and lists it as unchecked
for `m` whenever it doesn't reject `m`, for any run and model reach. -/
theorem analysisVerdict_computedAttributeName (m : String) (run : PyLateRun)
    (modelReach : Option String) :
    (∀ c ∈ (analysisVerdict m run modelReach).2.2, c.rule ≠ .computedAttributeName) ∧
      ((analysisVerdict m run modelReach).1 = #[] →
        ∃ u ∈ (analysisVerdict m run modelReach).2.1,
          u.module = m ∧ u.rule = .computedAttributeName) := by
  have hnot (c : Checked) (hc : c ∈ (analysisVerdict m run modelReach).2.2) :
      c.rule ≠ .computedAttributeName := by
    have hd := analysisVerdict_checked m run modelReach c hc
    intro he
    rw [he] at hd
    exact absurd hd (by decide)
  refine ⟨hnot, fun hr => ?_⟩
  rcases analysisVerdict_lists_every_rule m run modelReach hr .computedAttributeName with h | h
  · exact h
  · obtain ⟨c, hc, -, hrule⟩ := h
    exact absurd hrule (hnot c hc)

end

end StrataPython.Admission
