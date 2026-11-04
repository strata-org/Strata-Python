/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import StrataPython.Admission.PyLateV0.Domains.Value
public import StrataPython.Admission.PyLateV0.FsetProps

/-!
Properties of the abstract values in `Value.lean`.

Key theorems:
- `joinAll_eq_foldr`: `AbsVal.joinAll vs = vs.foldr AbsVal.join AbsVal.bot`. The one-pass join
  of a list of values is the right fold of `join`, component for component and in the same
  order.
- `joinAll_le_foldl`: it is also equal, in the order of values (`Le` both ways), to the left
  fold `vs.foldl AbsVal.join AbsVal.bot`.
-/

@[expose] public section

namespace StrataPython.Admission.PyLateV0
namespace AbsVal

/-- The one-pass join of a list of values equals the fold of `join` over it. By induction on
    the list, with `Fset.unionAll_eq_foldr` for each component. -/
theorem joinAll_eq_foldr (vs : List AbsVal) : joinAll vs = vs.foldr join bot := by
  induction vs with
  | nil => simp [joinAll, bot, Fset.unionAll_eq_foldr]
  | cons v vs ih =>
    rw [List.foldr_cons, ← ih]
    simp [joinAll, join, Fset.unionAll_eq_foldr]

/-- An element is in a component of a left fold of `join` exactly when it is in that component
    of the start or of one of the values folded. `proj` is the component, e.g. `(·.tags)`. -/
private theorem mem_foldl_join {T : Type} [BEq T] [Hashable T] [LawfulBEq T] [LawfulHashable T]
    (proj : AbsVal → Fset T) (hproj : ∀ v w, proj (join v w) = Fset.union (proj v) (proj w))
    (vs : List AbsVal) : ∀ (acc : AbsVal) (a : T),
      a ∈ proj (vs.foldl join acc) ↔ a ∈ proj acc ∨ ∃ v ∈ vs, a ∈ proj v := by
  induction vs with
  | nil => intro acc a; simp
  | cons v vs ih =>
    intro acc a
    rw [List.foldl_cons, ih, hproj, Fset.mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- An element is in a component of `joinAll vs` exactly when it is in that component of one of
    `vs`. -/
private theorem mem_joinAll_component {T : Type} [BEq T] [Hashable T] [LawfulBEq T]
    [LawfulHashable T] (proj : AbsVal → Fset T) (vs : List AbsVal) (a : T) :
    a ∈ Fset.unionAll (vs.map proj) ↔ ∃ v ∈ vs, a ∈ proj v := by
  rw [Fset.mem_unionAll]
  constructor
  · rintro ⟨x, hx, ha⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact ⟨v, hv, ha⟩
  · rintro ⟨v, hv, ha⟩
    exact ⟨proj v, List.mem_map.mpr ⟨v, hv, rfl⟩, ha⟩

/-- The witness flag of a left fold of `join`. -/
private theorem foldl_join_witness (vs : List AbsVal) :
    ∀ acc : AbsVal, (vs.foldl join acc).witness = (acc.witness || vs.any (·.witness)) := by
  induction vs with
  | nil => intro acc; simp
  | cons v vs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [join, Bool.or_assoc]

/-- The one-pass join and the left fold `vs.foldl join bot` are equal in the order of values:
    each is below the other. They may list a component's elements in a different order. -/
theorem joinAll_le_foldl (vs : List AbsVal) :
    Le (joinAll vs) (vs.foldl join bot) ∧ Le (vs.foldl join bot) (joinAll vs) := by
  have comp : ∀ {T : Type} [BEq T] [Hashable T] [LawfulBEq T] [LawfulHashable T]
      (proj : AbsVal → Fset T), (∀ v w, proj (join v w) = Fset.union (proj v) (proj w)) →
      proj bot = [] →
      Fset.Sub (Fset.unionAll (vs.map proj)) (proj (vs.foldl join bot)) ∧
      Fset.Sub (proj (vs.foldl join bot)) (Fset.unionAll (vs.map proj)) := by
    intro T _ _ _ _ proj hproj hbot
    constructor
    · intro a h
      rw [mem_joinAll_component] at h
      exact (mem_foldl_join proj hproj vs bot a).mpr (Or.inr h)
    · intro a h
      rcases (mem_foldl_join proj hproj vs bot a).mp h with h | h
      · rw [hbot] at h; exact absurd h (List.not_mem_nil)
      · exact (mem_joinAll_component proj vs a).mpr h
  have ht := comp (·.tags) (fun _ _ => rfl) rfl
  have hl := comp (·.locs) (fun _ _ => rfl) rfl
  have hf := comp (·.funcs) (fun _ _ => rfl) rfl
  have hc := comp (·.classes) (fun _ _ => rfl) rfl
  have hli := comp (·.lits) (fun _ _ => rfl) rfl
  have ho := comp (·.litsOpen) (fun _ _ => rfl) rfl
  have hw := foldl_join_witness vs bot
  refine ⟨⟨ht.1, hl.1, hf.1, hc.1, hli.1, ho.1, ?_⟩, ⟨ht.2, hl.2, hf.2, hc.2, hli.2, ho.2, ?_⟩⟩
  · intro h; rw [hw]; simpa [joinAll, bot] using h
  · intro h; rw [hw] at h; simpa [joinAll, bot] using h

end AbsVal
end StrataPython.Admission.PyLateV0
