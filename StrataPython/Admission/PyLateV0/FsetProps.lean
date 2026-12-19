/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import StrataPython.Admission.PyLateV0.Fset

/-!
Properties of the finite sets in `Fset.lean`.

Key theorems:
- `unionAll_eq_foldr`: `unionAll xs = xs.foldr union []`. The one-pass union of a list of sets
  gives the same list, element for element and in the same order, as the right fold of `union`.
- `mem_union`, `mem_unionAll`: an element is in a union exactly when it is in one of its sets.
  So `unionAll xs` has the elements of the left fold `xs.foldl union []`. The order of the
  elements is that of the right fold, which equals the left fold's when no set has an element
  twice.
- `tracks_fsetInsert`, `Tracks.contains_eq`, `Tracks.isEmpty_eq`: a hash set built by the same
  inserts as a list (`Fset.insert`) answers `contains` and `isEmpty` as the list does.

Definitions a reader needs: `Fset.unionStep`, `Fset.unionInto`, `Fset.union`, `Fset.unionAll`,
and `Tracks`, which says that a hash set holds exactly the elements of a list.
-/
@[expose] public section

namespace StrataPython.Admission.PyLateV0
namespace Fset

open Std

variable {A : Type} [BEq A] [Hashable A] [LawfulBEq A] [LawfulHashable A]

/-- The hash set `seen` contains exactly the elements of `out`. -/
def Tracks (seen : HashSet A) (out : Fset A) : Prop :=
  ∀ a, seen.contains a = true ↔ a ∈ out

omit [LawfulBEq A] [LawfulHashable A] in
/-- The empty hash set tracks the empty list. -/
theorem tracks_empty : Tracks (∅ : HashSet A) [] := by
  intro a
  simp

/-- `HashSet.ofList t` tracks `t`. -/
private theorem tracks_ofList (t : Fset A) : Tracks (HashSet.ofList t) t := by
  intro a
  simp [HashSet.contains_ofList]

/-- After adding `a`, the hash set tracks `a :: out`. -/
private theorem tracks_insert (seen : HashSet A) (out : Fset A) (a : A) (h : Tracks seen out) :
    Tracks (seen.insert a) (a :: out) := by
  intro b
  rw [HashSet.contains_insert, List.mem_cons, Bool.or_eq_true, beq_iff_eq, h b]
  constructor
  · rintro (hab | hb)
    · exact Or.inl hab.symm
    · exact Or.inr hb
  · rintro (hab | hb)
    · exact Or.inl hab.symm
    · exact Or.inr hb

/-- If the hash set `seen` holds exactly the elements of the list `out`, then `seen.insert a` holds
exactly those of `Fset.insert a out`, which adds `a` to the list unless the list holds it. By cases
on whether the list holds `a`. -/
theorem tracks_fsetInsert {seen : HashSet String} {out : Fset String} (a : String)
    (h : Tracks seen out) : Tracks (seen.insert a) (Fset.insert a out) := by
  unfold Fset.insert
  split
  · intro b
    rw [HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, h b]
    constructor
    · rintro (rfl | hb) <;> assumption
    · exact Or.inr
  · exact tracks_insert seen out a h

omit [LawfulHashable A] in
/-- A hash set that tracks a list answers `contains` as the list does. -/
theorem Tracks.contains_eq {seen : HashSet A} {out : Fset A} (h : Tracks seen out) (a : A) :
    seen.contains a = out.contains a := by
  have ha := h a
  cases hc : seen.contains a <;> simp_all

/-- A hash set that tracks a list is empty exactly when the list is. -/
theorem Tracks.isEmpty_eq {seen : HashSet A} {out : Fset A} (h : Tracks seen out) :
    seen.isEmpty = out.isEmpty := by
  cases out with
  | nil =>
    simp only [List.isEmpty_nil]
    exact HashSet.isEmpty_iff_forall_contains.mpr fun a => by simpa using h a
  | cons a t =>
    simp only [List.isEmpty_cons]
    exact HashSet.isEmpty_eq_false_iff_exists_contains_eq_true.mpr ⟨a, (h a).mpr (by simp)⟩

/-- Folding `unionStep` over `l` from two hash sets that both track `out` gives the same
    list, and the resulting hash set tracks that list. By induction on `l`: each step takes the
    same branch from both hash sets, because each says the same about whether `out` holds the
    element. -/
private theorem foldl_unionStep_tracks (l : List A) :
    ∀ (seen₁ seen₂ : HashSet A) (out : Fset A), Tracks seen₁ out → Tracks seen₂ out →
      (l.foldl unionStep (seen₁, out)).2 = (l.foldl unionStep (seen₂, out)).2 ∧
      Tracks (l.foldl unionStep (seen₁, out)).1 (l.foldl unionStep (seen₁, out)).2 := by
  induction l with
  | nil => intro seen₁ seen₂ out h₁ _; exact ⟨rfl, h₁⟩
  | cons a rest ih =>
    intro seen₁ seen₂ out h₁ h₂
    by_cases hmem : a ∈ out
    · have hc₁ : seen₁.contains a = true := (h₁ a).mpr hmem
      have hc₂ : seen₂.contains a = true := (h₂ a).mpr hmem
      simp only [List.foldl, unionStep, hc₁, hc₂, ite_true]
      exact ih seen₁ seen₂ out h₁ h₂
    · have hc₁ : seen₁.contains a = false := by
        cases hc : seen₁.contains a
        · rfl
        · exact absurd ((h₁ a).mp hc) hmem
      have hc₂ : seen₂.contains a = false := by
        cases hc : seen₂.contains a
        · rfl
        · exact absurd ((h₂ a).mp hc) hmem
      simp only [List.foldl, unionStep, hc₁, hc₂]
      exact ih (seen₁.insert a) (seen₂.insert a) (a :: out) (tracks_insert seen₁ out a h₁)
        (tracks_insert seen₂ out a h₂)

/-- `unionInto` from any hash set that tracks `out` gives `union s out`, and its hash set
    tracks the result. -/
private theorem unionInto_tracks (seen : HashSet A) (out s : Fset A) (h : Tracks seen out) :
    (unionInto seen out s).2 = union s out ∧
      Tracks (unionInto seen out s).1 (unionInto seen out s).2 :=
  foldl_unionStep_tracks s.reverse seen (HashSet.ofList out) out h (tracks_ofList out)

/-- The one-pass union of a list of sets equals the fold of `union` over it, as lists: the
    same elements in the same order. The proof follows the fold from the last set to the
    first, with the invariant that the shared hash set tracks the union so far. -/
theorem unionAll_eq_foldr (xs : List (Fset A)) : unionAll xs = xs.foldr union [] := by
  have key : ∀ ys : List (Fset A),
      let r := ys.reverse.foldl (fun (state : HashSet A × Fset A) s =>
        unionInto state.1 state.2 s) ((∅ : HashSet A), ([] : Fset A))
      r.2 = ys.foldr union [] ∧ Tracks r.1 r.2 := by
    intro ys
    induction ys with
    | nil => exact ⟨rfl, tracks_empty⟩
    | cons y ys ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldr_cons]
      generalize ys.reverse.foldl (fun (state : HashSet A × Fset A) s =>
        unionInto state.1 state.2 s) ((∅ : HashSet A), ([] : Fset A)) = state at ih ⊢
      obtain ⟨seen, out⟩ := state
      obtain ⟨hout, htracks⟩ := ih
      simp only at hout htracks ⊢
      subst hout
      exact unionInto_tracks seen _ y htracks
  exact (key xs).1

/-- Folding `unionStep` over `l` from a hash set that tracks `out` gives a list whose elements
    are those of `out` and of `l`. By induction on `l`: a step either keeps an element `out`
    already has, or adds it. -/
private theorem mem_foldl_unionStep (l : List A) :
    ∀ (seen : HashSet A) (out : Fset A), Tracks seen out → ∀ a : A,
      a ∈ (l.foldl unionStep (seen, out)).2 ↔ a ∈ out ∨ a ∈ l := by
  induction l with
  | nil => intro _ _ _ a; simp
  | cons b rest ih =>
    intro seen out h a
    by_cases hmem : b ∈ out
    · have hc : seen.contains b = true := (h b).mpr hmem
      simp only [List.foldl, unionStep, hc, ite_true]
      rw [ih seen out h a, List.mem_cons]
      constructor
      · rintro (ha | ha)
        · exact Or.inl ha
        · exact Or.inr (Or.inr ha)
      · rintro (ha | ha | ha)
        · exact Or.inl ha
        · exact Or.inl (ha ▸ hmem)
        · exact Or.inr ha
    · have hc : seen.contains b = false := by
        cases hc : seen.contains b
        · rfl
        · exact absurd ((h b).mp hc) hmem
      simp only [List.foldl, unionStep, hc, Bool.false_eq_true, ite_false]
      rw [ih (seen.insert b) (b :: out) (tracks_insert seen out b h) a, List.mem_cons,
        List.mem_cons]
      constructor
      · rintro ((ha | ha) | ha)
        · exact Or.inr (Or.inl ha)
        · exact Or.inl ha
        · exact Or.inr (Or.inr ha)
      · rintro (ha | ha | ha)
        · exact Or.inl (Or.inr ha)
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ha

/-- An element is in `union s t` exactly when it is in `s` or in `t`. -/
theorem mem_union (s t : Fset A) (a : A) : a ∈ union s t ↔ a ∈ s ∨ a ∈ t := by
  unfold union unionInto
  rw [mem_foldl_unionStep s.reverse _ t (tracks_ofList t) a, List.mem_reverse]
  exact Or.comm

/-- An element is in `unionAll xs` exactly when it is in one of the sets of `xs`. So, as sets,
    `unionAll xs` is the union of `xs` in any order of folding, e.g. `xs.foldl union []`. -/
theorem mem_unionAll (xs : List (Fset A)) (a : A) : a ∈ unionAll xs ↔ ∃ x ∈ xs, a ∈ x := by
  rw [unionAll_eq_foldr]
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons, mem_union, ih]

/-- An element is in a left fold of `union` exactly when it is in the start or in one of the
    sets folded. -/
theorem mem_foldl_union (xs : List (Fset A)) :
    ∀ (acc : Fset A) (a : A), a ∈ xs.foldl union acc ↔ a ∈ acc ∨ ∃ x ∈ xs, a ∈ x := by
  induction xs with
  | nil => intro acc a; simp
  | cons x xs ih =>
    intro acc a
    rw [List.foldl_cons, ih, mem_union]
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

end Fset
end StrataPython.Admission.PyLateV0
