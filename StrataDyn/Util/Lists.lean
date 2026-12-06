/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Util.ListUtils

set_option autoImplicit false

/-!
# List facts the proofs share

The lookup of a key among distinct keys zipped with values (`lookup_zip_getElem`), and what a
succeeding `Option`-valued map, a `guard` and a list relation with one right-hand entry give, for
proofs in more than one directory, so public; the scoping checker's private list facts are
`StrataDyn/Util/List.lean`.
-/

namespace Strata.Dyn

public section

/-- In a list of distinct keys, the `i`th key is looked up to the `i`th value. -/
theorem lookup_zip_getElem.{u} {κ : Type} {ν : Type u} [BEq κ] [LawfulBEq κ] :
    ∀ {ks : List κ} {vs : List ν} (i : Nat) (hk : i < ks.length) (hv : i < vs.length),
      ks.Nodup → (ks.zip vs).lookup ks[i] = some vs[i]
  | k :: ks, v :: vs, 0, _, _, _ => by simp
  | k :: ks, v :: vs, i + 1, hk, hv, hnd => by
    have hne : (ks[i]'(by simpa using hk) == k) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getElem_mem _)
    simp only [List.zip_cons_cons, List.getElem_cons_succ, List.lookup, hne]
    exact lookup_zip_getElem i (by simpa using hk) (by simpa using hv) (List.nodup_cons.mp hnd).2


/-- An `Option`-valued map that succeeds gives one result per entry. -/
theorem mapM_length {β γ : Type} {f : β → Option γ} :
    ∀ {l : List β} {l' : List γ}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, -, ys, hys, rfl⟩ := h
    simp [mapM_length hys]

/-- An `Option`-valued map's results are, at each position, the map of the entry there. -/
theorem mapM_getElem? {β γ : Type} {f : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM f = some ys → ∀ i : Nat, (l[i]?).bind f = ys[i]?
  | [], ys, h, i => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | b :: l, ys, h, i => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    cases i with
    | zero => simpa using hy
    | succ i => simpa using mapM_getElem? hys' i

/-- **`mapM` in `Option` succeeds exactly where every element's image does.** -/
theorem isSome_mapM {β γ : Type} (f : β → Option γ) :
    ∀ l : List β, (l.mapM f).isSome = l.all fun x => (f x).isSome
  | [] => rfl
  | x :: l => by
    rw [List.mapM_cons, List.all_cons, ← isSome_mapM f l]
    cases f x <;> cases l.mapM f <;> rfl

/-- `mapM` in `Option` succeeds where every element's image does. -/
theorem mapM_isSome {β γ : Type} {f : β → Option γ} {l : List β}
    (h : ∀ x ∈ l, (f x).isSome) : (l.mapM f).isSome := by
  rw [isSome_mapM]
  exact List.all_eq_true.mpr h

/-- Each result of a partial map is the map of an element. -/
theorem mem_of_mapM {β γ : Type} {f : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM f = some ys → ∀ y ∈ ys, ∃ b ∈ l, f b = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    cases hy
  | b :: l, ys, h, y, hy => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, List.mem_cons_self, hc⟩
    · obtain ⟨b', hb', h'⟩ := mem_of_mapM hcs y hy
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- What a guard that passed checked holds. -/
theorem of_guard_eq_some {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · simp [hp, guard, failure] at h

/-- A list related to a one-entry list is one entry, related to it. -/
theorem rel₂_singleton {β γ : Type} {R : β → γ → Prop} {l : List β} {x : γ}
    (h : List.Rel₂ R l [x]) : ∃ u, l = [u] ∧ R u x := by
  obtain _ | ⟨hu, hr⟩ := h
  cases hr
  exact ⟨_, rfl, hu⟩

end

end Strata.Dyn
