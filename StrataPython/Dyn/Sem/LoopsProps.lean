/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataPython.Dyn.Sem.Proto.Ops
public import StrataPython.Dyn.Sem.Proto.Containers

set_option autoImplicit false

/-!
# The rules' loops over a value's members give today's trees

`Proto.hashN` and the tuple comparisons (`Proto.firstDiffIdx`) run their loops over a value's
members through the record's segmented loops, which take the members known to be `pure` with a
loop of their own.  At the rule monad these are the monadic loops they replace:

* `hashN_members`: a tuple's member hashes are `List.mapM (hashN fuel)`;
* `firstDiffIdx_eq`: the search for the first members that differ is `firstDiff` from position 0;
* `pairEq_of_fast`: where `pairSameFast` answers, `pairEq` gives that answer with no request.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects Proto

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ]

/-- A member whose hash `hashFast` knows hashes to it with no request, at the rule monad. -/
private theorem hashN_of_fast {fr : Bool} :
    ∀ (fuel : Nat) (v : Value) (h : Hash), hashFast (PyM σ .calls fr) fuel v = some h →
      hashN (m := PyM σ .calls fr) fuel v = pure h
  | 0, _, _, hv => nomatch hv
  | fuel + 1, v, h, hv => by
    have hi := PyPure.immHashFast_eq (m := PyM σ .calls fr) v h hv
    unfold hashN
    rw [hi]
    rfl

section

attribute [local instance] pym_lawful

/-- At the rule monad, the record's `segMapList` is `List.mapM` when `fast` answers only as `f`
does. -/
private theorem segMapList_eq {e : Level} {fr : Bool} {α β : Type} (fast : α → Option β)
    (f : α → PyM σ e fr β) (xs : List α) (hf : ∀ x b, fast x = some b → f x = pure b) :
    PyPure.segMapList fast f xs = xs.mapM f := by
  unfold PyPure.segMapList
  rw [PyPure.segFoldA_eq, List.mapM_eq_reverse_foldlM_cons]
  · simp only [bind_pure_comp]
  · intro acc x b hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨c, hc, rfl⟩ := hb
    rw [hf x c hc]; rfl

/-- A tuple's member hashes, run by the record's fold through `segMapList`, are
`List.mapM (hashN fuel)` at the rule monad. -/
theorem hashN_members {fr : Bool} (fuel : Nat) (l : List Value) :
    PyPure.segMapList (hashFast (PyM σ .calls fr) fuel) (hashN (m := PyM σ .calls fr) fuel) l =
      l.mapM (hashN fuel) :=
  segMapList_eq _ _ _ (hashN_of_fast fuel)

end

/-- Two members that the record knows to be the same value are equal for `pairEq`, with no
request, at the rule monad. -/
theorem pairEq_of_fast {e : Level} {fr : Bool} (eq : Value → Value → PyM σ e fr Bool)
    (xs ys : Array Value) (i : Nat) (b : Bool) (hb : pairSameFast (PyM σ e fr) xs ys i = some b) :
    pairEq eq xs ys i = pure b := by
  unfold pairSameFast at hb
  unfold pairEq
  split at hb
  · rename_i x y _ _
    split at hb
    · rename_i hid
      cases hb
      unfold sameOrEq
      rw [PyPure.identicalFast_eq _ _ _ hid]
      -- `identicalFast?` answers `yes` only for an object and itself or two equal constants that
      -- are not markers.  `immViewAll` gives neither as a tuple, with no request, so `sameOrEq`'s
      -- check for two tuples goes on to `is`.
      cases x
      case tuple | symHash | marker =>
        cases y <;> first | cases hid | (rename_i _ _ _ k _; cases k <;> cases hid)
      all_goals rfl
    · cases hb
  · cases hb

/-- From position `i`, the search by position followed by reading the pair, and `firstDiff`, with
fuel above the positions left, give the same computation at the rule monad: by induction on the
fuel. -/
private theorem firstFalseIdx_firstDiff {e : Level} {fr : Bool}
    (eq : Value → Value → PyM σ e fr Bool) (xs ys : Array Value) :
    ∀ (f₁ f₂ i : Nat), min xs.size ys.size - i ≤ f₁ → min xs.size ys.size - i < f₂ →
      (Strata.Dyn.firstFalseIdxFrom (pairEq eq xs ys) (min xs.size ys.size) f₁ i >>=
        pairAt xs ys) =
      firstDiff eq xs ys (min xs.size ys.size) f₂ i
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, f₂ + 1, i, h₁, _ => by
    have hge : i ≥ min xs.size ys.size := by omega
    unfold Strata.Dyn.firstFalseIdxFrom firstDiff
    simp only [hge, ↓reduceIte]
    rfl
  | f₁ + 1, f₂ + 1, i, h₁, h₂ => by
    unfold Strata.Dyn.firstFalseIdxFrom firstDiff
    by_cases hi : i < min xs.size ys.size
    · have hx : i < xs.size := by omega
      have hy : i < ys.size := by omega
      have hge : ¬ i ≥ min xs.size ys.size := by omega
      simp only [hi, hge, ↓reduceIte, pairEq, Array.getElem?_eq_getElem hx,
        Array.getElem?_eq_getElem hy, pym_bind_assoc]
      congr 1; funext b; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, pym_pure_bind, pairAt]
        rw [Array.getElem?_eq_getElem hx, Array.getElem?_eq_getElem hy]
      · simp only [↓reduceIte]
        exact firstFalseIdx_firstDiff eq xs ys f₁ f₂ (i + 1) (by omega) (by omega)
    · have hge : i ≥ min xs.size ys.size := by omega
      simp only [hi, hge, ↓reduceIte]
      rfl

/-- At the rule monad, `firstDiffIdx` is the search of `firstDiff` from position 0, over the
positions of both arrays. -/
theorem firstDiffIdx_eq {e : Level} {fr : Bool} (eq : Value → Value → PyM σ e fr Bool)
    (xs ys : Array Value) :
    firstDiffIdx eq xs ys =
      firstDiff eq xs ys (min xs.size ys.size) (min xs.size ys.size + 1) 0 := by
  unfold firstDiffIdx
  rw [PyPure.segFirstFalseIdxA_eq _ _ _ (pairEq_of_fast eq xs ys)]
  unfold Strata.Dyn.firstFalseIdxM
  exact firstFalseIdx_firstDiff eq xs ys (min xs.size ys.size) (min xs.size ys.size + 1) 0
    (by omega) (by omega)

end

end StrataPython.Dyn.Sem
