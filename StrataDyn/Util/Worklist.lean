/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Std.Data.HashMap
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# Depth first from a worklist

`run` closes a set under a graph, from a worklist taken last item first, and threads a state
through the items it takes, in that order; each item's step, in a monad, says whether to take it
and what it leads to.  `dfs` is its pure case, in which every item not yet taken is taken.  Both
are total: the graph is defined on a finite support (`Graph`), and each step either takes an item
of the support not yet taken, or shrinks the worklist, since an item where the graph is not
defined leads nowhere.

## Main definitions

* `Graph`: what each item leads to, defined only on a finite support; `Graph.ofMap` and
  `Graph.ofArray` read a map at its keys and an array at its indices;
* `run`: the closure and the state, by a monadic step;
* `dfs`: the closure and the state, by a pure visit.
-/

namespace Strata.Dyn.Util.Worklist

public section

variable {κ γ : Type} [BEq κ] [Hashable κ]

/-- What an item leads to, where it leads anywhere: `get?`, defined only on `support`, which only
the termination measure reads, so it is never computed. -/
structure Graph (κ γ : Type) where
  get? : κ → Option γ
  support : Unit → List κ
  mem_support : ∀ k g, get? k = some g → k ∈ support ()

/-- The graph of a map, defined at its keys. -/
def Graph.ofMap [LawfulBEq κ] (m : Std.HashMap κ γ) : Graph κ γ where
  get? k := m[k]?
  support _ := m.keys
  mem_support _ _ h :=
    Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h]))

/-- The graph of an array, defined at its indices. -/
def Graph.ofArray (a : Array γ) : Graph Nat γ where
  get? i := a[i]?
  support _ := List.range a.size
  mem_support _ _ h := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp h).1

/-- Taking `x` leaves no more items of `u` to take. -/
private theorem countP_insert_le [LawfulBEq κ] (u : List κ) (seen : Std.HashSet κ) (x : κ) :
    u.countP (!(seen.insert x).contains ·) ≤ u.countP (!seen.contains ·) :=
  List.countP_mono_left fun _ _ h => by simp_all [Std.HashSet.contains_insert]

/-- Taking `x` of `u`, not yet taken, leaves fewer items of `u` to take. -/
private theorem countP_insert_lt [LawfulBEq κ] {u : List κ} {seen : Std.HashSet κ} {x : κ}
    (hx : x ∈ u) (hs : seen.contains x = false) :
    u.countP (!(seen.insert x).contains ·) < u.countP (!seen.contains ·) := by
  induction u with
  | nil => simp at hx
  | cons y u ih =>
    have hle := countP_insert_le u seen x
    rw [List.countP_cons, List.countP_cons]
    by_cases hy : y = x
    · subst hy
      have : (seen.insert y).contains y = true := by simp [Std.HashSet.contains_insert]
      simp only [this, hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hih := ih (by simpa [Ne.symm hy] using hx)
      have hkeep : (seen.insert x).contains y = seen.contains y := by
        simp [Std.HashSet.contains_insert, Ne.symm hy]
      simp only [hkeep]
      omega

/-- The set `seen` closed under `g` from `walk`, last item first, and `s` threaded through the
items it takes, in that order.  An item `seen` has is dropped.  At another, `step` with the state
and what `g` gives there either declines it (`none`), which drops it untaken, or gives the next
state and the items it leads to: the item is taken, and those items are pushed, in order, if `g`
is defined at it. -/
def run {m : Type → Type} [Monad m] [LawfulBEq κ] {σ : Type} (g : Graph κ γ)
    (step : σ → κ → Option γ → m (Option (σ × Array κ)))
    (seen : Std.HashSet κ) (s : σ) (walk : Array κ) : m (Std.HashSet κ × σ) := do
  match _hw : walk.back? with
  | none => return (seen, s)
  | some x =>
    if _hs : seen.contains x then run g step seen s walk.pop
    else
      match ← step s x (g.get? x) with
      | none => run g step seen s walk.pop
      | some (s', more) =>
        match _hg : g.get? x with
        | some _ => run g step (seen.insert x) s' (walk.pop ++ more)
        | none => run g step (seen.insert x) s' walk.pop
termination_by ((g.support ()).countP (!seen.contains ·), walk.size)
decreasing_by
  all_goals have hpos : 0 < walk.size := by rcases walk with ⟨_ | _⟩ <;> simp_all
  any_goals exact Prod.Lex.right _ (by rw [Array.size_pop]; exact Nat.sub_lt hpos Nat.one_pos)
  · exact Prod.Lex.left _ _ (countP_insert_lt (g.mem_support x _ _hg) (by simpa using _hs))
  · rcases Nat.lt_or_eq_of_le (countP_insert_le (g.support ()) seen x) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ (by rw [Array.size_pop]; exact Nat.sub_lt hpos Nat.one_pos)

/-- `run`'s pure case that takes every item not yet taken: `visit` gives the next state, and
`next` what the item leads to where `g` is defined. -/
def dfs [LawfulBEq κ] {σ : Type} (g : Graph κ γ) (next : κ → γ → Array κ) (visit : σ → κ → σ)
    (seen : Std.HashSet κ) (s : σ) (walk : Array κ) : Std.HashSet κ × σ :=
  Id.run <| run g (fun s x y => pure (some (visit s x, (y.map (next x)).getD #[]))) seen s walk

end

end Strata.Dyn.Util.Worklist
