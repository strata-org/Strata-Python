/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Index

set_option autoImplicit false

/-!
# Reading groups, and the properties of indexes

The reads of a `Groups` are scans of its array, which the kernel reduces: `Groups.keys c` lists
the distinct keys of class `c` (`keysBy`), and `Groups.count c` counts them.  The keys of the map
of class `c` are those of the scan, in some order, so the map's size, membership and counting
folds give the scan's answers, and `@[csimp]` swaps in the map's size, which the compiled code
runs.  The reads are defined here, beside the theorem that swaps the map in, so that no code that
counts can compile the scan.

Key theorems:
* `Groups.count_spec`: `Groups.count c` is the number of distinct keys of class `c`;
* `Groups.size_eq`, `Groups.contains_eq` and `Groups.fold_eq`: the map of a class gives the
  scan's number of keys, membership and counts;
* `Groups.keys_eq_nil_of_isEmpty`: when the map is empty, no element of the array has a key of any
  class;
* `Groups.count_eq_countFast`: compiled code counts through the map.
-/

namespace StrataPython.Dyn.Sem

@[expose] public section

/-- The distinct keys `k` of the elements `x` of `es` with `f x = some (c, k)`, in the order of
their first such element.  It takes time quadratic in the size of `es`; compiled code reads the map
of a `Groups` instead. -/
def keysBy {α C K : Type} [BEq C] [BEq K] (f : α → Option (C × K)) (es : Array α) (c : C) :
    List K :=
  (es.toList.filterMap fun x =>
    (f x).bind fun (c', k) => if c' == c then some k else none).eraseDups

/-- Removing the duplicates of a list leaves one in which no element occurs twice. -/
private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    (l : List α) → l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A key is among the distinct keys of class `c` of an array exactly when some element of the
array has that key with that class. -/
private theorem mem_keysBy {α C K : Type} [BEq C] [LawfulBEq C] [BEq K] [LawfulBEq K]
    (f : α → Option (C × K)) (es : Array α) (c : C) (k : K) :
    k ∈ keysBy f es c ↔ 0 < countBy f es (c, k) := by
  simp only [keysBy, countBy, List.mem_eraseDups, List.mem_filterMap, List.countP_pos_iff,
    beq_iff_eq]
  constructor
  · rintro ⟨x, hx, hk⟩
    match hf : f x, hk with
    | some (c', k'), hk =>
      simp only [Option.bind_some] at hk
      split at hk
      · cases hk; exact ⟨x, hx, by simp_all⟩
      · cases hk
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, hx, by simp [hf]⟩

/-- A fold that adds one for each element that passes `p` ends at its start plus the number of
those elements. -/
private theorem foldl_count {α : Type} (p : α → Bool) (l : List α) (n : Nat) :
    l.foldl (fun n x => if p x then n + 1 else n) n = n + l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.countP_cons]; split <;> omega

namespace Groups

variable {α C K : Type} [BEq C] [Hashable C] [BEq K] [Hashable K] {f : α → Option (C × K)}
  {es : Array α}

/-- The distinct keys of class `c`, in the order of their first elements: the scan.  It is for
specifications and has no `@[csimp]`, since a map cannot give that order; compiled code counts
through `count` and `collisionCount`. -/
def keys (_ : Groups α C K f es) (c : C) : List K := keysBy f es c

/-- The number of distinct keys of class `c`: the scan.  It takes the laws that its `@[csimp]`
needs. -/
def count [LawfulBEq C] [LawfulBEq K] (g : Groups α C K f es) (c : C) : Nat := (g.keys c).length

/-- `count` through the map, which compiled code runs. -/
def countFast [LawfulBEq C] [LawfulBEq K] (g : Groups α C K f es) (c : C) : Nat :=
  (g.map.getD c ∅).size

variable [LawfulBEq C] [LawfulBEq K]

/-- The keys that the map of groups holds for class `c` are the distinct keys of that class in the
array, in some order. -/
private theorem keys_perm (g : Groups α C K f es) (c : C) :
    (g.map.getD c ∅).keys.Perm (g.keys c) := by
  have hnd : (g.keys c).Nodup := nodup_eraseDups _
  refine (List.perm_ext_iff_of_nodup Std.HashMap.nodup_keys hnd).mpr fun k => ?_
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?, g.wf, Groups.keys, mem_keysBy]
  cases countBy f es (c, k) <;> simp [nz]

/-- The size of the map of groups for class `c` is the number of distinct keys of that class in
the array. -/
theorem size_eq (g : Groups α C K f es) (c : C) : (g.map.getD c ∅).size = (g.keys c).length := by
  rw [← Std.HashMap.length_keys]; exact (g.keys_perm c).length_eq

/-- When the map of a `Groups` is empty, no element of its array has a key of any class: the map
holds every class that an element has. -/
theorem keys_eq_nil_of_isEmpty (g : Groups α C K f es) (hg : g.map.isEmpty = true) (c : C) :
    g.keys c = [] := by
  have hs := g.size_eq c
  rw [Std.HashMap.getD_of_isEmpty hg, Std.HashMap.size_empty] at hs
  exact List.eq_nil_of_length_eq_zero hs.symm

/-- The map of groups for class `c` contains a key exactly when it is a key of that class in the
array. -/
theorem contains_eq (g : Groups α C K f es) (c : C) (k : K) :
    (g.map.getD c ∅).contains k = (g.keys c).contains k := by
  rw [← Std.HashMap.contains_keys]; exact (g.keys_perm c).contains_eq

/-- A fold over the map of groups for class `c` that counts the keys passing `p` gives the number
of distinct keys of that class in the array that pass `p`, whatever order the map visits them
in. -/
theorem fold_eq (g : Groups α C K f es) (c : C) (p : K → Bool) :
    (g.map.getD c ∅).fold (init := 0) (fun n k _ => if p k then n + 1 else n) =
      (g.keys c).countP p := by
  rw [Std.HashMap.fold_eq_foldl_keys (f := fun n k => if p k then n + 1 else n), foldl_count,
    Nat.zero_add, (g.keys_perm c).countP_eq]

/-- Compiled code counts the distinct keys of a class by the size of its map, which is the
scan's count for all groups. -/
@[csimp] theorem count_eq_countFast : @count = @countFast := by
  funext α C K _ _ _ _ f es _ _ g c
  exact (g.size_eq c).symm

/-- `count c` is the length of a list without duplicates of exactly the keys `k` that some element
of `es` has with the class `c`. -/
theorem count_spec (g : Groups α C K f es) (c : C) :
    ∃ l : List K, l.Nodup ∧ (∀ k, k ∈ l ↔ 0 < countBy f es (c, k)) ∧ g.count c = l.length :=
  ⟨g.keys c, nodup_eraseDups _, mem_keysBy f es c, rfl⟩

end Groups

end

end StrataPython.Dyn.Sem
