/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import StrataPython.Admission.PyLateV0.Cells.State

/-!
Properties of the abstract states in `State.lean`, about one field: `hasIterators`, which
`markKeysChanged` reads to skip its search for iterators.

Key theorems: these operations keep `hasIterators` true once it is true.
- `markKeysChanged_hasIterators`, `heapSet_hasIterators`, `join_hasIterators`,
  `foldRecent_hasIterators`, `heapDel_hasIterators`, `envSet_hasIterators`,
  `sizeSet_hasIterators`.
- `heapSet_iteratorSource_hasIterators`: writing an `.iteratorSource` cell sets the flag.

They don't cover the other operations that make a state. Those copy a state with
`{ st with ... }`, which keeps the fields it doesn't name. `AState` gives `hasIterators` no
default, so a state built from its fields, without a state to copy, must set it (`AState.empty`
is the empty state).
-/

@[expose] public section

namespace StrataPython.Admission.PyLateV0
namespace AState

/-- Marking iterators, one after the other, with any marker value, keeps the flag. -/
private theorem foldl_mark_hasIterators (marker : AbsVal) (xs : List Loc) (st : AState) :
    (xs.foldl (fun st i => { st with heap := st.heap.insert (i, .keysChanged) marker })
      st).hasIterators = st.hasIterators := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Marking the iterators over a collection keeps the flag. -/
theorem markKeysChanged_hasIterators (st : AState) (l : Loc) :
    (st.markKeysChanged l).hasIterators = st.hasIterators := by
  unfold markKeysChanged
  simp only [Id.run]
  split
  · rfl
  · exact foldl_mark_hasIterators _ _ _

/-- A write of a cell keeps the flag. -/
theorem heapSet_hasIterators (st : AState) (l : Loc) (f : CellSelector) (v : AbsVal)
    (h : st.hasIterators = true) : (st.heapSet l f v).hasIterators = true := by
  unfold heapSet
  split <;> simp_all [markKeysChanged_hasIterators]

/-- A write of an iterator's `.iteratorSource` cell sets the flag. -/
theorem heapSet_iteratorSource_hasIterators (st : AState) (l : Loc) (v : AbsVal) :
    (st.heapSet l .iteratorSource v).hasIterators = true := by
  unfold heapSet
  simp only [Bool.or_eq_true]
  exact Or.inr rfl

/-- A join has the flag when either side has it. -/
theorem join_hasIterators (a b : AState) :
    (a.join b).hasIterators = (a.hasIterators || b.hasIterators) := by
  simp [join]

/-- The recency fold keeps the flag. -/
theorem foldRecent_hasIterators (st : AState) (site : NodeId) (cls : LocCls) :
    (st.foldRecent site cls).hasIterators = st.hasIterators := by
  simp [foldRecent]

/-- Deleting a cell keeps the flag. -/
theorem heapDel_hasIterators (st : AState) (l : Loc) (f : CellSelector) :
    (st.heapDel l f).hasIterators = st.hasIterators := by
  unfold heapDel
  dsimp only
  split <;> (try split) <;> simp [markKeysChanged_hasIterators]

/-- Binding a name keeps the flag. -/
theorem envSet_hasIterators (st : AState) (x : String) (v : AbsVal) :
    (st.envSet x v).hasIterators = st.hasIterators := rfl

/-- Setting a collection's size keeps the flag. -/
theorem sizeSet_hasIterators (st : AState) (l : Loc) (value : Size) :
    (st.sizeSet l value).hasIterators = st.hasIterators := by
  unfold sizeSet
  split <;> rfl

end AState
end StrataPython.Admission.PyLateV0
