/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Set
public import StrataPython.Dyn.Sem.IndexProps

set_option autoImplicit false

/-!
# Properties of set tables

Key theorems: `SetSlot.groupKey_eq_some_iff` (a slot's group key is its hash kind, rare class and
hash, and it has none for an entry of class `builtin`), `SetTable.rareGroupCount_spec` and `SetTable.kindGroupCount_spec`, which say what the
two counts of distinct hashes count.
-/

namespace StrataPython.Dyn.Sem

/-- A slot has the group key `((k, r), h)` exactly when it holds an entry of hash `h`, of hash
kind `k` and of class `r`. -/
public theorem SetSlot.groupKey_eq_some_iff (s : SetSlot) (k : HashKind) (r : RareClass) (h : Hash) :
    SetSlot.groupKey s = some ((k, r), h) ↔
      ∃ key c, s = .entry h key c ∧ h.kind = k ∧ c = ↑r := by
  cases s with
  | entry h' key c =>
    cases c <;> cases r <;>
      simp [SetSlot.groupKey, KeyClass.rare?, RareClass.toKeyClass] <;> grind
  | _ => simp [SetSlot.groupKey]

end StrataPython.Dyn.Sem

namespace StrataPython.Dyn.Sem.SetTable

/-- `rareGroupCount k c` is the length of a list without duplicates of exactly the hashes `h`
such that some entry has the hash `h`, the hash kind `k` and the rare class `c` -/
public theorem rareGroupCount_spec (t : SetTable) (k : HashKind) (c : RareClass) :
    ∃ l : List Hash, l.Nodup ∧
      (∀ h, h ∈ l ↔ 0 < countBy SetSlot.groupKey t.slots ((k, c), h)) ∧
      t.rareGroupCount k c = l.length :=
  t.groups.count_spec (k, c)

/-- `kindGroupCount k` is the length of a list without duplicates of exactly the hashes `h` such
that some entry has the hash `h` and the hash kind `k`, whatever its key class. -/
public theorem kindGroupCount_spec (t : SetTable) (k : HashKind) :
    ∃ l : List Hash, l.Nodup ∧
      (∀ h, h ∈ l ↔ 0 < countBy SetSlot.kindKey t.slots (k, h)) ∧
      t.kindGroupCount k = l.length :=
  t.kindGroups.count_spec k

end StrataPython.Dyn.Sem.SetTable
