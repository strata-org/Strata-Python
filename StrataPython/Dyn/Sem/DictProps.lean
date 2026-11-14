/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Dict
public import StrataPython.Dyn.Sem.IndexProps

set_option autoImplicit false

/-!
# Properties of dict tables

Key theorems:
* `DictTable.objPositions_eq` and `DictTable.userImmPositions_eq`: the object reads are the scan;
* `KeyClass.rare?_eq_some_iff` and `DictEntry.groupKey_eq_some_iff`: an entry's group key is
  its hash kind, rare class and hash, and it has none when its class is `builtin`;
* `DictTable.rareGroupCount_spec`: `rareGroupCount` counts the distinct hashes of the live
  entries of one hash kind and rare class, and `DictTable.kindGroupCount_spec` those of one hash
  kind, of any class.
-/

namespace StrataPython.Dyn.Sem

/-- `c.rare?` is `r` exactly when `c` is `r`. -/
public theorem KeyClass.rare?_eq_some_iff (c : KeyClass) (r : RareClass) : c.rare? = some r ↔ c = ↑r := by
  cases c <;> cases r <;> simp [KeyClass.rare?, RareClass.toKeyClass]

/-- An entry has the group key `((k, r), h)` exactly when it is live, of hash kind `k`, of class
`r` and of hash `h`. -/
public theorem DictEntry.groupKey_eq_some_iff (e? : Option DictEntry) (k : HashKind) (r : RareClass)
    (h : Hash) : DictEntry.groupKey e? = some ((k, r), h) ↔
      ∃ e, e? = some e ∧ e.hash.kind = k ∧ e.cls = ↑r ∧ e.hash = h := by
  cases e? with
  | none => simp [DictEntry.groupKey]
  | some e =>
    cases hc : e.cls <;> cases r <;>
      simp [DictEntry.groupKey, KeyClass.rare?, RareClass.toKeyClass, hc] <;> grind

end StrataPython.Dyn.Sem

namespace StrataPython.Dyn.Sem.DictTable

/-- `objPositions` is the scan. -/
public theorem objPositions_eq (t : DictTable) (id : ObjId) :
    t.objPositions id = positionsBy DictEntry.objKey t.entries id := rfl

/-- `userImmPositions` is the scan. -/
public theorem userImmPositions_eq (t : DictTable) (k : Value) :
    t.userImmPositions k = positionsBy DictEntry.userImmKey t.entries k := rfl

/-- `rareGroupCount k c` is the length of a list without duplicates of exactly the hashes `h` such
that some live entry has the hash `h`, the hash kind `k` and the rare class `c` -/
public theorem rareGroupCount_spec (t : DictTable) (k : HashKind) (c : RareClass) :
    ∃ l : List Hash, l.Nodup ∧
      (∀ h, h ∈ l ↔ 0 < countBy DictEntry.groupKey t.entries ((k, c), h)) ∧
      t.rareGroupCount k c = l.length :=
  t.groups.count_spec (k, c)

/-- `kindGroupCount k` is the length of a list without duplicates of exactly the hashes `h` such
that some live entry has the hash `h` and the hash kind `k`, whatever its key class. -/
public theorem kindGroupCount_spec (t : DictTable) (k : HashKind) :
    ∃ l : List Hash, l.Nodup ∧
      (∀ h, h ∈ l ↔ 0 < countBy DictEntry.kindKey t.entries (k, h)) ∧
      t.kindGroupCount k = l.length :=
  t.kindGroups.count_spec k

end StrataPython.Dyn.Sem.DictTable
