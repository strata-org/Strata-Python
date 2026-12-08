/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.MonadProps
public import StrataPython.Dyn.Sem.DictLookup
public import StrataPython.Dyn.Sem.DictProps

set_option autoImplicit false

/-!
# The direct path of a dict lookup

Before it compares any key, `dictLookup` checks whether hashes may collide, whether a deletion
makes the answer depend on CPython's table layout, and whether a comparison may run user code.
None of these can happen for a probe of class `builtin` in a table that holds no key of class
`symHash` or `user` (`DictTable.directPath`).  There, at the rule monad, the lookup is a loop over
the entries of the probe's hash, `directLoop`, whose comparison is a pure function,
`lookupComparePure`.  The loop makes the same reads of the store as `dictLookup`, in the same
order: the keys' version before the loop, and again after each compared entry.

Key theorem: `dictLookup_eq_directLoop`, which says that at the rule monad `dictLookup` is
`directLoop` after a read of the keys' version, for a built-in probe in a table whose map of rare
groups is empty and whose live entries are all of class `builtin`.  It rests on:

* `lookupCompare_eq_pure`: in any monad, a comparison that can't run user code gives
  `lookupComparePure`'s answer, or `ops.gap` with its message;
* `collisionCount_of_isEmpty`: a built-in probe considers no colliding group when the map of rare
  groups is empty;
* `lookupLoop_eq_directLoop`: the comparison loop, by induction on the positions.

`Prim.dictLocateFromFast` (in `Concrete.lean`) takes the path, and its `@[csimp]` lemma
`Prim.dictLocateFrom_eq_dictLocateFromFast` proves it equal to `Prim.dictLocateFrom`.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects

@[expose] public section

/-- Whether a lookup of a probe of class `kc` in the dict table `t` takes the direct path: the
probe is a built-in key, and `t` holds no key of class `symHash` or `user`.  It reads the map of
`t.groups`, not a scan of the entries: only compiled code runs it, through the `@[csimp]` lemma
`Prim.dictLocateFrom_eq_dictLocateFromFast`. -/
def DictTable.directPath (t : DictTable) (kc : KeyClass) : Bool :=
  kc == .builtin && t.groups.map.isEmpty

/-- `stored == probe` where the comparison runs no user code, as `lookupCompare` decides it: two
objects by identity, two symbolic hash values by their sources, and any other pair by `pyEqImm`;
an error with the message of the gap where the model doesn't decide it. -/
def lookupComparePure (stored probe : Value) : Except String Bool :=
  match stored, probe with
  | .obj a, .obj b =>
    if a == b then .ok true else .error "comparing two objects is not modelled yet"
  | stored, probe => match stored, probe with
    | .symHash a, .symHash b =>
      if a == b then .ok true
      else .error "== on two possibly equal symbolic hash values depends on the hash seed"
    | _, _ => match pyEqImm stored probe with
      | some r => .ok r
      | none => .error "comparing these dict keys is not modelled yet"

section
universe u
variable {m : Type → Type u} [Monad m]

/-- **A comparison that can't run user code gives `lookupComparePure`'s answer**, in any monad:
its result, or `ops.gap` with its message. -/
private theorem lookupCompare_eq_pure (ops : LookupOps m) (kc : KeyClass) (k : Value)
    (e : DictEntry) (hu : kc.mayRunUser e.cls = false) :
    lookupCompare ops kc k e = match lookupComparePure e.key k with
      | .ok r => pure r
      | .error msg => ops.gap msg := by
  unfold lookupCompare lookupComparePure
  generalize e.key = s
  split
  · rename_i a b
    by_cases hab : a = b <;> simp [hab, hu]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> simp_all

end

/-- A probe of class `builtin` considers no group of any kind when the map of groups by hash kind
and rare class is empty: there is no key of class `symHash` or `user` to collide with. -/
private theorem collisionCount_of_isEmpty {α : Type}
    {fg : α → Option ((HashKind × RareClass) × Hash)} {fk : α → Option (HashKind × Hash)}
    {es : Array α}
    (groups : Groups α (HashKind × RareClass) Hash fg es) (kinds : Groups α HashKind Hash fk es)
    (h : Hash) (k : HashKind) (hg : groups.map.isEmpty = true) :
    collisionCount groups kinds .builtin h k = 0 := by
  simp [collisionCount, groups.keys_eq_nil_of_isEmpty hg]

section
variable {σ : Type} [Store σ] [Decode σ] {e : Level} {fr : Bool}

/-- `lookupLoop` on the direct path, at the rule monad: compare the probe `k` with the live entries
at the positions `cs` in order, by `lookupComparePure`, until one is equal; after each comparison,
read the dict's keys' version with `read`, and stop with a gap if it is no longer `v0`. -/
def directLoop (read : PyM σ e fr DictTable) (t : DictTable) (k : Value) (v0 : Nat) :
    List Nat → PyM σ e fr (Option Nat)
  | [] => pure none
  | i :: rest =>
    match t.entry? i with
    | none => directLoop read t k v0 rest
    | some en =>
      match lookupComparePure en.key k with
      | .error msg => PyM.gap msg
      | .ok r => do
        if (← read).keysVersion != v0 then
          PyM.gap "a dict that changes during a lookup is not modelled yet"
        else if r then pure (some i)
        else directLoop read t k v0 rest

/-- **On the direct path, the comparison loop is `directLoop`**, at the rule monad, when every live
entry of `t` is of class `builtin`: then no comparison runs user code, and no false comparison
stops with a gap.  By induction on the positions. -/
private theorem lookupLoop_eq_directLoop (read : PyM σ e fr DictTable)
    (choose? : Option (Nat → PyM σ e fr Nat)) (eq : Value → PyM σ e fr Bool)
    (structural : Value → List Value → PyM σ e fr Bool) (t : DictTable) (k : Value)
    (hb : ∀ i en, t.entry? i = some en → en.cls = .builtin) (v0 : Nat) :
    ∀ cs : List Nat,
      lookupLoop (⟨PyM.gap, choose?, eq, (·.keysVersion) <$> read, structural⟩ :
        LookupOps (PyM σ e fr)) t .builtin k v0 false cs = directLoop read t k v0 cs
  | [] => rfl
  | i :: rest => by
    have ih := lookupLoop_eq_directLoop read choose? eq structural t k hb v0 rest
    have hrest : rest.any (fun j => (t.entry? j).any (KeyClass.mayRunUser .builtin ·.cls)) =
        false := by
      rw [List.any_eq_false]
      intro j _
      cases hj : t.entry? j with
      | none => simp
      | some en' => simp [KeyClass.mayRunUser, hb j en' hj]
    rw [lookupLoop.eq_def, directLoop.eq_def]
    dsimp only
    cases hi : t.entry? i with
    | none => exact ih
    | some en =>
      have hc := hb i en hi
      dsimp only
      rw [lookupCompare_eq_pure _ _ _ _ (by simp [KeyClass.mayRunUser, hc])]
      cases lookupComparePure en.key k with
      | error msg => rfl
      | ok r =>
        have hmr : KeyClass.mayRunUser .builtin en.cls = false := by
          simp [KeyClass.mayRunUser, hc]
        simp only [hmr, hrest, Bool.not_false, Bool.or_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        rw [← ih]
        rfl

/-- **On the direct path, `dictLookup` is `directLoop` after a read of the keys' version**, at the
rule monad: for a built-in probe in a table whose map of rare groups is empty and whose live
entries are all of class `builtin`.  No group of another hash can hold an equal key, so no choice is
drawn; no entry is of class `user`, so a deletion doesn't make the lookup gap and `loopRunsNoUser`
answers `false` without a request; and no comparison can run user code, so the comparison loop is
the direct loop. -/
theorem dictLookup_eq_directLoop (read : PyM σ e fr DictTable)
    (choose? : Option (Nat → PyM σ e fr Nat)) (eq : Value → PyM σ e fr Bool)
    (structural : Value → List Value → PyM σ e fr Bool) (t : DictTable) (k : Value) (h : Hash)
    (hg : t.groups.map.isEmpty = true) (hb : ∀ i en, t.entry? i = some en → en.cls = .builtin) :
    dictLookup (⟨PyM.gap, choose?, eq, (·.keysVersion) <$> read, structural⟩ :
        LookupOps (PyM σ e fr)) t k .builtin h =
      (do directLoop read t k (← read).keysVersion (t.positions h).toList) := by
  have hcol : ∀ k', t.collisionGroups .builtin h k' = 0 := fun k' =>
    collisionCount_of_isEmpty _ _ h k' hg
  have hdel : ((t.positions h).toList.any fun j => (t.entry? j).any (·.cls == .user)) = false := by
    rw [List.any_eq_false]
    intro j _
    cases hj : t.entry? j with
    | none => simp
    | some en' => simp [hb j en' hj]
  have hkeys : (((t.positions h).toList.filterMap fun j =>
      (t.entry? j).map fun en => (en.key, en.cls)).any (·.2 == .user)) = false := by
    rw [List.any_eq_false]
    intro p hp
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hp
    cases hj' : t.entry? j with
    | none => simp [hj'] at hj
    | some en' =>
      simp only [hj', Option.map_some, Option.some.injEq] at hj
      subst hj
      simp [hb j en' hj']
  have hbu : (KeyClass.builtin == KeyClass.user) = false := rfl
  unfold dictLookup loopRunsNoUser
  simp only [hcol, hdel, hkeys, hbu, ite_self, beq_self_eq_true, Bool.and_self, Bool.and_false,
    Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pym_pure_bind,
    lookupLoop_eq_directLoop read choose? eq structural t k hb]
  rfl

end

end

end StrataPython.Dyn.Sem
