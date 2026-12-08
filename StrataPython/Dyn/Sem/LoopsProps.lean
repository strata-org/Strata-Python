/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataPython.Dyn.Sem.Proto.Ops
public import StrataPython.Dyn.Sem.Proto.Containers
public import StrataPython.Dyn.Sem.Contracts.Ops

set_option autoImplicit false

/-!
# The rules' loops over a value's members are plain monadic loops at the rule monad

`Proto.hashN` and the tuple comparisons (`Proto.firstDiffIdx`) run their loops over a value's
members through the record's segmented loops, which take the members known to be `pure` with a
loop of their own.  At the rule monad these are plain monadic loops:

* `hashN_members`: a tuple's member hashes are `List.mapM (hashN fuel)`;
* `firstDiffIdx_eq`: the search for the first members that differ is `firstDiff` from position 0;
* `pairEq_of_fast`: where `pairSameFast` answers, `pairEq` gives that answer with no request.

The loops over a call's keyword entries run through the record's fold `segFoldA`, which takes the
keys whose step the record knows to be `pure` with a loop of their own, and `py.argOf` searches them
with `find?`.  At the rule monad each is a plain monadic loop over the entries (a `for` loop,
`mapM`, `allM` or `filterMapM`), by `argOf_eq` for `py.argOf` and by these theorems for the folds:
`checkKwargs_eq`, `allStrKeys_eq` (`kwargsKeysGap`), `posOnlyKeysGap_eq` and `bindArgsKeys_eq`
(`bindArgsWith`), `kwPairs_eq`, `kwEntries_eq`, `keywordsCheck_eq`, `strKeyNames_eq` and
`bindPyKeys_eq` (`bindPyFull`), `onlyReverseKeys_eq` (`sorted`), `kwargsStrCheck_eq` and
`mergeKwargs_eq`, `enumerateKeywords_eq` (`enumerate`), `totalKeywords_eq` (`TypedDict`) and
`strEntries_eq` (the contracts).

The loops of a class statement over the items of `__slots__` and over the classes of the bases'
MROs run through the same fold, and the search for a class's position through the record's
`segFirstFalseIdxA`.  At the rule monad each is a `for` loop: `slotNames_eq` (`typeNew`),
`indexOf_eq`, and `c3Ids_eq` and `c3BaseIds_eq` (`c3Order`).  By `indexOf_of_fast`, where
`indexOfFast?` answers, `indexOf` gives that answer with no request.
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
      -- are not markers or model attributes.  `immViewAll` gives neither as a tuple, with no
      -- request, so `sameOrEq`'s check for two tuples goes on to `is`, whatever its test for a
      -- model attribute gives.
      cases x
      case tuple | symHash | marker =>
        cases y <;> first | cases hid | (rename_i _ _ _ k _; cases k <;> cases hid)
      all_goals (generalize PyPure.modelCallee (m := PyM σ e fr) y = c; cases c <;> rfl)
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

/-! ## Loops over a call's keyword entries

Each loop below runs through the record's fold `segFoldA` (or `segMapList`, built on it).  Its
fast step answers only where the record's pure view `immViewFast?` gives the key's immediate and
the loop's full step, its slow step, raises nothing: for a key that is exactly a `str`, for any
immediate in `allStrKeys` and `posOnlyKeysGap`, whose steps raise nothing on one, and, in
`onlyReverseKeys`, for every key after the first that is not `"reverse"`, which `allM` doesn't
view.  At the rule monad each fold is the plain monadic loop on the right-hand side of its theorem,
so it views the same keys in the same order, and raises, stops with a gap or writes at the same
key.  `argOf_eq` shows the same of `py.argOf`, which searches the entries with `find?`. -/

attribute [local instance] pym_lawful

/-- A `for` loop over an array whose body always goes on, with the state `to c` of a fold's state
`c`, is the fold. -/
private theorem forIn_eq_foldlM_map {m : Type → Type 1} [Monad m] [LawfulMonad m] {α β γ : Type}
    (to : γ → β) (f : α → β → m (ForInStep β)) (g : γ → α → m γ)
    (h : ∀ a c, f a (to c) = (fun c' => ForInStep.yield (to c')) <$> g c a) :
    ∀ (l : List α) (init : γ), forIn l (to init) f = to <$> l.foldlM g init
  | [], _ => by simp
  | a :: l, init => by
    simp only [List.forIn_cons, h, List.foldlM_cons, bind_map_left, map_bind]
    congr 1; funext c'
    exact forIn_eq_foldlM_map to f g h l c'

/-- A `for` loop over an array whose body always goes on, as `h` says, is the fold over the array's
list (by core's `Array.forIn_yield_eq_foldlM`). -/
private theorem forIn_eq_foldlM_of {m : Type → Type 1} [Monad m] [LawfulMonad m] {α β : Type}
    (xs : Array α) (init : β) (f : α → β → m (ForInStep β)) (g : β → α → m β)
    (h : ∀ a b, f a b = ForInStep.yield <$> g b a) : forIn xs init f = xs.toList.foldlM g init := by
  have hf : f = fun a b => (fun c => ForInStep.yield c) <$> g b a := funext fun a => funext (h a)
  rw [hf, Array.forIn_yield_eq_foldlM (g := fun _ _ c => c), Array.foldlM_toList]
  simp only [id_map']

/-- The array of a list reversed after a new head is the array of the list reversed, with the head
pushed. -/
private theorem reverse_cons_toArray {α : Type} (a : α) (l : List α) :
    (a :: l).reverse.toArray = l.reverse.toArray.push a := by
  simp

/-- A `for` loop over an array whose body always goes on, with two mutable variables, the second
an array that starts empty, is the fold whose state keeps that array as a list, reversed. -/
private theorem forIn_eq_foldlM_rev {m : Type → Type 1} [Monad m] [LawfulMonad m] {α β γ : Type}
    (xs : Array α) (b₀ : β) (f : α → β × Array γ → m (ForInStep (β × Array γ)))
    (g : β × List γ → α → m (β × List γ))
    (h : ∀ a b r, f a (b, r.reverse.toArray) =
      (fun c => ForInStep.yield (c.1, c.2.reverse.toArray)) <$> g (b, r) a) :
    forIn xs (b₀, #[]) f = (fun c => (c.1, c.2.reverse.toArray)) <$> xs.toList.foldlM g (b₀, []) := by
  rw [← Array.forIn_toList]
  exact forIn_eq_foldlM_map (fun c => (c.1, c.2.reverse.toArray)) f g (fun a c => h a c.1 c.2)
    xs.toList (b₀, [])

/-- The text that `keyStrFast` gives is the key's `str` immediate that `immViewFast?` gives. -/
private theorem immViewFast_of_keyStr {m : Type → Type 1} {V β : Type} [PyPure m V] (e : V × β) (s : PyStr)
    (h : PyPure.keyStrFast m e = some s) : PyPure.immViewFast? (m := m) e.1 = some (.str s) := by
  unfold PyPure.keyStrFast at h
  split at h
  · rename_i s' hs; cases h; exact hs
  · cases h

/-- The text that `keyStrFast` gives is the key's `str` that `immView` gives, with no request. -/
private theorem immView_of_keyStr {m : Type → Type 1} {V β : Type} [PyPure m V] (e : V × β) (s : PyStr)
    (h : PyPure.keyStrFast m e = some s) : PyPure.immView (m := m) e.1 = pure (some (.str s)) :=
  PyPure.immView_of_fast _ _ (immViewFast_of_keyStr e s h)

/-- An entry that `strKeyPassFast` passes has a key whose `str` `immView` gives, with no request. -/
private theorem immView_of_strKeyPass {m : Type → Type 1} {V β : Type} [PyPure m V] (u : Unit)
    (e : V × β) (b : Unit) (h : PyPure.strKeyPassFast m u e = some b) :
    ∃ s, PyPure.immView (m := m) e.1 = pure (some (.str s)) := by
  simp only [PyPure.strKeyPassFast, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, -⟩ := h
  exact ⟨s, immView_of_keyStr e s hs⟩

/-- The key's text and the value that `strKeyPairFast` gives come from a key whose `str` `immView`
gives, with no request. -/
private theorem immView_of_strKeyPair {m : Type → Type 1} {V β γ : Type} [PyPure m V]
    (e : V × β × γ) (b : String × β) (h : PyPure.strKeyPairFast m e = some b) :
    ∃ s, PyPure.immView (m := m) e.1 = pure (some (.str s)) ∧ b = (s.s, e.2.1) := by
  simp only [PyPure.strKeyPairFast, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, immView_of_keyStr e s hs, rfl⟩

/-- At the rule monad, the immediate that `immViewFast?` gives is what the record's `immViewAll`
gives. -/
private theorem immViewAll_of_fast {e : Level} {fr : Bool} (v : Value) (i : Imm Value)
    (h : PyPure.immViewFast? (m := PyM σ e fr) v = some i) :
    PyPure.immViewAll (m := PyM σ e fr) v = pure (some i) := by
  show (Prim.immView v).relax.lift Level.AtLeast.le = _
  rw [(Prim.immView_of_fast (σ := σ) v i h).1]; rfl

/-- At the rule monad, `kwPairs` is the `mapM` over the kwargs dict's entries. -/
theorem kwPairs_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (kw : Value) :
    Builtins.kwPairs (m := PyM σ e fr) kw = (do
      (← PyReads.dictEntries kw).mapM fun (k, v, _) => do
        let some s ← strArg? "a keyword" k | raiseBuiltin "TypeError" "keywords must be strings"
        pure (s, v)) := by
  unfold Builtins.kwPairs
  congr 1; funext es
  rw [segMapList_eq, Array.mapM_eq_mapM_toList]
  all_goals try rfl
  intro x b hb
  obtain ⟨s, hs, rfl⟩ := immView_of_strKeyPair x b hb
  obtain ⟨k, v, _⟩ := x
  dsimp only at hs ⊢
  simp only [strArg?, str?, hs]
  rfl

/-- At the rule monad, `checkKwargs` is the `for` loop over the kwargs dict's entries. -/
theorem checkKwargs_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (kwargs : Value) :
    Proto.checkKwargs (m := PyM σ e fr) kwargs = (do
      for (k, _, _) in ← PyReads.dictEntries kwargs do
        match ← PyPure.immView k with
        | some (.str _) => pure ()
        | some _ => raiseBuiltin "TypeError" "keywords must be strings"
        | none => do
          discard <| strArg? "a keyword" k
          raiseBuiltin "TypeError" "keywords must be strings") := by
  unfold Proto.checkKwargs
  congr 1; funext es
  rw [PyPure.segFoldA_eq]
  · rw [forIn_eq_foldlM_of]
    · rfl
    · intro a b; obtain ⟨k, _, _⟩ := a
      simp only [checkKwargsStep, map_bind]
      congr 1; funext r
      split <;> simp
  · intro a x b hb
    obtain ⟨s, hs⟩ := immView_of_strKeyPass a x b hb
    obtain ⟨k, _, _⟩ := x
    unfold checkKwargsStep
    dsimp only at hs ⊢
    rw [hs]; rfl

/-- At the rule monad, `allStrKeys` is `kwargsKeysGap`'s `for` loop over the entries. -/
theorem allStrKeys_eq {e : Level} {fr : Bool} (es : Array (Value × Value × Hash)) :
    Proto.allStrKeys (m := PyM σ e fr) es = (do
      let mut allStr := true
      for (k, _, _) in es do
        if !((← PyPure.immView k) matches some (.str _)) then allStr := false
      return allStr) := by
  unfold Proto.allStrKeys
  rw [PyPure.segFoldA_eq]
  · simp only [bind_pure]
    rw [forIn_eq_foldlM_of]
    intro a b; obtain ⟨k, _, _⟩ := a
    simp only [map_bind]; congr 1; funext r; split <;> simp
  · intro a x b hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    obtain ⟨k, _, _⟩ := x
    dsimp only at hi ⊢
    rw [PyPure.immView_of_fast _ _ hi]
    cases i <;> rfl

/-- At the rule monad, `posOnlyKeysGap` is the `for` loop over the entries that `bindArgsWith`
runs before an unexpected keyword's `TypeError`. -/
theorem posOnlyKeysGap_eq {e : Level} {fr : Bool} (kws : Array (Value × Value × Hash))
    (posOnly : Array String) :
    Proto.posOnlyKeysGap (m := PyM σ e fr) kws posOnly = (do
      for (k', _, _) in kws do
        if let some (.str s') ← PyPure.immView k' then
          if posOnly.contains s'.s then
            PyPure.gap "a keyword that names a positional-only parameter") := by
  unfold Proto.posOnlyKeysGap
  rw [PyPure.segFoldA_eq]
  · rw [forIn_eq_foldlM_of]
    · rfl
    · intro a b; obtain ⟨k, _, _⟩ := a
      simp only [map_bind]; congr 1; funext r
      split
      · split <;> simp_all
      · simp
  · intro a x b hb
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨i, hi, hb⟩ := hb
    obtain ⟨k, _, _⟩ := x
    dsimp only at hi ⊢
    rw [PyPure.immView_of_fast _ _ hi]
    cases i
    case str s' =>
      by_cases hc : posOnly.contains s'.s = true
      · simp only [hc, ↓reduceIte, reduceCtorEq] at hb
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb
        show (if posOnly.contains s'.s = true then _ else pure () : PyM σ e fr PUnit) = _
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl

/-- At the rule monad, `bindArgsWith`' fold over the keyword entries is the `for` loop over
them. -/
theorem bindArgsKeys_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (qualname : String)
    (kws : Array (Value × Value × Hash)) (nPosOnly : Nat) (varKw : Bool) (names : Array String)
    (slots₀ : Array (Option Value)) :
    (fun st => (st.1, st.2.reverse.toArray)) <$>
      PyPure.segFoldA (bindArgsKeyFast (PyM σ e fr) nPosOnly varKw names)
        (bindArgsKeyStep qualname kws nPosOnly varKw names) (slots₀, []) kws.toList = (do
      let fail {α : Type} (msg : String) : PyM σ e fr α :=
        raiseBuiltin "TypeError" s!"{qualname}() {msg}"
      let mut slots := slots₀
      let mut rest : Array (String × Value) := #[]
      for (k, v, _) in kws do
        let s ← match ← PyPure.immView k with
          | some (.str s) => pure s.s
          | some _ => fail "keywords must be strings"
          | none => PyPure.gap "a keyword that is not an exact str"
        match (names.extract nPosOnly names.size).findIdx? (· == s) with
        | some j =>
          if slots[nPosOnly + j]!.isSome then fail s!"got multiple values for argument '{s}'"
          slots := slots.set! (nPosOnly + j) (some v)
        | none =>
          if !varKw then
            for (k', _, _) in kws do
              if let some (.str s') ← PyPure.immView k' then
                if (names.extract 0 nPosOnly).contains s'.s then
                  PyPure.gap "a keyword that names a positional-only parameter"
            fail s!"got an unexpected keyword argument '{s}'"
          rest := rest.push (s, v)
      return (slots, rest)) := by
  rw [PyPure.segFoldA_eq]
  · simp only [Prod.eta, bind_pure]
    rw [forIn_eq_foldlM_rev]
    intro a slots restRev; obtain ⟨k, v, _⟩ := a
    simp only [bindArgsKeyStep, posOnlyKeysGap_eq, map_bind]
    congr 1; funext r
    split <;> simp only [pure_bind, bind_assoc, map_bind]
    all_goals (repeat' (first | (congr 1; funext _) | (split <;> rename_i h <;>
      simp only [h, map_bind, map_pure, reverse_cons_toArray])))
  · intro a x b hb
    obtain ⟨slots, rest⟩ := a; obtain ⟨k, v, _⟩ := x
    unfold bindArgsKeyFast at hb
    split at hb
    · cases hb
    · rename_i ks hks
      unfold bindArgsKeyStep
      dsimp only at hks hb ⊢
      rw [immView_of_keyStr _ _ hks]
      simp only [pure_bind]
      split at hb
      · split at hb
        · cases hb
        · rename_i hs
          cases hb
          simp only [hs, Bool.false_eq_true, ↓reduceIte]
      · split at hb
        · cases hb
        · rename_i hv
          cases hb
          simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- At the rule monad, `keywordsCheck` is the `for` loop over the kwargs dict's entries. -/
theorem keywordsCheck_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (kwargs : Value) :
    Modules.keywordsCheck (m := PyM σ e fr) kwargs = (do
      for (k, _, _) in ← PyReads.dictEntries kwargs do
        match ← PyPure.immView k with
        | some (.str _) => pure ()
        | some _ => raiseBuiltin "TypeError" "keywords must be strings"
        | none => PyPure.gap "a keyword that is not an exact str") := by
  unfold Modules.keywordsCheck
  congr 1; funext es
  rw [PyPure.segFoldA_eq]
  · rw [forIn_eq_foldlM_of]
    · rfl
    · intro a b; obtain ⟨k, _, _⟩ := a
      simp only [Modules.keywordsCheckStep, map_bind]
      congr 1; funext r
      split <;> simp
  · intro a x b hb
    obtain ⟨s, hs⟩ := immView_of_strKeyPass a x b hb
    obtain ⟨k, _, _⟩ := x
    unfold Modules.keywordsCheckStep
    dsimp only at hs ⊢
    rw [hs]; rfl

/-- At the rule monad, `strKeyNames` is the `for` loop over the keyword entries that collects the
keys that are exactly `str`s. -/
theorem strKeyNames_eq {e : Level} {fr : Bool} (kws : Array (Value × Value × Hash)) :
    Modules.strKeyNames (m := PyM σ e fr) kws = (do
      let mut given : Array String := #[]
      for (k', _, _) in kws do
        if let some (.str ks') ← PyPure.immView k' then given := given.push ks'.s
      return given) := by
  unfold Modules.strKeyNames
  rw [PyPure.segFoldA_eq]
  · simp only [bind_pure]
    rw [← Array.forIn_toList]
    refine (forIn_eq_foldlM_map (m := PyM σ e fr) (fun l : List String => l.reverse.toArray) _ _ ?_
      kws.toList []).symm
    intro a c; obtain ⟨k, _, _⟩ := a
    simp only [map_bind]; congr 1; funext r
    split <;> simp only [map_pure, reverse_cons_toArray]
  · intro acc x b hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    obtain ⟨k, _, _⟩ := x
    dsimp only at hs ⊢
    rw [immView_of_keyStr _ _ hs]; rfl

/-- At the rule monad, `bindPyFull`'s fold over the keyword entries is the `for` loop over them. -/
theorem bindPyKeys_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (qualname : String)
    (kwargs : Value) (kws : Array (Value × Value × Hash)) (nPosOnly : Nat) (varKw : Bool)
    (names : Array String) (slots₀ : Array (Option Value)) :
    (fun st => (st.1, st.2.reverse.toArray)) <$>
      PyPure.segFoldA (bindArgsKeyFast (PyM σ e fr) nPosOnly varKw names)
        (Modules.bindPyKeyStep qualname kwargs nPosOnly varKw names) (slots₀, []) kws.toList = (do
      let fail {α : Type} (msg : String) : PyM σ e fr α :=
        raiseBuiltin "TypeError" s!"{qualname}() {msg}"
      let mut slots := slots₀
      let mut rest : Array (String × Value) := #[]
      for (k, v, _) in kws do
        let some (.str ks) ← PyPure.immView k |
          PyPure.modelInvariant "a keyword that keywordsCheck let pass"
        let s := ks.s
        match (names.extract nPosOnly names.size).findIdx? (· == s) with
        | some j =>
          if slots[nPosOnly + j]!.isSome then fail s!"got multiple values for argument '{s}'"
          slots := slots.set! (nPosOnly + j) (some v)
        | none =>
          if !varKw then
            -- `positional_only_passed_as_keyword`: the positional-only parameters, in their
            -- order, that any keyword names.
            let mut given : Array String := #[]
            for (k', _, _) in ← PyReads.dictEntries kwargs do
              if let some (.str ks') ← PyPure.immView k' then given := given.push ks'.s
            let posOnly := (names.extract 0 nPosOnly).filter given.contains
            if !posOnly.isEmpty then
              fail s!"got some positional-only arguments passed as keyword arguments: '{", ".intercalate posOnly.toList}'"
            fail s!"got an unexpected keyword argument '{s}'"
          rest := rest.push (s, v)
      return (slots, rest)) := by
  rw [PyPure.segFoldA_eq]
  · simp only [Prod.eta, bind_pure]
    rw [forIn_eq_foldlM_rev]
    intro a slots restRev; obtain ⟨k, v, _⟩ := a
    simp only [Modules.bindPyKeyStep, map_bind]
    congr 1; funext r
    rcases r with _ | i
    · rfl
    cases i
    case str ks =>
      dsimp only
      rcases (names.extract nPosOnly names.size).findIdx? (· == ks.s) with _ | j
      · cases varKw
        · simp only [Bool.not_false, ↓reduceIte, map_bind, strKeyNames_eq, bind_pure]
          congr 1; funext es; congr 1
          funext given
          split <;> simp only [map_bind, map_pure, reverse_cons_toArray]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_pure, reverse_cons_toArray]
      · by_cases h1 : slots[nPosOnly + j]!.isSome = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, map_bind, map_pure]
    all_goals rfl
  · intro a x b hb
    obtain ⟨slots, rest⟩ := a; obtain ⟨k, v, _⟩ := x
    unfold bindArgsKeyFast at hb
    split at hb
    · cases hb
    · rename_i ks hks
      unfold Modules.bindPyKeyStep
      dsimp only at hks hb ⊢
      rw [immView_of_keyStr _ _ hks]
      simp only [pure_bind]
      split at hb
      · rename_i j hj
        simp only [hj]
        split at hb
        · cases hb
        · rename_i hs
          cases hb
          simp only [hs, Bool.false_eq_true, ↓reduceIte]
      · rename_i hj
        simp only [hj]
        split at hb
        · cases hb
        · rename_i hv
          cases hb
          simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- A fold that keeps `false` once a step gives it, and else runs `p`, is `List.allM p`. -/
private theorem foldlM_and_eq_allM {m : Type → Type 1} [Monad m] [LawfulMonad m] {α : Type}
    (p : α → m Bool) (f : Bool → α → m Bool)
    (hf : ∀ acc x, f acc x = if !acc then pure false else p x) :
    ∀ l : List α, l.foldlM f true = l.allM p := by
  have hfalse : ∀ l : List α, l.foldlM f false = pure false := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.foldlM_cons, hf, Bool.not_false, ↓reduceIte, pure_bind, ih]
  intro l; induction l with
  | nil => rw [List.allM_nil]; rfl
  | cons x l ih =>
    simp only [List.foldlM_cons, List.allM_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext b; cases b
    · exact hfalse l
    · exact ih

/-- At the rule monad, `onlyReverseKeys` is `sorted`'s `allM` over the entries. -/
theorem onlyReverseKeys_eq {e : Level} {fr : Bool} (es : Array (Value × Value × Hash)) :
    Library.onlyReverseKeys (m := PyM σ e fr) es = (es.allM fun (k, _, _) => do
      return (← str? k) == some "reverse") := by
  unfold Library.onlyReverseKeys
  rw [PyPure.segFoldA_eq]
  · rw [← Array.allM_toList]
    refine foldlM_and_eq_allM _ _ (fun acc x => ?_) es.toList
    obtain ⟨k, _, _⟩ := x
    cases acc <;> rfl
  · intro acc x b hb
    obtain ⟨k, _, _⟩ := x
    cases acc
    · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
      subst hb; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hb
      obtain ⟨s, hs, rfl⟩ := hb
      dsimp only at hs ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, str?, immView_of_keyStr _ _ hs,
        pure_bind]
      rfl

/-- At the rule monad, `kwargsStrCheck` is `mergeKwargs`' `for` loop over the entries. -/
theorem kwargsStrCheck_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e]
    (es : Array (Value × Value × Hash)) :
    Library.kwargsStrCheck (m := PyM σ e fr) es = (do
      for (k, _, _) in es do
        if (← Library.strText? k).isNone then raiseBuiltin "TypeError" "keywords must be strings") := by
  unfold Library.kwargsStrCheck
  rw [PyPure.segFoldA_eq]
  · rw [forIn_eq_foldlM_of]
    · rfl
    · intro a b; obtain ⟨k, _, _⟩ := a
      simp only [map_bind]; congr 1; funext r; split <;> simp
  · intro a x b hb
    obtain ⟨s, hs⟩ := immView_of_strKeyPass a x b hb
    obtain ⟨k, _, _⟩ := x
    dsimp only at hs ⊢
    simp only [Library.strText?, str?, hs, pure_bind]
    rfl

/-- At the rule monad, `mergeKwargs` is two `for` loops over the entries: the first checks every
key, in order, and only then the second sets the entries. -/
theorem mergeKwargs_eq {fr : Bool} (self kwargs : Value) :
    Library.mergeKwargs (m := PyM σ .writes fr) self kwargs = (do
      let es ← PyReads.dictEntries kwargs
      for (k, _, _) in es do
        if (← Library.strText? k).isNone then raiseBuiltin "TypeError" "keywords must be strings"
      for (k, v, h) in es do PyWrites.dictSet self k v (some h) (keyEq k)) := by
  unfold Library.mergeKwargs
  congr 1; funext es
  rw [kwargsStrCheck_eq]
  simp only [bind_assoc, pure_bind]

/-- At the rule monad, `enumerateKeywords` is `enumerate.__new__`'s `mapM` over the entries. -/
theorem enumerateKeywords_eq {e : Level} {fr : Bool} (es : Array (Value × Value × Hash)) :
    Library.enumerateKeywords (m := PyM σ e fr) es = (es.toList.mapM fun (k, _, _) => do
      match ← str? k with
      | some s => pure s
      | none => PyPure.gap "a keyword argument of enumerate that is not a str") := by
  unfold Library.enumerateKeywords
  rw [segMapList_eq]
  all_goals try rfl
  · intro x b hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    obtain ⟨k, _, _⟩ := x
    dsimp only at hs ⊢
    simp only [str?, immView_of_keyStr _ _ hs, pure_bind]

/-- At the rule monad, `kwEntries` is the `mapM` over the kwargs dict's entries. -/
theorem kwEntries_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (kw : Value) :
    Builtins.kwEntries (m := PyM σ e fr) kw = (do
      (← PyReads.dictEntries kw).mapM fun (k, v, _) => do
        let some s ← str? k | PyPure.gap "a keyword that is not a str"
        pure (s, v)) := by
  unfold Builtins.kwEntries
  congr 1; funext es
  rw [segMapList_eq, Array.mapM_eq_mapM_toList]
  all_goals try rfl
  intro x b hb
  obtain ⟨s, hs, rfl⟩ := immView_of_strKeyPair x b hb
  obtain ⟨k, v, _⟩ := x
  dsimp only at hs ⊢
  simp only [str?, hs, pure_bind]

/-- At the rule monad, `totalKeywords` is `_TypedDictMeta.__new__`'s `filterMapM` over the keyword
entries. -/
theorem totalKeywords_eq {e : Level} {fr : Bool} (kws : Array (Value × Value × Hash)) :
    Modules.totalKeywords (m := PyM σ e fr) kws = (kws.filterMapM fun (k, v, _) => do
      if (← str? k) == some "total" then pure (some v) else pure none) := by
  unfold Modules.totalKeywords Array.filterMapM
  rw [PyPure.segFoldA_eq, ← Array.foldlM_toList]
  · congr 1; funext acc x; obtain ⟨k, v, _⟩ := x
    simp only [bind_assoc]; congr 1; funext r
    split <;> simp
  · intro acc x b hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    obtain ⟨k, v, _⟩ := x
    dsimp only at hs ⊢
    simp only [str?, immView_of_keyStr _ _ hs, pure_bind, Option.some_beq_some]
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

/-- A `for` loop over an array that stops at the first member that `p` holds of, with `g` of that
member, and goes on past every other member, gives `g` of the member that `find? p` gives. -/
private theorem forIn_eq_find? {m : Type → Type 1} [Monad m] [LawfulMonad m] {α β : Type}
    (p : α → Bool) (g : α → β) (xs : Array α) :
    forIn (m := m) xs ((none : Option β), ()) (fun a _ => if p a = true then
      pure (ForInStep.done (some (g a), ())) else pure (ForInStep.yield (none, ()))) =
      pure ((xs.find? p).map g, ()) := by
  rw [← Array.forIn_toList, ← Array.find?_toList]
  induction xs.toList with
  | nil => simp
  | cons a l ih => by_cases h : p a = true <;> simp [List.forIn_cons, h, ih]

/-- At the rule monad, `argOf`'s search of the kwargs dict's entries with `find?` is the `for` loop
over them that returns the value of the first key that is exactly the `str` `name`. -/
theorem argOf_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (args kwargs : Value) (pos : Int)
    (name : String) (default : Value) :
    Contracts.argOf (m := PyM σ e fr) args kwargs pos name default = (do
      if let some xs ← Contracts.exactTuple? args then
        if 0 ≤ pos then
          if h : pos.toNat < xs.size then return xs[pos.toNat]
      if let some es ← Contracts.strEntries? kwargs then
        for (k, v) in es do
          if k == some name then return v
      return default) := by
  unfold Contracts.argOf
  congr 1; funext t
  simp only [forIn_eq_find?, pure_bind]
  -- Each path that reads the entries searches them for `name`, with `find?` on the left.
  rcases t with _ | xs
  · dsimp only
    congr 1; funext r; rcases r with _ | es
    · rfl
    · dsimp only; cases Array.find? (fun x => x.fst == some name) es <;> rfl
  · dsimp only
    split
    · split
      · rfl
      · congr 1; funext r; rcases r with _ | es
        · rfl
        · dsimp only; cases Array.find? (fun x => x.fst == some name) es <;> rfl
    · congr 1; funext r; rcases r with _ | es
      · rfl
      · dsimp only; cases Array.find? (fun x => x.fst == some name) es <;> rfl

/-- At the rule monad, `strEntries?` is the `mapM` over the dict's entries. -/
theorem strEntries_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (d : Value) :
    Contracts.strEntries? (m := PyM σ e fr) d = (do
      unless ← Contracts.isExactDict d do return none
      let es ← PyReads.dictEntries d
      return some (← es.mapM fun (k, v, _) => return (← Contracts.exactStr? k, v))) := by
  unfold Contracts.strEntries?
  congr 1; funext b
  split
  · congr 1; funext es
    rw [segMapList_eq, Array.mapM_eq_mapM_toList]
    all_goals try rfl
    intro x c hc
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    obtain ⟨k, v, _⟩ := x
    dsimp only at hs ⊢
    simp only [Contracts.exactStr?, immViewAll_of_fast _ _ (immViewFast_of_keyStr _ _ hs),
      pure_bind]
  · rfl

/-! ## Loops of a class statement

`typeNew`'s loop over the items of `__slots__` runs through the record's fold `segFoldA`, whose
fast step answers only for an item that the record knows without a request to be exactly a `str`
on which the loop's full step raises nothing and stops with no gap.  `c3Order` finds a class's
position by the record's search `segFirstFalseIdxA` (`indexOf`), which takes the classes whose
identity it knows without a request with a loop, and numbers the classes of each base's MRO and the
bases by folds whose fast steps answer only when that search does, and, for a base, when it finds
the base.  At the rule monad each is the `for` loop on the right-hand side of its theorem, so it
reads the same values in the same order, and raises or stops with a gap at the same item. -/

/-- `notIdenticalFast` answers only as `notIdenticalAt` does, at the rule monad. -/
private theorem notIdenticalAt_of_fast {e : Level} {fr : Bool} (x : Value) (xs : Array Value)
    (i : Nat) (b : Bool) (h : Builtins.notIdenticalFast (PyM σ e fr) x xs i = some b) :
    Builtins.notIdenticalAt (m := PyM σ e fr) x xs i = pure b := by
  unfold Builtins.notIdenticalFast at h
  unfold Builtins.notIdenticalAt
  cases hy : xs[i]? with
  | none => rw [hy] at h; cases h; rfl
  | some y =>
    rw [hy] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    dsimp only
    rw [PyPure.identicalFast_eq _ _ _ hr]; rfl

/-- From the position `i`, the search of `indexOf` by position, and the `for` loop over the
members of `xs` from `i` with their positions, give the same computation, with fuel above the
positions left: by induction on the fuel. -/
private theorem firstFalseIdx_notIdentical {e : Level} {fr : Bool} (x : Value) (xs : Array Value) :
    ∀ (fuel i : Nat), xs.size - i ≤ fuel →
      Strata.Dyn.firstFalseIdxFrom (Builtins.notIdenticalAt (m := PyM σ e fr) x xs) xs.size fuel i =
        (do
          let r ← forIn ((xs.toList.drop i).zipIdx i) ((none : Option (Option Nat)), ())
            fun (y, j) _ => do
              if (← PyPure.identical x y) == .yes then
                pure (ForInStep.done (some (some j), ()))
              else pure (ForInStep.yield (none, ()))
          match r.1 with
          | some r => pure r
          | none => pure none)
  | 0, i, h => by
    have hd : xs.toList.drop i = [] := List.drop_of_length_le (by simp; omega)
    simp only [Strata.Dyn.firstFalseIdxFrom, hd, List.zipIdx_nil, List.forIn_nil, pure_bind]
  | fuel + 1, i, h => by
    unfold Strata.Dyn.firstFalseIdxFrom
    by_cases hi : i < xs.size
    · have hl : i < xs.toList.length := by simpa using hi
      simp only [hi, ↓reduceIte, List.drop_eq_getElem_cons hl, List.zipIdx_cons, List.forIn_cons,
        Builtins.notIdenticalAt, Array.getElem?_eq_getElem hi, Array.getElem_toList, bind_assoc,
        pure_bind]
      congr 1; funext r
      cases r
      · rfl
      all_goals exact firstFalseIdx_notIdentical x xs fuel (i + 1) (by omega)
    · have hd : xs.toList.drop i = [] := List.drop_of_length_le (by simp; omega)
      simp only [hi, ↓reduceIte, hd, List.zipIdx_nil, List.forIn_nil, pure_bind]

/-- At the rule monad, `indexOf` is the `for` loop over the members of `xs` with their positions. -/
theorem indexOf_eq {e : Level} {fr : Bool} (x : Value) (xs : Array Value) :
    Builtins.indexOf (m := PyM σ e fr) x xs = (do
      for (y, i) in xs.zipIdx do
        if (← PyPure.identical x y) == .yes then return some i
      return none) := by
  unfold Builtins.indexOf
  rw [PyPure.segFirstFalseIdxA_eq _ _ _ (notIdenticalAt_of_fast x xs)]
  unfold Strata.Dyn.firstFalseIdxM
  rw [firstFalseIdx_notIdentical x xs xs.size 0 (by omega), ← Array.forIn_toList,
    Array.toList_zipIdx]
  simp only [List.drop_zero]
  congr 1; funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

/-- From the position `i`, the search by position at the rule monad on `p` gives, with no request,
the answer that the same search in `Option` on `fast` gives, when `fast` answers only as `p` does:
by induction on the fuel. -/
private theorem firstFalseIdx_of_fast {e : Level} {fr : Bool} (fast : Nat → Option Bool)
    (p : Nat → PyM σ e fr Bool) (hp : ∀ i b, fast i = some b → p i = pure b) (n : Nat)
    (r : Option Nat) :
    ∀ (fuel i : Nat), Strata.Dyn.firstFalseIdxFrom fast n fuel i = some r →
      Strata.Dyn.firstFalseIdxFrom p n fuel i = pure r
  | 0, _, h => by cases h; rfl
  | fuel + 1, i, h => by
    unfold Strata.Dyn.firstFalseIdxFrom at h ⊢
    by_cases hi : i < n
    · simp only [hi, ↓reduceIte] at h ⊢
      cases hf : fast i with
      | none => rw [hf] at h; cases h
      | some b =>
        rw [hf] at h
        rw [hp i b hf, pure_bind]
        cases b
        · cases h; rfl
        · exact firstFalseIdx_of_fast fast p hp n r fuel (i + 1) h
    · simp only [hi, ↓reduceIte] at h ⊢
      cases h; rfl

/-- At the rule monad, `indexOf x xs` is the answer that `indexOfFast?` gives, with no request. -/
theorem indexOf_of_fast {e : Level} {fr : Bool} (x : Value) (xs : Array Value) (r : Option Nat)
    (h : Builtins.indexOfFast? (PyM σ e fr) x xs = some r) :
    Builtins.indexOf (m := PyM σ e fr) x xs = pure r := by
  unfold Builtins.indexOf
  rw [PyPure.segFirstFalseIdxA_eq _ _ _ (notIdenticalAt_of_fast x xs)]
  exact firstFalseIdx_of_fast _ _ (notIdenticalAt_of_fast x xs) xs.size r xs.size 0 h

/-- At the rule monad, `c3Order`'s fold over the classes of a base's MRO is the `for` loop that
numbers each class by its position among the classes `classes₀` and those it adds; its search
`indexOf` is a `for` loop by `indexOf_eq`. -/
theorem c3Ids_eq {e : Level} {fr : Bool} (classes₀ mro : Array Value) :
    (fun st => (st.1, st.2.reverse.toArray)) <$>
      PyPure.segFoldA (Builtins.c3IdFast (PyM σ e fr)) Builtins.c3IdStep (classes₀, [])
        mro.toList = (do
      let mut classes := classes₀
      let mut ids : Array Nat := #[]
      for c in mro do
        match ← Builtins.indexOf (m := PyM σ e fr) c classes with
        | some i => ids := ids.push i
        | none =>
          ids := ids.push classes.size
          classes := classes.push c
      return (classes, ids)) := by
  rw [PyPure.segFoldA_eq]
  · simp only [Prod.eta, bind_pure]
    rw [forIn_eq_foldlM_rev]
    intro c classes idsRev
    simp only [Builtins.c3IdStep, map_bind]
    congr 1; funext r
    cases r <;> simp only [map_pure, reverse_cons_toArray]
  · intro st c b hb
    obtain ⟨classes, ids⟩ := st
    unfold Builtins.c3IdFast at hb
    unfold Builtins.c3IdStep
    dsimp only at hb ⊢
    split at hb
    · rename_i i hi
      cases hb
      rw [indexOf_of_fast _ _ _ hi, pure_bind]
    · rename_i hi
      cases hb
      rw [indexOf_of_fast _ _ _ hi, pure_bind]
    · cases hb

/-- At the rule monad, `c3Order`'s fold over the bases is the `for` loop that numbers each base by
its position among `classes`, and stops with a gap at the first base that isn't there; its search
`indexOf` is a `for` loop by `indexOf_eq`. -/
theorem c3BaseIds_eq {e : Level} {fr : Bool} (classes bases : Array Value) :
    (fun r => r.reverse.toArray) <$>
      PyPure.segFoldA (Builtins.c3BaseIdFast (PyM σ e fr) classes)
        (Builtins.c3BaseIdStep classes) [] bases.toList = (do
      let mut baseIds : Array Nat := #[]
      for b in bases do
        let some i ← Builtins.indexOf (m := PyM σ e fr) b classes |
          PyPure.gap "a base outside its own MRO"
        baseIds := baseIds.push i
      return baseIds) := by
  rw [PyPure.segFoldA_eq]
  · simp only [bind_pure]
    rw [← Array.forIn_toList]
    refine (forIn_eq_foldlM_map (m := PyM σ e fr) (fun r : List Nat => r.reverse.toArray) _ _ ?_
      bases.toList []).symm
    intro b idsRev
    simp only [Builtins.c3BaseIdStep, map_bind]
    congr 1; funext r
    cases r
    · rfl
    · simp only [map_pure, reverse_cons_toArray]
  · intro ids b r hb
    unfold Builtins.c3BaseIdFast at hb
    unfold Builtins.c3BaseIdStep
    split at hb
    · rename_i i hi
      cases hb
      rw [indexOf_of_fast _ _ _ hi, pure_bind]
    · cases hb

/-- At the rule monad, the item that `slotNameFast` takes is a `str` that `strArg?` gives, with no
request. -/
private theorem strArg_of_fast {e : Level} {fr : Bool} [Level.AtLeast .reads e] (what : String)
    (x : Value) (s : PyStr) (hx : PyPure.immViewFast? (m := PyM σ e fr) x = some (.str s)) :
    strArg? (m := PyM σ e fr) what x = pure (some s.s) := by
  simp only [strArg?, str?, PyPure.immView_of_fast _ _ hx, pure_bind]

/-- At the rule monad, raising a built-in exception skips what follows. -/
private theorem raiseBuiltin_bind {e : Level} {fr : Bool} [Level.AtLeast .reads e] {α β : Type}
    (cls msg : String) (fields : Array (String × Value)) (f : α → PyM σ e fr β) :
    (raiseBuiltin (m := PyM σ e fr) cls msg fields >>= f) = raiseBuiltin cls msg fields := by
  unfold raiseBuiltin
  split <;> rfl

/-- At the rule monad, `typeNew`'s fold over the items of `__slots__` is the `for` loop that
collects their names in order and whether one is `__dict__`. -/
theorem slotNames_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e] (baseDict : Bool)
    (items : Array Value) :
    (fun st => (st.1.reverse.toArray, st.2)) <$>
      PyPure.segFoldA (Builtins.slotNameFast (PyM σ e fr) baseDict)
        (Builtins.slotNameStep baseDict) ([], false) items.toList = (do
      let mut names : Array String := #[]
      let mut addDict := false
      for x in items do
        let some n ← strArg? (m := PyM σ e fr) "a __slots__ item" x |
          raiseBuiltin "TypeError" s!"__slots__ items must be strings, not '{← typeName x}'"
        match Builtins.asciiIdentifier? n with
        | some true => pure ()
        | some false => raiseBuiltin "TypeError" "__slots__ must be identifiers"
        | none => PyPure.gap "a non-ASCII name in __slots__ is not modelled yet"
        if n == "__dict__" then
          if baseDict || addDict then
            raiseBuiltin "TypeError" "__dict__ slot disallowed: we already got one"
          addDict := true
        if n == "__weakref__" then PyPure.gap "a __weakref__ slot is not modelled yet"
        names := names.push n
      return (names, addDict)) := by
  rw [PyPure.segFoldA_eq]
  · simp only [Prod.eta, bind_pure]
    rw [← Array.forIn_toList]
    refine (forIn_eq_foldlM_map (m := PyM σ e fr)
      (fun c : List String × Bool => (c.1.reverse.toArray, c.2)) _ _ ?_ items.toList ([], false)).symm
    intro x ⟨namesRev, addDict⟩
    simp only [Builtins.slotNameStep, map_bind]
    congr 1; funext r
    rcases r with _ | n
    · -- The `for` loop's step goes on with the loop after this raise, which skips the rest.
      simp only [map_bind]
      exact bind_congr fun _ => by rw [raiseBuiltin_bind, map_eq_pure_bind, raiseBuiltin_bind]
    · dsimp only
      generalize Builtins.asciiIdentifier? n = a
      by_cases h1 : (n == "__dict__") = true <;> by_cases h2 : (baseDict || addDict) = true <;>
        by_cases h3 : (n == "__weakref__") = true <;> rcases a with _ | _ | _ <;>
        simp only [h1, h2, h3, ↓reduceIte, map_bind, map_pure, reverse_cons_toArray,
          Bool.false_eq_true]
  · intro st x b hb
    obtain ⟨namesRev, addDict⟩ := st
    unfold Builtins.slotNameFast at hb
    split at hb
    · rename_i s hs
      unfold Builtins.slotNameStep
      rw [strArg_of_fast _ _ _ hs]
      simp only [pure_bind]
      dsimp only at hb ⊢
      by_cases h1 : (Builtins.asciiIdentifier? s.s != some true || s.s == "__weakref__") = true
      · simp only [h1, ↓reduceIte, reduceCtorEq] at hb
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hb
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h1
        obtain ⟨ha, hw⟩ := h1
        simp only [ha, hw, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (s.s == "__dict__") = true
        · by_cases h3 : (baseDict || addDict) = true
          · simp only [h2, h3, ↓reduceIte, reduceCtorEq] at hb
          · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
            subst hb
            simp only [h2, h3, Bool.false_eq_true, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · cases hb

end

end StrataPython.Dyn.Sem
