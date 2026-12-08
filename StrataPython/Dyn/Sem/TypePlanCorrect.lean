/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly

set_option autoImplicit false

/-!
# A class call's fast path gives the general definitions' trees

A call of a built-in type takes `Proto.typeCallFast`, `Proto.typeCallStepFast` and
`Proto.typeInitStepFast` when the record knows it (`PyCalls.typePlan?`).  The record's law
(`PyCalls.typePlan?_spec`) lets it answer only for a built-in type that `Proto.typeCallPlanned`
admits, with that type's plan (`Proto.newPlanOf`, `Proto.initPlanOf`); the rule monad's records
meet it by `pyTypePlan_eq_some` (Assembly.lean).  The theorems below show that, at every record of
the rule monad whose reads are the rule monad's, each dispatcher is its general definition:

* `typeCallN_eq`: `Proto.typeCallN (n + 1)` is `Proto.typeCallSlow` with the calls one dispatch
  deeper;
* `typeCallStep_eq` and `typeInitStep_eq`: the class call of the step machines is
  `Proto.typeCallStepSlow`, and its `__init__` part `Proto.typeInitStepSlow`.

No other proof uses them: the rules' proofs read the dispatchers themselves.  They guard the plans
instead: a plan that differs from what the general definitions compute makes a proof below, or
`pyTypePlan_eq_some`, fail, and so stops the build.

They come from these results, on a built-in type that `Proto.typeCallPlanned` admits, with that
type's plan:

* `typeCallFast_eq`, `typeCallStepFast_eq` and `typeInitStepFast_eq`: each fast definition is the
  slow one;
* `initPartFast_eq`: `initPartFast` is `initPart`;
* `newEntry_builtinMethod`: every such type finds its `__new__` as a built-in method, the one fact
  about the generated tables that the proofs use.

Private steps of their proofs show that every plan such a record gives is that of a built-in type
that `Proto.typeCallPlanned` admits, that each step before a built-in type's `__new__` makes no
request, and that the lookup along an MRO of built-in types gives `Proto.builtinLookup`'s answer,
by induction on the MRO.

`typePlan?_writes_builtin` and `typePlan?_calls_builtin` show that the rule monad's records answer
for every such type, so that the calls of such a type take the fast path.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects Proto

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ]

section
variable {e : Level} {fr : Bool}

/-- At the rule monad, a loop whose every step on its state `b` gives `b` back with no request
gives `b`. -/
private theorem pym_forIn_yield {α β : Type} (xs : List α) (b : β)
    (f : α → β → PyM σ e fr (ForInStep β)) (h : ∀ x ∈ xs, f x b = pure (.yield b)) :
    forIn xs b f = pure b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

/-- At the rule monad, a loop over the built-in types `cs` whose step on the state `s` and the type
`c` gives `s || c == b` with no request gives `r || cs.contains b` from the state `r`. -/
private theorem pym_forIn_builtins (cs : List Builtin) (b : Builtin) (r : Bool)
    (f : Value → Bool → PyM σ e fr (ForInStep Bool))
    (hf : ∀ c ∈ cs, ∀ s, f (Value.builtin c) s = pure (.yield (s || c == b))) :
    forIn (cs.map Value.builtin) r f = pure (r || cs.contains b) := by
  induction cs generalizing r with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.forIn_cons, hf c List.mem_cons_self, pym_pure_bind]
    show forIn _ _ _ = _
    rw [ih _ fun c' hc' s => hf c' (List.mem_cons_of_mem c hc') s]
    congr 1
    rw [List.contains_cons, BEq.comm, Bool.or_assoc]

/-- `immView` of a built-in constant makes no request. -/
private theorem immView_builtin (b : Builtin) :
    PyPure.immView (m := PyM σ e fr) (Value.builtin b) = pure (some (.builtin b)) := rfl

/-- A built-in constant other than `super` is not the type `super`, without a request. -/
private theorem isSuperClass_builtin (b : Builtin) (hbs : b ≠ .super) :
    isSuperClass (m := PyM σ e fr) (Value.builtin b) = pure false := by
  unfold isSuperClass
  rw [immView_builtin, pym_pure_bind]
  split
  · rename_i hc'
    exfalso; injection hc' with h1; injection h1 with h2; exact hbs h2
  · rfl

/-- `immView` of an `int` whose number depends on the hash seed stops, whatever comes after it. -/
private theorem immView_symHash (src : HashSrc) : ∃ msg, ∀ {β : Type}
    (f : Option (Imm Value) → PyM σ e fr β), (PyPure.immView (Value.symHash src) >>= f) = PyM.gap msg := by
  by_cases h : src.storeAddrFree = true
  · refine ⟨"a hash whose number the model does not know", fun f => ?_⟩
    have hv : PyPure.immView (m := PyM σ e fr) (Value.symHash src) =
        PyM.gap "a hash whose number the model does not know" := by
      apply Subtype.ext
      simp only [PyPure.immView, PyPure.immViewAll, Prim.immView, Value.toImm?, h]
      rfl
    rw [hv]; rfl
  · refine ⟨modelInvariantPrefix ++ "a symbolic int whose source holds an object's address",
      fun f => ?_⟩
    have hv : PyPure.immView (m := PyM σ e fr) (Value.symHash src) =
        PyM.failure "a symbolic int whose source holds an object's address" := by
      apply Subtype.ext
      simp only [PyPure.immView, PyPure.immViewAll, Prim.immView, Value.toImm?, h]
      rfl
    rw [hv]; rfl

/-- `immView` of a loop-invariant marker stops, whatever comes after it. -/
private theorem immView_marker (n : String) : ∃ msg, ∀ {β : Type}
    (f : Option (Imm Value) → PyM σ e fr β), (PyPure.immView (Value.marker n) >>= f) = PyM.gap msg := by
  refine ⟨markerGap, fun f => ?_⟩
  have hv : PyPure.immView (m := PyM σ e fr) (Value.marker n) = PyM.gap markerGap := by
    apply Subtype.ext
    simp only [PyPure.immView, PyPure.immViewAll, Prim.immView]
    rfl
  rw [hv]; rfl

/-- `immView` of a model module's attribute stops, whatever comes after it. -/
private theorem immView_model (mo n : String) (a : ObjId) : ∃ msg, ∀ {β : Type}
    (f : Option (Imm Value) → PyM σ e fr β), (PyPure.immView (Value.model mo n a) >>= f) =
      PyM.gap msg := by
  refine ⟨modelGap mo n, fun f => ?_⟩
  have hv : PyPure.immView (m := PyM σ e fr) (Value.model mo n a) = PyM.gap (modelGap mo n) := by
    apply Subtype.ext
    simp only [PyPure.immView, PyPure.immViewAll, Prim.immView]
    rfl
  rw [hv]; rfl

/-- `withBuiltin` on a built-in constant `b` runs its first arm on `b`. -/
private theorem withBuiltin_builtin {α : Type} (b : Builtin) (f : Builtin → PyM σ e fr α)
    (g : PyM σ e fr α) : withBuiltin (Value.builtin b) f g = f b := rfl

/-- **`withBuiltin v F (G v)` is `G v`** when `F c` is `G` of the built-in constant `c`, and `G`
stops wherever `immView` stops (on an `int` whose number depends on the hash seed, on a
loop-invariant marker and on a model module's attribute): on every other value, `immView` makes no
request and `withBuiltin` runs `G v`. -/
private theorem withBuiltin_eq {α : Type} (v : Value) (F : Builtin → PyM σ e fr α)
    (G : Value → PyM σ e fr α) (hF : ∀ c, F c = G (.builtin c))
    (hS : ∀ w msg, (∀ {β : Type} (f : Option (Imm Value) → PyM σ e fr β),
      (PyPure.immView w >>= f) = PyM.gap msg) → G w = PyM.gap msg) :
    withBuiltin v F (G v) = G v := by
  cases v with
  | builtin c => exact hF c
  | symHash src =>
    obtain ⟨msg, h⟩ := immView_symHash (σ := σ) (e := e) (fr := fr) src
    unfold withBuiltin
    rw [h, hS _ msg h]
  | marker n =>
    obtain ⟨msg, h⟩ := immView_marker (σ := σ) (e := e) (fr := fr) n
    unfold withBuiltin
    rw [h, hS _ msg h]
  | model mo n a =>
    obtain ⟨msg, h⟩ := immView_model (σ := σ) (e := e) (fr := fr) mo n a
    unfold withBuiltin
    rw [h, hS _ msg h]
  | _ => rfl

/-- `Value.builtin c` and `Value.builtin b` are equal by `==` when `c` and `b` are. -/
private theorem beq_builtin (b c : Builtin) : (Value.builtin c == Value.builtin b) = (c == b) := by
  show Value.beq _ _ = _
  rw [Value.beq]

/-- `is` on two built-in constants makes no request, and compares them. -/
private theorem identical_builtin (b c : Builtin) :
    PyPure.identical (m := PyM σ e fr) (Value.builtin c) (Value.builtin b) =
      pure (if c == b then .yes else .no) := by
  show pure (Value.identical _ _) = _
  simp only [Value.identical, Value.isConstant, Bool.and_self, ↓reduceIte, beq_builtin]

/-- The entry `name` of a built-in type's own table makes no request: `entryValue`'s answer. -/
private theorem builtinEntry_eq (t : Builtin) (name : String) :
    builtinEntry (m := PyM σ e fr) t name =
      match t.ownNames.find? (·.1 == name) with
      | none => pure none
      | some (_, k) => exceptOrGap ((entryValue Imm.toValue t name k).map some) := by
  unfold builtinEntry
  cases t.ownNames.find? (·.1 == name) with
  | none => rfl
  | some p =>
    obtain ⟨_, k⟩ := p
    show _ = exceptOrGap (Except.map some (entryValue Imm.toValue t name k))
    dsimp only
    unfold entryValue
    cases k.descr? with
    | some d => rfl
    | none => cases k <;> rfl

variable [Level.AtLeast .reads e]

/-- `type()` of a built-in constant makes no request. -/
private theorem classOf_builtin (b : Builtin) :
    PyReads.classOf (m := PyM σ e fr) (Value.builtin b) = pure (Value.builtin b.typeOf) := rfl

/-- The MRO of a built-in constant makes no request: a type's MRO of built-in types, else
none. -/
private theorem mroOf_builtin (b : Builtin) :
    mroOf (m := PyM σ e fr) (Value.builtin b) =
      pure (if b.info.kind == .type then some (b.info.mro.map Value.builtin) else none) := by
  unfold mroOf
  rw [immView_builtin]
  show (if b.info.kind == .type then _ else _) = _
  split <;> rfl

/-- A built-in constant's own namespace is its table: the lookup makes no request. -/
private theorem lookupOwnK_builtin (t : Builtin) (name : String) (k : Value) :
    lookupOwnK (m := PyM σ e fr) (Value.builtin t) name k = builtinEntry t name := rfl

/-- **The lookup along an MRO of built-in types makes no request**, and gives `builtinLookup`'s
answer: by induction on the MRO. -/
private theorem lookupMroK_builtin (cs : List Builtin) (name : String) (k : Value) :
    lookupMroK (m := PyM σ e fr) (cs.map Value.builtin) name k =
      exceptOrGap (builtinLookup Imm.toValue cs name) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, lookupMroK, lookupOwnK_builtin, builtinEntry_eq]
    unfold builtinLookup firstOwnEntry
    cases c.ownNames.find? (·.1 == name) with
    | none => exact ih
    | some p =>
      obtain ⟨_, kd⟩ := p
      dsimp only
      unfold entryValue
      cases kd.descr? with
      | some d => rfl
      | none => cases kd <;> rfl

/-- `_PyType_Lookup` on a built-in constant makes no request: `builtinLookup` along a type's MRO,
else the gap of a lookup on a value that is not a class. -/
private theorem lookupType_builtin (t : Builtin) (name : String) :
    lookupType (m := PyM σ e fr) (Value.builtin t) name =
      if t.info.kind == .type then exceptOrGap (builtinLookup Imm.toValue t.info.mro.toList name)
      else PyM.gap "a lookup on a type that is not a class" := by
  unfold lookupType
  rw [mroOf_builtin]
  split
  · rw [pym_pure_bind]
    show lookupMroK _ _ _ = _
    rw [Array.toList_map, lookupMroK_builtin]
  · rfl

/-- No class along a built-in constant's MRO is a C type that a piece makes. -/
private theorem cTypeAlong_builtin (b : Builtin) :
    cTypeAlong (m := PyM σ e fr) (Value.builtin b) = pure none := by
  unfold cTypeAlong
  rw [mroOf_builtin]
  split
  · simp only [pym_pure_bind, ← Array.forIn_toList, Array.toList_map]
    rw [pym_forIn_yield]
    · rfl
    · intro x hx
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      rfl
  · rfl

/-- The check of a C type's `object.__new__` makes no request on a built-in constant, and
passes. -/
private theorem cTypeNewGap_builtin (b : Builtin) :
    cTypeNewGap (m := PyM σ e fr) (Value.builtin b) = pure () := by
  unfold cTypeNewGap
  rw [cTypeAlong_builtin]
  rfl

/-- A built-in type whose type is `type` has no metaclass `__call__` of its own: no request. -/
private theorem metaCall?_builtin (b : Builtin) (ht : b.typeOf = .type) :
    metaCall? (m := PyM σ e fr) (Value.builtin b) = pure none := by
  unfold metaCall? classIs
  rw [classOf_builtin, ht]
  rfl

/-- `type`'s `__getattribute__` is its own slot wrapper. -/
private theorem type_getattribute :
    builtinLookup Imm.toValue Builtin.type.info.mro.toList "__getattribute__" =
      .ok (some (Value.descr .type "__getattribute__" .slotWrapper)) := by
  have h : firstOwnEntry Builtin.type.info.mro.toList "__getattribute__" =
      some (.type, .slotWrapper) := by decide
  unfold builtinLookup
  rw [h]
  rfl

/-- The check of a metaclass `__getattribute__` makes no request on a built-in type whose type is
`type`, and passes. -/
private theorem metaGetattributeCheck_builtin (b : Builtin) (ht : b.typeOf = .type) :
    metaGetattributeCheck (m := PyM σ e fr) (Value.builtin b) = pure () := by
  unfold metaGetattributeCheck
  rw [classOf_builtin, ht, pym_pure_bind, lookupType_builtin]
  have hk : (Builtin.type.info.kind == .type) = true := by decide
  rw [ite_eq_left hk, type_getattribute]
  rfl

/-- `tpNewFor` of a built-in type and the `__new__` of the built-in type `u` makes no request:
`u`'s `tp_new` bound to `u`, when it is the class's own. -/
private theorem tpNewFor_builtin (b u : Builtin) :
    tpNewFor (m := PyM σ e fr) (Value.builtin b) (Value.bound (.builtin u) u "__new__" .method) =
      if (b == u || (b.newId.isSome && b.newId == u.newId)) = true then
        pure (some (.builtin (Value.builtin u) u)) else pure none := by
  unfold tpNewFor
  rfl

end

/-- **Every type that `typeCallPlanned` admits finds its `__new__` as a built-in method**, the
first along its MRO: by evaluation over every built-in constant. -/
theorem newEntry_builtinMethod (b : Builtin) (h : typeCallPlanned b = true) :
    ∃ u, firstOwnEntry b.info.mro.toList "__new__" = some (u, .builtinMethod) := by
  have all : ∀ b : Builtin, (!typeCallPlanned b ||
      (firstOwnEntry b.info.mro.toList "__new__").any (·.2 == .builtinMethod)) = true := by
    intro b; cases b <;> decide
  have hb := all b
  rw [h, Bool.not_true, Bool.false_or, Option.any_eq_true] at hb
  obtain ⟨⟨u, k⟩, hu, hk⟩ := hb
  exact ⟨u, by rw [hu, show k = .builtinMethod from by simpa using hk]⟩

section
variable {e : Level} {fr : Bool} [Level.AtLeast .reads e]

/-- `initFromLookup` on a built-in class makes no request before `run`: it runs what `initPlanOf`
gives for that class. -/
private theorem initFromLookup_builtin {R : Type} (run : Value → Value → PyM σ e fr R) (done : R)
    (obj : Value) (c : Builtin) :
    initFromLookup run done obj (.builtin c) =
      runInitPlan run done obj (initPlanOf Imm.toValue c) := by
  unfold initFromLookup initPlanOf
  rw [lookupType_builtin]
  by_cases hk : (c.info.kind == .type) = true
  · rw [ite_eq_left hk, ite_eq_left hk]
    cases builtinLookup Imm.toValue c.info.mro.toList "__init__" with
    | error msg => rfl
    | ok r => cases r <;> rfl
  · rw [ite_eq_right hk, ite_eq_right hk]
    rfl

/-- **`initPartFast` with `initPlanOf` is `initPart`** at the rule monad, for a callee that is a
built-in type: after each read of the new object's class that gives a built-in type, the pure
work that `initPartFast` takes from its plan and the class's MRO is what `initPart` computes, and
after any other read both run `initPart`'s code. -/
theorem initPartFast_eq {R : Type} (run : Value → Value → PyM σ e fr R) (done : R) (b : Builtin)
    (obj : Value) :
    initPartFast (initPlanOf Imm.toValue) run done (.builtin b) obj =
      initPart run done (.builtin b) obj := by
  unfold initPartFast initPart
  rw [withBuiltin_builtin]
  congr 1; funext k₁
  apply withBuiltin_eq (G := initFromClass run done (.builtin b) obj)
  · intro c
    unfold initFromClass
    rw [mroOf_builtin]
    by_cases hk : (c.info.kind == .type) = true
    · simp only [hk, ↓reduceIte, pym_pure_bind, Bool.true_and]
      rw [← Array.forIn_toList, Array.toList_map, pym_forIn_builtins (b := b)]
      · simp only [pym_pure_bind, Bool.false_or, Array.contains_toList]
        split
        · rfl
        · congr 1; funext k₂
          apply withBuiltin_eq (G := initFromLookup run done obj)
          · intro c₂
            rw [initFromLookup_builtin]
          · intro v msg h
            unfold initFromLookup lookupType mroOf
            rw [pym_bind_assoc, pym_bind_assoc, h]
      · intro c' _ s
        rw [identical_builtin, pym_pure_bind]
        cases c' == b <;> cases s <;> rfl
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, pym_pure_bind, Bool.false_and]
      rfl
  · intro v msg h
    unfold initFromClass mroOf
    rw [pym_bind_assoc, h]

/-- The facts of `typeCallPlanned b`: `b` is a type, its type is `type`, and it is neither `type`
nor `super`. -/
private theorem typeCallPlanned_iff (b : Builtin) :
    typeCallPlanned b = true ↔
      b.info.kind = .type ∧ b.typeOf = .type ∧ b ≠ .type ∧ b ≠ .super := by
  unfold typeCallPlanned
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc]

/-- `newPlanOf` of a type that `typeCallPlanned` admits, from the built-in type `u` whose `__new__`
its MRO gives first, and the lookup of that `__new__` along the MRO. -/
private theorem newPlanOf_of_entry (b u : Builtin)
    (hu : firstOwnEntry b.info.mro.toList "__new__" = some (u, .builtinMethod)) :
    builtinLookup Imm.toValue b.info.mro.toList "__new__" =
        .ok (some (Value.bound (.builtin u) u "__new__" .method)) ∧
      newPlanOf b = if (b == u || (b.newId.isSome && b.newId == u.newId)) = true then
        .builtin u else .gap tpNewMismatchGap := by
  refine ⟨?_, ?_⟩
  · unfold builtinLookup; rw [hu]; rfl
  · unfold newPlanOf; rw [hu]

/-- **`typeCallFast` with the plan of a built-in type that `typeCallPlanned` admits is
`typeCallSlow`**, at the rule monad and every record whose reads are the rule monad's: every step
of `typeCallSlow` before `__new__` makes no request on such a type, `metaCall?` gives none, and the
`__new__` that its MRO gives is a built-in method, whose `tp_new` is the plan's or the plan's gap;
the `__init__` part makes the same reads and uses the plan only on a built-in result. -/
theorem typeCallFast_eq (inst : PyCalls (PyM σ e fr) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ e fr) Value))
    (b : Builtin) (h : typeCallPlanned b = true) (call : Value → Value → Value → PyM σ e fr Value)
    (descrGet : Value → Option Value → Value → PyM σ e fr Value) (viaMeta : Bool)
    (args kwargs : Value) :
    @typeCallFast _ _ inst (newPlanOf b, initPlanOf Imm.toValue) call descrGet (.builtin b) args
        kwargs =
      @typeCallSlow _ _ inst call descrGet viaMeta (.builtin b) args kwargs := by
  rcases inst with @⟨R, cf, cb, tp, tps⟩
  subst hR
  obtain ⟨hk, ht, hbt, hbs⟩ := (typeCallPlanned_iff b).mp h
  obtain ⟨u, hu⟩ := newEntry_builtinMethod b h
  obtain ⟨hlook, hplan⟩ := newPlanOf_of_entry b u hu
  unfold typeCallSlow typeCallFast
  rw [cTypeNewGap_builtin, pym_pure_bind, classOf_builtin, pym_pure_bind]
  congr 1
  rw [ht]
  cases viaMeta <;> (try rw [metaCall?_builtin _ ht]) <;>
    dsimp only [↓reduceIte, Bool.false_eq_true, pym_pure_bind] <;>
    (congr 1; funext x) <;>
    rcases x with _ | i <;> (try rfl) <;> cases i <;> (try rfl) <;>
    dsimp only [immView_builtin, pym_pure_bind] <;>
    rw [hplan]
  all_goals
    by_cases hc : (b == u || (b.newId.isSome && b.newId == u.newId)) = true
    · rw [ite_eq_left hc]
      dsimp only
      split
      · rename_i hc'
        exfalso; injection hc' with h1; injection h1 with h2; exact hbt h2
      · rw [isSuperClass_builtin _ hbs, pym_pure_bind, Bool.and_false,
          ite_eq_right Bool.false_ne_true, lookupType_builtin, hk,
          ite_eq_left (c := (BuiltinKind.type == BuiltinKind.type) = true) rfl, hlook]
        dsimp only [exceptOrGap, pym_pure_bind]
        rw [metaGetattributeCheck_builtin _ ht, pym_pure_bind, tpNewFor_builtin, ite_eq_left hc]
        dsimp only [pym_pure_bind]
        congr 1; funext a; congr 1; funext obj
        exact initPartFast_eq _ _ b obj
    · rw [ite_eq_right hc]
      dsimp only
      split
      · rename_i hc'
        exfalso; injection hc' with h1; injection h1 with h2; exact hbt h2
      · rw [isSuperClass_builtin _ hbs, pym_pure_bind, Bool.and_false,
          ite_eq_right Bool.false_ne_true, lookupType_builtin, hk,
          ite_eq_left (c := (BuiltinKind.type == BuiltinKind.type) = true) rfl, hlook]
        dsimp only [exceptOrGap, pym_pure_bind]
        rw [metaGetattributeCheck_builtin _ ht, pym_pure_bind, tpNewFor_builtin, ite_eq_right hc]
        rfl

end

/-! ### The record's plans -/

/-- **The record at `PyM σ .writes fr` knows the call of every type that `typeCallPlanned`
admits**, with that type's plan. -/
theorem typePlan?_writes_builtin {fr : Bool} (b : Builtin) (h : typeCallPlanned b = true) :
    PyCalls.typePlan? (m := PyM σ .writes fr) (.builtin b) =
      some (newPlanOf b, initPlanOf Imm.toValue) :=
  pyTypePlan_builtin b h

/-- **The record at `PyM σ .calls fr` knows the call of every type that `typeCallPlanned`
admits**, with that type's plan. -/
theorem typePlan?_calls_builtin {fr : Bool} (b : Builtin) (h : typeCallPlanned b = true) :
    PyCalls.typePlan? (m := PyM σ .calls fr) (.builtin b) =
      some (newPlanOf b, initPlanOf Imm.toValue) :=
  pyTypePlan_builtin b h

/-! ### The dispatchers are the general definitions

Each theorem below holds at every record of the rule monad whose reads are the rule monad's own
(`hR`): by its law (`PyCalls.typePlan?_spec`), such a record answers only with the plan of a
built-in type that `typeCallPlanned` admits (`typePlan?_some`), on which the fast definition is the
slow one. -/

/-- **A plan that a record of the rule monad gives is that of a built-in type that `typeCallPlanned`
admits**, with the rule monad's values, when the record's reads are the rule monad's: its law. -/
private theorem typePlan?_some {e : Level} {fr : Bool} [Level.AtLeast .reads e]
    (inst : PyCalls (PyM σ e fr) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ e fr) Value)) :
    PlanLaw Imm.toValue inst.typePlan? := by
  intro v p hp
  obtain ⟨b, hv, hb, hp'⟩ := inst.typePlan?_spec v p hp
  rcases inst with @⟨R, cf, cb, tp, tps⟩
  subst hR
  exact ⟨b, hv, hb, hp'⟩

section
variable {S : Type} [HasLoopPart S (OpsLoopState Value)]

/-- **`typeInitStepFast` with `initPlanOf` is `typeInitStepSlow`**, at every record of the rule
monad whose reads are the rule monad's, for a callee that is a built-in type: both run the
`__init__` part of the call, the first with the lookups on built-in types taken from `initPlanOf`
and the second with lookups in the MRO of the new object's class, and the two parts are equal. -/
theorem typeInitStepFast_eq (inst : PyWrites (PyM σ .writes true) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ .writes true) Value))
    [PyMachines (PyM σ .writes true) Value S] (b : Builtin) (obj args kwargs : Value) :
    @typeInitStepFast _ _ S inst _ _ (initPlanOf Imm.toValue) (.builtin b) obj args kwargs =
      @typeInitStepSlow _ _ S inst _ _ (.builtin b) obj args kwargs := by
  unfold typeInitStepFast typeInitStepSlow
  rw [hR]
  exact initPartFast_eq _ _ b obj

/-- **The `__init__` part of the step machines' class call is `typeInitStepSlow`**, at every record
of the rule monad whose reads are the rule monad's: the record's plan, when it answers, is
`initPlanOf` of a built-in type. -/
theorem typeInitStep_eq (inst : PyWrites (PyM σ .writes true) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ .writes true) Value))
    [PyMachines (PyM σ .writes true) Value S] (cls obj args kwargs : Value) :
    @typeInitStep _ _ S inst _ _ cls obj args kwargs =
      @typeInitStepSlow _ _ S inst _ _ cls obj args kwargs := by
  unfold typeInitStep
  cases hp : inst.typePlan? cls with
  | none => rfl
  | some p =>
    obtain ⟨b, rfl, _, rfl⟩ := typePlan?_some inst.toPyCalls hR cls p hp
    exact typeInitStepFast_eq inst hR b obj args kwargs

/-- **`typeCallStepFast` with the plan of a built-in type that `typeCallPlanned` admits is
`typeCallStepSlow`**, at every record of the rule monad whose reads are the rule monad's, as
`typeCallFast_eq`: the steps before `__new__` make no request, the type is not `type` and has no
metaclass `__call__`, and the `__init__` part that `typeCallStepSlow` dispatches is
`typeInitStepSlow` (`typeInitStep_eq`), as the plan's is (`typeInitStepFast_eq`). -/
theorem typeCallStepFast_eq (inst : PyWrites (PyM σ .writes true) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ .writes true) Value))
    [PyMachines (PyM σ .writes true) Value S] (b : Builtin) (h : typeCallPlanned b = true)
    (args kwargs : Value) :
    @typeCallStepFast _ _ S inst _ _ (newPlanOf b, initPlanOf Imm.toValue) (.builtin b) args
        kwargs =
      @typeCallStepSlow _ _ S inst _ _ (.builtin b) args kwargs := by
  obtain ⟨hk, ht, hbt, hbs⟩ := (typeCallPlanned_iff b).mp h
  obtain ⟨u, hu⟩ := newEntry_builtinMethod b h
  obtain ⟨hlook, hplan⟩ := newPlanOf_of_entry b u hu
  unfold typeCallStepSlow typeCallStepFast
  simp only [typeInitStep_eq inst hR, typeInitStepFast_eq inst hR]
  rw [hR]
  rw [cTypeNewGap_builtin, pym_pure_bind, immView_builtin, pym_pure_bind, metaCall?_builtin _ ht]
  dsimp only [pym_pure_bind]
  rw [hplan]
  by_cases hc : (b == u || (b.newId.isSome && b.newId == u.newId)) = true
  · rw [ite_eq_left hc]
    dsimp only
    split
    · rename_i hc'
      exfalso; injection hc' with h1; injection h1 with h2; exact hbt h2
    · rename_i hc'
      exfalso; injection hc' with h1; injection h1 with h2; exact hbs h2
    · rw [Option.isSome_none, ite_eq_right Bool.false_ne_true]
      congr 1
      rw [lookupType_builtin, hk,
        ite_eq_left (c := (BuiltinKind.type == BuiltinKind.type) = true) rfl, hlook]
      dsimp only [exceptOrGap, pym_pure_bind]
      rw [metaGetattributeCheck_builtin _ ht, pym_pure_bind, tpNewFor_builtin, ite_eq_left hc]
      rfl
  · rw [ite_eq_right hc]
    dsimp only
    split
    · rename_i hc'
      exfalso; injection hc' with h1; injection h1 with h2; exact hbt h2
    · rename_i hc'
      exfalso; injection hc' with h1; injection h1 with h2; exact hbs h2
    · rw [Option.isSome_none, ite_eq_right Bool.false_ne_true]
      congr 1
      rw [lookupType_builtin, hk,
        ite_eq_left (c := (BuiltinKind.type == BuiltinKind.type) = true) rfl, hlook]
      dsimp only [exceptOrGap, pym_pure_bind]
      rw [metaGetattributeCheck_builtin _ ht, pym_pure_bind, tpNewFor_builtin, ite_eq_right hc]
      rfl

/-- **The step machines' class call is `typeCallStepSlow`**, at every record of the rule monad
whose reads are the rule monad's: the record's plan, when it answers, is that of a built-in type
that `typeCallPlanned` admits. -/
theorem typeCallStep_eq (inst : PyWrites (PyM σ .writes true) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ .writes true) Value))
    [PyMachines (PyM σ .writes true) Value S] (cls args kwargs : Value) :
    @typeCallStep _ _ S inst _ _ cls args kwargs =
      @typeCallStepSlow _ _ S inst _ _ cls args kwargs := by
  unfold typeCallStep
  cases hp : inst.typePlan? cls with
  | none => rfl
  | some p =>
    obtain ⟨b, rfl, hb, rfl⟩ := typePlan?_some inst.toPyCalls hR cls p hp
    exact typeCallStepFast_eq inst hR b hb args kwargs

end

/-- **A class call is `typeCallSlow`** with the calls one dispatch deeper, at every record of the
rule monad whose reads are the rule monad's: the record's plan, when it answers, is that of a
built-in type that `typeCallPlanned` admits, on which `typeCallFast` is `typeCallSlow`
(`typeCallFast_eq`). -/
theorem typeCallN_eq {e : Level} {fr : Bool} [Level.AtLeast .reads e]
    (inst : PyCalls (PyM σ e fr) Value)
    (hR : inst.toPyReads = (inferInstance : PyReads (PyM σ e fr) Value)) (n : Nat) (viaMeta : Bool)
    (cls args kwargs : Value) :
    @typeCallN _ _ inst (n + 1) viaMeta cls args kwargs =
      @typeCallSlow _ _ inst (@callN _ _ inst n) (@descrGetN _ _ inst n) viaMeta cls args
        kwargs := by
  rw [typeCallN]
  cases hp : inst.typePlan? cls with
  | none => rfl
  | some p =>
    obtain ⟨b, rfl, hb, rfl⟩ := typePlan?_some inst hR cls p hp
    exact typeCallFast_eq inst hR b hb _ _ viaMeta args kwargs

end

end StrataPython.Dyn.Sem
