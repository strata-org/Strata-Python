/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.RuleOK
public import StrataDyn.Exec.EffectsProps

set_option autoImplicit false

/-!
# Properties of `RuleOK`

Key theorems: `runRule_ok`, `runTotal_ok`, `runRuleFree_ok`, `runTotalFree_ok`,
`runRuleIf_ok`, `runLoop_ok` and `runLoopFree_ok`, which give `RuleOK` for every rule that runs a
`PyM` computation, each activation of a looping rule from its own start; `RuleOK.lift`, which
lifts `RuleOK` to a higher effect; `treeOK_handle` and `handlesOK_toArray`, which prove a rule's
handles when each is a `regionHandle` of a region whose parameters hold no ref;
`ImplOK.within`, which gives `ImplWithin` from `ImplOK`, at the spec `pySpec`, which has the laws
(`pySpec_laws`); and `AnyStart.bind` and its siblings, which give `AnyStart .writes` of a tree
from its parts.

The definitions are in `RuleOK.lean`: `RuleOK`, with `StartWithin` and `AnyStart`, `ImplOK`,
`ImplWithin` and `pySpec`.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects

@[expose] public section

section
variable {σ : Type} [Store σ] [Decode σ] {rs : List (List Ty × Ty)} {ps : List (List Ty)}
  {S R : Type}

variable {V : Spec Typing (BEff σ rs) (Out (Dec σ) ps S)}

/-- A result, as a continuation, when `Q` holds of every result. -/
private theorem contOK_ret {e : Level} {α : Type} (s : Start) {Q : Typing → α → Prop}
    (hQ : ∀ g a, Q g a) (a : α) :
    ContOK V s e Q (fun _ _ => True) (.ret a) :=
  ⟨fun g => Spec.sat_ret.mpr (hQ g a), fun _ => trivial⟩

/-- A jump, as a continuation, when `V` allows every exit. -/
private theorem contOK_jump {e : Level} {α : Type} (s : Start) {Q : Typing → α → Prop}
    (hX : ∀ g x, V.Exit g x) (x : Out (Dec σ) ps S) :
    ContOK V s e Q (fun _ _ => True) (.stop (.jump x)) :=
  ⟨fun g => Spec.sat_jump.mpr (hX g x), fun _ => trivial⟩

/-- A gap, as a continuation. -/
private theorem contOK_gap {e : Level} {α : Type} (s : Start) {Q : Typing → α → Prop}
    (msg : String) :
    ContOK (rs := rs) (ps := ps) (S := S) V s e Q (fun _ _ => True) (semanticGap msg) :=
  ⟨fun _ => Spec.sat_fault, fun _ => trivial⟩

/-- The handles of a rule without regions. -/
theorem handlesOK_nil (s : Start) :
    HandlesOK (rs := rs) (ps := ps) (S := S) V s #[] := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Handles given as a list are proved when each of them is. -/
theorem handlesOK_toArray (s : Start) (l : List (Array Value → BTree σ rs ps S (Except Value Value)))
    (h : ∀ x ∈ l, ∀ args e, TreeOK V s e (x args)) : HandlesOK V s l.toArray :=
  fun i hi args e => by
    simp only [List.getElem_toArray]
    exact h _ (List.getElem_mem _) args e

/-- **A region of the operation whose parameters hold no ref is a proved handle**, under the
laws: its request is a region request, which the laws' `region` allows, and a region request is
within every level; values that the handle doesn't take are a fault. -/
theorem treeOK_handle {tg : Tags σ} (hc : PyCertLaws rs tg V) {ts : List Type} {α : Type}
    (r : Region (BEff σ rs) ts (Except Value α)) (inp : Array Value → Option (Payload ts))
    (out : α → Value)
    (hr : ∀ a, ∃ slot args, r.req a = .region slot args ∧ ∀ t ∈ (rs.get slot).1, t ∈ tg.noRef)
    (s : Start) (args : Array Value) (e : Level) :
    TreeOK V s e (regionHandle (E := Out (Dec σ) ps S) r inp out args) := by
  simp only [regionHandle]
  cases inp args with
  | none => exact ContOK.fault _
  | some p => ?_
  obtain ⟨slot, a, heq, hfree⟩ := hr p
  obtain ⟨req, ans⟩ := r
  dsimp only at heq ⊢
  generalize ans p = k
  revert k
  rw [heq]
  intro k
  exact ⟨fun g => Spec.sat_vis.mpr ⟨hc.region g slot a hfree, fun _ _ _ _ => Spec.sat_ret.mpr trivial⟩,
    fun _ _ => trivial⟩

/-- A rule that reads the start of the store and runs `k` from it satisfies `V` from every
typing, and is within `e` from the world at its start. -/
private theorem ruleOK_start {e : Level} {Q : Typing → R → Prop}
    (k : Start → BTree σ rs ps S R) (hk : ∀ s, ContOK V s e Q (fun _ _ => True) (k s)) :
    RuleOK V Q e (do let st ← getThe (ObjStore σ); k (startOf st)) := by
  refine ⟨fun g => Spec.sat_update.mpr fun w hw => ⟨hw, (hk _).1 g⟩,
    .inl ⟨_, rfl, fun _ w₁ w₂ h => ?_, fun w N => (hk _).2 N⟩⟩
  dsimp only [bind, Sem.bind]
  have hs : startOf (HasPart.get w₁ : ObjStore σ) = startOf (HasPart.get w₂ : ObjStore σ) := by
    simp only [startOf]; exact congrArg _ h.1
  rw [hs]

/-- **A rule that runs a `PyM` computation satisfies `V` and is within its effect**, for every `V`
with the laws that allows every exit, and every `Q` that holds of every result. -/
theorem runRule_ok {e : Level} {fr : Bool} {α : Type} (m : PyM σ e fr α) (tg : Tags σ)
    (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hX : ∀ g x, V.Exit g x) (err : Target (Out (Dec σ) ps S) [Value])
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runRule σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e α fr err hs m) :=
  ruleOK_start _ fun s => m.2.1 rs ps S tg V hc s hs (hh s) e (Nat.le_refl _) Q _
    pure (jump err) (contOK_ret s hQ) (fun _ => contOK_jump s hX _)

/-- **A rule of an operation that can't raise, that runs a `PyM` computation, satisfies `V` and
is within its effect**, for every `V` with the laws, and every `Q` that holds of every result. -/
theorem runTotal_ok {e : Level} {fr : Bool} {α : Type} (op : String) (m : PyM σ e fr α)
    (tg : Tags σ) (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runTotal σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e α fr op hs m) :=
  ruleOK_start _ fun s => m.2.1 rs ps S tg V hc s hs (hh s) e (Nat.le_refl _) Q _
    pure (fun _ => semanticGap s!"an exception in an operation that can't raise: {op}")
    (contOK_ret s hQ) (fun _ => contOK_gap s _)

/-- A rule whose computation needs no start, from every start: what `StartFree` gives. -/
private theorem ruleOK_free {e : Level} {α : Type} {Q : Typing → R → Prop} (m : PyM σ e true α)
    (tg : Tags σ) (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (k : α → BTree σ rs ps S R) (ke : Value → BTree σ rs ps S R)
    (hm : ∀ s, ContOK V s e Q (fun _ _ => True)
      (@m.1 (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) hs s _ k ke)) :
    RuleOK V Q e (@m.1 (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) hs ⟨0⟩ _ k ke) := by
  refine ⟨(hm ⟨0⟩).1, .inr fun s N => ?_⟩
  have h2 : StartFree @m.1 := m.2.2 rfl
  unfold StartFree at h2
  rw [@h2 (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) hs ⟨0⟩ s _ k ke]
  exact (hm s).2 N

/-- **A rule that runs a `PyM` computation that needs no start satisfies `V` and is within its
effect from every start**, under the hypotheses of `runRule_ok`. -/
theorem runRuleFree_ok {e : Level} {α : Type} (m : PyM σ e true α) (tg : Tags σ)
    (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hX : ∀ g x, V.Exit g x) (err : Target (Out (Dec σ) ps S) [Value])
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runRuleFree σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e α err hs m) :=
  ruleOK_free m tg hs _ _ fun s => m.2.1 rs ps S tg V hc s hs (hh s) e (Nat.le_refl _)
    Q _ pure (jump err) (contOK_ret s hQ) (fun _ => contOK_jump s hX _)

/-- **A rule of an operation that can't raise, that runs a `PyM` computation that needs no
start, satisfies `V` and is within its effect from every start**, under the hypotheses of
`runTotal_ok`. -/
theorem runTotalFree_ok {e : Level} {α : Type} (op : String) (m : PyM σ e true α)
    (tg : Tags σ) (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runTotalFree σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e α op hs m) :=
  ruleOK_free m tg hs _ _ fun s => m.2.1 rs ps S tg V hc s hs (hh s) e (Nat.le_refl _)
    Q _ pure (fun _ => semanticGap s!"an exception in an operation that can't raise: {op}")
    (contOK_ret s hQ) (fun _ => contOK_gap s _)

/-- **A rule that runs one of two `PyM` computations, chosen by a condition on its operands,
satisfies `V` and is within its effect**, as `runRule_ok` and `runRuleFree_ok` give for each. -/
theorem runRuleIf_ok {e : Level} {α : Type} (cond : Bool) (m : PyM σ e false α)
    (mFree : PyM σ e true α) (tg : Tags σ) (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop)
    (hQ : ∀ g a, Q g a) (hX : ∀ g x, V.Exit g x) (err : Target (Out (Dec σ) ps S) [Value])
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runRuleIf σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e α cond err hs m mFree) := by
  unfold runRuleIf
  split
  · exact runRule_ok m tg hc Q hQ hX err hs hh
  · exact runRuleFree_ok mFree tg hc Q hQ hX err hs hh

/-- The continuation of a looping rule is `ContOK` on every step, when `Q` holds of every result
and `V` allows every exit. -/
private theorem contOK_loop {e : Level} {α : Type} (s : Start) {Q : Typing → α → Prop}
    (hQ : ∀ g a, Q g a) (hX : ∀ g x, V.Exit g x) (again : Again (Out (Dec σ) ps S) S)
    (r : LoopStep S α) :
    ContOK V s e Q (fun _ _ => True)
      (loopCont (ε := BEff σ rs) (E := Out (Dec σ) ps S) (α := α) again r) := by
  cases r with
  | done a => exact contOK_ret s hQ a
  | more x => exact contOK_jump s hX _

/-- **One activation of a looping rule that runs a `PyM` computation satisfies `V` and is within
its effect**, from the world at that activation's start, whatever state the activation before it
saved, under the hypotheses of `runRule_ok`. -/
theorem runLoop_ok {e : Level} {fr : Bool} {α : Type} (m : Option S → PyM σ e fr (LoopStep S α))
    (tg : Tags σ) (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hX : ∀ g x, V.Exit g x) (err : Target (Out (Dec σ) ps S) [Value])
    (again : Again (Out (Dec σ) ps S) S) (o : Option S)
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runLoop σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e S α fr err again o hs m) :=
  ruleOK_start _ fun s => (m o).2.1 rs ps S tg V hc s hs (hh s) e (Nat.le_refl _) Q _
    (loopCont again) (jump err) (contOK_loop s hQ hX again) (fun _ => contOK_jump s hX _)

/-- **One activation of a looping rule whose computation needs no start satisfies `V` and is
within its effect from every start**, whatever state the activation before it saved, under the
hypotheses of `runLoop_ok`. -/
theorem runLoopFree_ok {e : Level} {α : Type} (m : Option S → PyM σ e true (LoopStep S α))
    (tg : Tags σ) (hc : PyCertLaws rs tg V) (Q : Typing → α → Prop) (hQ : ∀ g a, Q g a)
    (hX : ∀ g x, V.Exit g x) (err : Target (Out (Dec σ) ps S) [Value])
    (again : Again (Out (Dec σ) ps S) S) (o : Option S)
    (hs : @Handles (BEff σ rs) (Out (Dec σ) ps S)) (hh : ∀ s, HandlesOK V s hs) :
    RuleOK V Q e
      (@runLoopFree σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) e S α err again o hs m) :=
  ruleOK_free (m o) tg hs _ _ fun s => (m o).2.1 rs ps S tg V hc s hs (hh s) e
    (Nat.le_refl _) Q _ (loopCont again) (jump err) (contOK_loop s hQ hX again)
    (fun _ => contOK_jump s hX _)

/-- `RuleOK` at a lower effect gives it at a higher one. -/
theorem RuleOK.lift {e e' : Level} {Q : Typing → R → Prop} {t : BTree σ rs ps S R}
    (he : e.le e') (h : RuleOK V Q e t) : RuleOK V Q e' t :=
  match h with
  | ⟨hS, .inl ⟨k, ht, hk, hw⟩⟩ =>
    ⟨hS, .inl ⟨k, ht, fun hp => hk (Level.eq_pure (hp ▸ he)), fun w N => Within.lift he (k w) (hw w N)⟩⟩
  | ⟨hS, .inr ha⟩ => ⟨hS, .inr fun s N => Within.lift he t (ha s N)⟩

end

section
variable {σ : Type} [Store σ] [Decode σ] {rs : List (List Ty × Ty)} {ps : List (List Ty)}
  {S : Type}

/-- `pySpec` has the laws. -/
theorem pySpec_laws (tg : Tags σ) : PyCertLaws rs tg (pySpec tg rs ps S) := by
  letI : TagOf σ Value := tg.value
  letI : Refs σ (Modules σ) := modulesRefs tg.value
  letI : SigOf σ [Value, Value] (Except Value Value) := @funcSig σ _ _ (BEff σ rs) (bInst rs tg)
  letI : SigOf σ [Value, Value, Value, Value] (Except Value Value) :=
    @funcSigD σ _ _ (BEff σ rs) (bInst rs tg)
  refine ⟨⟨fun _ _ _ => trivial, fun G v o h => ?_, fun _ _ _ => trivial,
    fun _ _ _ _ => refsOK_nil rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    ⟨fun _ _ _ _ _ => trivial, fun G _ _ o _ => ?_⟩,
    ⟨fun _ _ _ _ _ => trivial, fun G _ _ o _ => ?_⟩,
    ⟨fun _ _ h => h.1, fun _ _ _ h hp => ⟨hp, h.2⟩⟩, ⟨fun _ _ h => h.2, fun _ _ _ h hp => ⟨h.1, hp⟩⟩,
    ⟨fun _ _ _ => refsOK_nil rfl, fun _ _ _ h _ => h⟩, ⟨fun _ _ _ => refsOK_nil rfl, fun _ _ _ h _ => h⟩,
    ⟨fun _ _ _ => refsOK_nil rfl, fun _ _ _ h _ => h⟩, ⟨fun _ _ _ => refsOK_nil rfl, fun _ _ _ h _ => h⟩,
    fun _ _ _ _ => trivial⟩
  · change G.Valid o.loc tg.value.tag at h
    have hl : ∀ {α β : Type} (e : α = β) (c : Ref σ α), (cast (congrArg (Ref σ) e) c).loc = c.loc := by
      intro _ _ e c; subst e; rfl
    show G.Valid (cast (congrArg (Ref σ) tg.value.ok) o).loc _
    rw [hl tg.value.ok]
    exact h
  · have hx : ∀ x : Except Value Value, RefsOK (σ := σ) G x := by
      intro x; cases x <;> exact refsOK_nil rfl
    exact hx _
  · have hx : ∀ x : Except Value Value, RefsOK (σ := σ) G x := by
      intro x; cases x <;> exact refsOK_nil rfl
    exact hx _

end

/-- `ImplOK` gives `ImplWithin`: its `Within` half holds at `pySpec`. -/
theorem ImplOK.within {interp : Interp} {tags : (σ : Type) → [Store σ] → @Tags σ _ ⟨interp σ⟩}
    {e : Level} {o : OpImpl interp (fun σ _ => World σ)} (h : ImplOK interp tags e o) :
    ImplWithin interp e o := by
  intro σ _ targs
  letI : Decode σ := ⟨interp σ⟩
  have h' := h σ targs (pySpec (tags σ) _ _ _) (pySpec_laws (tags σ)) (fun _ _ => trivial)
    (fun _ _ => True) (fun _ _ => trivial)
  unfold ImplWithinAt
  revert h'
  generalize o.fn σ targs = impl
  cases impl with
  | pure _ => intro h; exact h.elim
  | sem f => exact FnAll.imp fun _ => VarAll.imp fun _ h => h.2
  | loop f g => exact fun ⟨h₁, h₂⟩ => ⟨FnAll.imp (fun _ => VarAll.imp fun _ h => h.2) h₁,
      FnAll.imp (fun _ => VarAll.imp fun _ h st => (h st).2) h₂⟩

/-! ## Within `writes`, from a tree's parts

At `writes`, `Within` asks only that every update be a `step` (`Frozen`: every object of the world
it updates is still there, with its class, a tuple with its items, and a function with its code and
captures), whatever the start
(`Within.writes_any`), so `AnyStart .writes` is proved part by part: it holds of a result and a
stop, of a bind and a map of trees that have it, of every runner, by its lemma at `pySpec`, of a
start-free `PyM` computation run with a failure for its exception, and of an update whose new
worlds are `step`s.  `py_within` (`RuleTheorems.lean`) takes a rule's tree apart by them. -/

section
variable {σ : Type} [Store σ] [Decode σ] {rs : List (List Ty × Ty)} {ps : List (List Ty)}
  {S R : Type}

/-- A tree within any level, from the world at its start or from every start, is within `writes`
from every start. -/
theorem AnyStart.of_within {e : Level} {t : BTree σ rs ps S R}
    (h : StartWithin e t ∨ AnyStart e t) : AnyStart .writes t := by
  rcases h with ⟨k, rfl, -, hk⟩ | h
  · intro s N
    exact ⟨fun h' => absurd rfl h', (fun h' => nomatch h'), fun w => spec.step_refl w,
      fun w => Within.writes_any (k w) (Within.lift (Level.le_writes e) (k w) (hk w N))⟩
  · exact fun s N => Within.lift (Level.le_writes e) t (h s N)

/-- If a tree satisfies its specification and result condition from every typing, and respects
its effect bound from the world at its start or from every start, then it is within `writes`
from every start. -/
theorem AnyStart.of_ruleOK {V : Spec Typing (BEff σ rs) (Out (Dec σ) ps S)}
    {Q : Typing → R → Prop} {e : Level} {t : BTree σ rs ps S R} (h : RuleOK V Q e t) :
    AnyStart .writes t :=
  AnyStart.of_within h.2

/-- A result, `Sem.ret a`, is within `writes` from every start. -/
theorem AnyStart.ret (a : R) : AnyStart .writes (Sem.ret a : BTree σ rs ps S R) :=
  fun _ _ => trivial

/-- `pure a` is within `writes` from every start. -/
theorem AnyStart.pure (a : R) : AnyStart .writes (pure a : BTree σ rs ps S R) :=
  fun _ _ => trivial

/-- A stop, `Sem.stop x`, is within `writes` from every start. -/
theorem AnyStart.stop (x : Stop (Out (Dec σ) ps S)) :
    AnyStart .writes (Sem.stop x : BTree σ rs ps S R) :=
  fun _ _ => trivial

/-- A bind `x >>= f` is within `writes` from every start when `x` and every `f a` are. -/
theorem AnyStart.bind {R' : Type} {x : BTree σ rs ps S R} {f : R → BTree σ rs ps S R'}
    (hx : AnyStart .writes x) (hf : ∀ a, AnyStart .writes (f a)) : AnyStart .writes (x >>= f) :=
  fun s N => Within.bind (mid := fun _ _ => True) (fun N a _ => hf a s N) x (hx s N)

/-- A map `f <$> x` is within `writes` from every start when `x` is. -/
theorem AnyStart.map {R' : Type} {x : BTree σ rs ps S R} (f : R → R')
    (hx : AnyStart .writes x) : AnyStart .writes (f <$> x) :=
  AnyStart.bind hx fun a => AnyStart.ret (f a)

/-- An update `Sem.update f` is within `writes` from every start when, for every world `w`, the
new world `(f w).1` keeps every object of `w`, with its class, a tuple with its items, and a
function with its code and captures, though the rest of an object, a list's items included, may
change (`Frozen w (f w).1`, the effects'
`step`), and the tree `(f w).2` is within `writes` from every start. -/
theorem AnyStart.update {f : World σ → World σ × BTree σ rs ps S R}
    (hf : ∀ w, Frozen w (f w).1) (hk : ∀ w, AnyStart .writes (f w).2) :
    AnyStart .writes (Sem.update f : BTree σ rs ps S R) :=
  fun s N => ⟨fun h' => absurd rfl h', (fun h' => nomatch h'), hf, fun w => by
    rw [Within.after_eq]; exact hk w s N⟩

/-- A start-free computation `m`, run from the start `⟨0⟩` with no handles, its result returned
and its exception a failure, as a total form's rule runs it, is within `writes` from every
start. -/
theorem AnyStart.free {e : Level} {α : Type} (m : PyM σ e true α) (tg : Tags σ) (msg : String) :
    AnyStart .writes
      (@m.1 (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) #[] ⟨0⟩ _ Pure.pure
        fun _ => semanticFailure msg) := by
  intro s N
  have h2 : StartFree @m.1 := m.2.2 rfl
  unfold StartFree at h2
  rw [@h2 (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) #[] ⟨0⟩ s _ Pure.pure
    fun _ => semanticFailure msg]
  exact (m.2.1 rs ps S tg (pySpec tg rs ps S) (pySpec_laws tg) s #[] (handlesOK_nil s) .writes
    (Level.le_writes e) (fun _ _ => True) (fun _ _ => True) Pure.pure (fun _ => semanticFailure msg)
    (fun _ => ⟨fun _ => Spec.sat_ret.mpr trivial, fun _ => trivial⟩)
    (fun _ => ContOK.fault _)).2 N

end

end

end StrataPython.Dyn.Sem
