/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Calls

set_option autoImplicit false

/-!
# Evaluating the contract semantics

What proofs over the semantics' runs, at every interpretation, use instead of unfolding the step:

* **Starting an application, and the check of a closure**: how an application starts
  (`startApp_impl`, `startApp_engine`, `startApp_inv`), how a rule begins (`Op.begin_inv`) and a
  machine instruction's request (`engineOp_inv`), the check of a closure with the evidence the
  machine's check decides (`callee_inv`, `callee_of`) and the call it resolves to (`resolve_inv`,
  `resolve_isSome_iff`); a read or a call that fails there (`Conf.det_get_bad`,
  `Conf.det_call_bad`).
* **Deterministic runs**: where a configuration's next step makes no choice (`Conf.det` is
  `some`), it is the only step (`Step.det_unique`).  `Conf.detN` takes `n` such steps.  A
  deterministic run is a run under every call reading (`Run.of_detN`); every run from its start
  ends where it ends (`Run.end_of_detN`); and every run from its start ends, so the
  total-correctness precondition of its end holds (`Must.of_detN`).  From these, a contract region
  whose run is deterministic has the value it returns (`Region.den_of_detN`, `Region.den_of_run`),
  is undefined where it fails (`Region.den_failed_of_detN`) or blocks at a false assumption
  (`Region.den_blocked_of_detN`), and unsupported where it ends unsupported
  (`Region.den_unsupported_of_detN`).  This is how a region with no choice is evaluated.  A region
  with a choice is evaluated from all its runs (`Region.den_of_ends`,
  `Region.den_undefined_of_ends`, `Region.den_undefined_of_blocked`).
* **One arm of the deterministic step at a time**: equations for the arms that proofs step
  through (`Conf.det_const` to `Conf.det_setCell`).
* **Scripted runs**: a run whose deterministic stretches the kernel evaluates and whose calls a
  script answers (`Entry.at`, `Conf.nextCall?`, `Conf.resumeCall?`, `Step.of_call_done`,
  `Step.of_call_end`), and what a run that makes a call does there (`Step.call_inv`,
  `Run.call_inv`).
* **Binders**: a quantifier that the step evaluates (`Conf.quant?`), undefined or unsupported
  where its body is (`quantVal_strict_undefined`, `Conf.det_quant_undefined`,
  `Conf.det_quant_unsupported`), and its value where its body is a Boolean at every index
  (`quantVal_strict_bools`, `Conf.det_quant_value`) or, for the tolerant one, where its body is
  supported (`quantVal_tolerant`).
* **Calls whose `requires` clauses do not hold**: the first clause that is not true decides: a
  false or undefined one fails the call there (`Conf.callee?`, `Conf.det_call_fails`), an
  unsupported one ends the caller unsupported, a distinct end (`Conf.det_callee`).
* **Equalities**: a run evaluated up to an equality of two values, and its answer (`Conf.eq?`,
  `Conf.det_eq`).
* **Inverting runs**: what a run can do from a configuration: pass the end of a deterministic
  stretch (`Run.calling_after_detN`, `Run.not_calling_of_detN`), wait at a call
  (`Run.call_inv_running`), take a free location at a new cell (`Step.new_inv`, `Run.new_inv`,
  `Step.new_inv_free`, `Run.new_inv_free`) or read one (`Conf.det_get`); and the activations a
  reading with nothing transparent reaches (`Reached.of_opaque`, `Reached.nil`).
* **Choices**: each answer to a choice resumes the run (`Conf.chooseAt?`, `Conf.bindAt?`,
  `Conf.havocTo?`, and their steps).
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type} {Γ : Interp} {M : Module.Raw env α}
  {D : Den Γ env α} {root : Root Γ M}

/-! ## Starting an application, and the check of a closure

What an application starts as, by what its name links to: an operation's rule as `Op.begin`
begins it, or a machine instruction's request (`engineOp`); the check of a closure, with the
evidence the machine's check (`fitsCaps`) decides, and the call it resolves to; and the arms where
a cell holds no value of the tag, a closure's check fails, or a function has no signature.  They
hold at every interpretation: proofs over runs start rules and resolve calls through them.
-/

section
variable {vals : ValId → Option (Dyn Γ.I)} {dst : Option ValId} {isig : InsnSig env}
  {r : InsnRef env isig} {ta : TypeArgs env isig.scope} {args : Array ValId}
  {succs : Array Target.Raw} {regions : Array (Region env α)}

omit [base ≼ env] in
/-- **An application of an operation of the table starts its rule**, at the key of its position
and its type arguments' tags, as `Op.begin` begins it on the operands. -/
theorem startApp_impl {ts : List Ty} {vs : List (Dyn Γ.I)} {i : Nat}
    {o : Op Γ.I Γ.W (Γ.St (i, ts.toArray))} (ht : tagsOf Γ ta = some ts)
    (hvs : args.toList.mapM vals = some vs) (hi : Γ.index r.name = some (.impl i))
    (ho : Γ.op (i, ts.toArray) = some o) :
    startApp Γ vals dst r ta args succs regions =
      (o.begin vs).map fun b => ⟨some (i, ts.toArray), o.shape, b.1, b.2, dst, succs, regions⟩ := by
  simp only [startApp, ht, hvs, hi, ho, Option.bind_eq_bind, Option.bind_some]
  cases o.begin vs <;> rfl

omit [base ≼ env] in
/-- **An application of a machine instruction starts its request**, at its type arguments' tags
and on its operands. -/
theorem startApp_engine {ts : List Ty} {vs : List (Dyn Γ.I)} {k : LinkOp} (hk : ∀ i, k ≠ .impl i)
    (ht : tagsOf Γ ta = some ts) (hvs : args.toList.mapM vals = some vs)
    (hi : Γ.index r.name = some k) :
    startApp Γ vals dst r ta args succs regions = engineOp (env := env) (α := α) k ts dst vs := by
  cases k <;> first | exact absurd rfl (hk _) | simp [startApp, ht, hvs, hi]

omit [base ≼ env] in
/-- **How an application starts**: its type arguments have tags and its operands values, and its
name links to an operation of the table whose rule begins, or to a machine instruction whose
request starts. -/
theorem startApp_inv {p : Paused Γ env α} (h : startApp Γ vals dst r ta args succs regions = some p) :
    ∃ (ts : List Ty) (vs : List (Dyn Γ.I)) (k : LinkOp), tagsOf Γ ta = some ts ∧
      args.toList.mapM vals = some vs ∧ Γ.index r.name = some k ∧
      ((∃ i o t ag, k = .impl i ∧ Γ.op (i, ts.toArray) = some o ∧ o.begin vs = some (t, ag) ∧
          p = ⟨some (i, ts.toArray), o.shape, t, ag, dst, succs, regions⟩) ∨
        ((∀ i, k ≠ .impl i) ∧ engineOp k ts dst vs = some p)) := by
  unfold startApp at h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ts, vs, k, hts, hvs, hk, ?_⟩
  cases k with
  | impl i =>
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t, ag⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .inl ⟨i, o, t, ag, rfl, ho, hb, rfl⟩
  | _ => exact .inr ⟨fun _ => nofun, h⟩

end

section
variable {St : Type} {s : Shape} (vs : List (Dyn Γ.I))

/-- **A pure wrapper begins** as its result returned, or the exit it chose. -/
theorem Op.begin_pure (f : Fn Γ.I (s.Var Γ.I (s.Pure Γ.I)) s.args) :
    Op.begin (St := St) ⟨s, .machine (.pure f)⟩ vs =
      (Shape.app? s f vs).map fun y => (pureTree s y, noAgain s) := by
  simp only [Op.begin]; cases Shape.app? s f vs <;> rfl

/-- **A machine rule begins** as its tree, lifted. -/
theorem Op.begin_sem (f : Fn Γ.I (s.Var Γ.I (s.Tree Exec.Run Γ.I Γ.W St)) s.args) :
    Op.begin ⟨s, .machine (.sem f)⟩ vs =
      (Shape.app? s f vs).map fun y => (CTree.ofMachine y, noAgain s) := by
  simp only [Op.begin]; cases Shape.app? s f vs <;> rfl

/-- **A looping machine rule begins** as its tree, lifted, with its tree on a state, lifted. -/
theorem Op.begin_loop (f : Fn Γ.I (s.Var Γ.I (s.Tree Exec.Run Γ.I Γ.W St)) s.args)
    (again : Fn Γ.I (s.Var Γ.I (St → s.Tree Exec.Run Γ.I Γ.W St)) s.args) :
    Op.begin ⟨s, .machine (.loop f again)⟩ vs = (Shape.app? s again vs).bind fun g =>
      (Shape.app? s f vs).map fun y => (CTree.ofMachine y, fun st => CTree.ofMachine (g st)) := by
  simp only [Op.begin]; cases Shape.app? s again vs <;> cases Shape.app? s f vs <;> rfl

/-- **An own rule begins** as its tree. -/
theorem Op.begin_own (f : Fn Γ.I (s.Var Γ.I (Shape.CTree Γ.I Γ.W s St)) s.args) :
    Op.begin ⟨s, .own f⟩ vs = (Shape.app? s f vs).map fun y => (y, noAgain s) := by
  simp only [Op.begin]; cases Shape.app? s f vs <;> rfl

end

/-- **How a rule begins**, by its kind: its wrapper applies to the operands, and the tree is its
result's, lifted for a machine rule; only a looping rule has a tree on a state. -/
theorem Op.begin_inv {St : Type} {o : Op Γ.I Γ.W St} {vs : List (Dyn Γ.I)} {t ag}
    (h : o.begin vs = some (t, ag)) :
    (∃ f y, o.rule = .machine (.pure f) ∧ Shape.app? o.shape f vs = some y ∧
        t = pureTree o.shape y ∧ ag = noAgain o.shape) ∨
      (∃ f y, o.rule = .machine (.sem f) ∧ Shape.app? o.shape f vs = some y ∧
        t = CTree.ofMachine y ∧ ag = noAgain o.shape) ∨
      (∃ f again y g, o.rule = .machine (.loop f again) ∧ Shape.app? o.shape f vs = some y ∧
        Shape.app? o.shape again vs = some g ∧ t = CTree.ofMachine y ∧
        ag = fun st => CTree.ofMachine (g st)) ∨
      (∃ f, o.rule = .own f ∧ Shape.app? o.shape f vs = some t ∧ ag = noAgain o.shape) := by
  obtain ⟨s, rule | f⟩ := o
  · cases rule with
    | pure f =>
      obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp ((Op.begin_pure vs f).symm.trans h)
      cases h; exact .inl ⟨f, y, rfl, hy, rfl, rfl⟩
    | sem f =>
      obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp ((Op.begin_sem vs f).symm.trans h)
      cases h; exact .inr (.inl ⟨f, y, rfl, hy, rfl, rfl⟩)
    | loop f again =>
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp ((Op.begin_loop vs f again).symm.trans h)
      obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact .inr (.inr (.inl ⟨f, again, y, g, rfl, hy, hg, rfl, rfl⟩))
  · obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp ((Op.begin_own vs f).symm.trans h)
    cases h; exact .inr (.inr (.inr ⟨f, rfl, hy, rfl⟩))

omit [base ≼ env] in
/-- **How a machine instruction starts**: `refNew` asks for a new cell holding its operand,
`refGet` reads and `refSet` writes the cell its operand refers to, at the tag `t`, and `callCode`
calls its code pointer on its arguments. -/
theorem engineOp_inv {k : LinkOp} {ts : List Ty} {dst : Option ValId} {vs : List (Dyn Γ.I)}
    {p : Paused Γ env α} (h : engineOp k ts dst vs = some p) :
    (∃ t v, k = .refNew ∧ ts = [t] ∧ vs = [⟨t, v⟩] ∧
        p = engine ⟨[t], none, some (Ty.ref t), [], []⟩ (.vis (.inl (.new t v)) fun o => .ret o) dst) ∨
      (∃ (t : Ty) (c : Γ.I (Ty.ref t)), k = .refGet ∧ ts = [t] ∧ vs = [⟨Ty.ref t, c⟩] ∧
        p = engine ⟨[Ty.ref t], none, some t, [], []⟩
          (.vis (.inl (.get t (Ref.loc (σ := Exec.Run) c))) fun o => .ret o) dst) ∨
      (∃ (t : Ty) (c : Γ.I (Ty.ref t)) (x : Γ.I t), k = .refSet ∧ ts = [t] ∧ vs = [⟨Ty.ref t, c⟩, ⟨t, x⟩] ∧
        p = engine ⟨[Ty.ref t, t], none, some Γ.unit, [], []⟩
          (.vis (.inl (.set t (Ref.loc (σ := Exec.Run) c) x)) fun _ => .ret Γ.unitVal) dst) ∨
      (∃ (ats : List Ty) (u : Ty) (g : FnRef Exec.Run (Ty.decodeList Exec.Run Γ.H ats) (Γ.I u))
        (rest : List (Dyn Γ.I)) (pay : Payload (ats.map Γ.I)), k = .callCode ∧
        ts = [.list ats, u] ∧ vs = ⟨Ty.fn ats u, g⟩ :: rest ∧ payload? ats rest = some pay ∧
        p = engine ⟨Ty.fn ats u :: ats, none, some u, [], []⟩
          (.vis (.inl (.call (ats, u) g.idx g.captured pay)) fun o => .ret o) dst) := by
  unfold engineOp at h
  split at h
  · next t v =>
    obtain ⟨u, x⟩ := v
    split at h
    · next hv => cases hv; cases h; exact .inl ⟨u, x, rfl, rfl, rfl, rfl⟩
    · cases h
  · next t v =>
    obtain ⟨u, c⟩ := v
    split at h
    · next hv => cases hv; cases h; exact .inr (.inl ⟨t, c, rfl, rfl, rfl, rfl⟩)
    · cases h
  · next t c v =>
    obtain ⟨u, c⟩ := c
    obtain ⟨u', x⟩ := v
    split at h
    · next hcv =>
      obtain ⟨h₁, h₂⟩ := hcv
      cases h₁; cases h₂; cases h; exact .inr (.inr (.inl ⟨_, c, x, rfl, rfl, rfl, rfl⟩))
    · cases h
  · next ats u f rest =>
    obtain ⟨w, g⟩ := f
    split at h
    · next hf =>
      cases hf
      split at h
      · next pay hp => cases h; exact .inr (.inr (.inr ⟨ats, u, g, rest, pay, rfl, rfl, rfl, hp, rfl⟩))
      · cases h
    · cases h
  · cases h

section
variable {dst : Option ValId}

omit [base ≼ env] in
/-- `refNew` on a value of its tag asks for a new cell holding it. -/
theorem engineOp_refNew {t : Ty} (v : Γ.I t) :
    engineOp (env := env) (α := α) .refNew [t] dst [⟨t, v⟩] =
      some (engine ⟨[t], none, some (Ty.ref t), [], []⟩ (.vis (.inl (.new t v)) fun o => .ret o) dst) := by
  simp [engineOp]

omit [base ≼ env] in
/-- `refGet` on a ref reads the cell it refers to. -/
theorem engineOp_refGet {t : Ty} (c : Γ.I (Ty.ref t)) :
    engineOp (env := env) (α := α) .refGet [t] dst [⟨Ty.ref t, c⟩] =
      some (engine ⟨[Ty.ref t], none, some t, [], []⟩
        (.vis (.inl (.get t (Ref.loc (σ := Exec.Run) c))) fun o => .ret o) dst) := by
  simp [engineOp]

omit [base ≼ env] in
/-- `refSet` on a ref and a value of its tag writes the cell it refers to. -/
theorem engineOp_refSet {t : Ty} (c : Γ.I (Ty.ref t)) (x : Γ.I t) :
    engineOp (env := env) (α := α) .refSet [t] dst [⟨Ty.ref t, c⟩, ⟨t, x⟩] =
      some (engine ⟨[Ty.ref t, t], none, some Γ.unit, [], []⟩
        (.vis (.inl (.set t (Ref.loc (σ := Exec.Run) c) x)) fun _ => .ret Γ.unitVal) dst) := by
  simp [engineOp]

omit [base ≼ env] in
/-- `callCode` on a code pointer and its arguments calls it. -/
theorem engineOp_callCode {ats : List Ty} {u : Ty}
    (g : FnRef Exec.Run (Ty.decodeList Exec.Run Γ.H ats) (Γ.I u)) {rest : List (Dyn Γ.I)}
    {pay : Payload (ats.map Γ.I)} (hp : payload? ats rest = some pay) :
    engineOp (env := env) (α := α) .callCode [.list ats, u] dst (⟨Ty.fn ats u, g⟩ :: rest) =
      some (engine ⟨Ty.fn ats u :: ats, none, some u, [], []⟩
        (.vis (.inl (.call (ats, u) g.idx g.captured pay)) fun o => .ret o) dst) := by
  simp [engineOp, hp]

end

/-- A list of values as arguments of their own tags. -/
private theorem Args.ofDyn?_isSome {I : Ty → Type} :
    ∀ (ts : List Ty) (vs : List (Dyn I)), vs.map (·.1) = ts → (Args.ofDyn? ts vs).isSome
  | [], [], _ => rfl
  | _ :: ts, ⟨_, _⟩ :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp [Args.ofDyn?, Args.ofDyn?_isSome ts vs h]

/-- Arguments read from values are those values. -/
private theorem Args.toList_ofDyn? {I : Ty → Type} :
    ∀ {ts : List Ty} {vs : List (Dyn I)} {xs : Args I ts}, Args.ofDyn? ts vs = some xs → xs.toList = vs
  | [], [], _, h => by cases h; rfl
  | _ :: _, ⟨_, _⟩ :: _, _, h => by
    simp only [Args.ofDyn?] at h
    split at h
    · next he =>
      cases he
      obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [Args.toList, Args.toList_ofDyn? hxs]
    · cases h

/-- The tags of arguments. -/
private theorem Args.map_fst_toList {I : Ty → Type} :
    ∀ {ts : List Ty} (xs : Args I ts), (Args.toList xs).map (·.1) = ts
  | _, .nil => rfl
  | _, .cons _ xs => congrArg (_ :: ·) (Args.map_fst_toList xs)

section
variable {s : Γ.S} {ts : List Ty} {r : Ty} {idx cap : Nat} {caps : List (Dyn Γ.I)}

/-- **The check of a closure passes** where function `idx` exists, the captures cell holds
captures, and the function takes them and then arguments of the tags `ts`, and returns `r`: the
proposition the machine's check (`fitsCaps`) decides. -/
theorem callee_of {fn : Func env α} {ps : List Ty} (hf : M.funcs[idx]? = some fn)
    (hc : capsOf Γ s cap = some caps) (hs : Γ.sig fn = some (ps, r))
    (hp : ps = caps.map (·.1) ++ ts) : callee Γ M s ts r idx cap = some caps := by
  simp only [callee, hf, hc, hs]
  rw [Subsingleton.elim (fitsCaps ps caps ts) (isTrue hp), Subsingleton.elim (Ty.decEq r r) (isTrue rfl)]

/-- **What a passing check of a closure says**, the machine's check's evidence included. -/
theorem callee_inv (h : callee Γ M s ts r idx cap = some caps) :
    ∃ fn ps, M.funcs[idx]? = some fn ∧ capsOf Γ s cap = some caps ∧ Γ.sig fn = some (ps, r) ∧
      ps = caps.map (·.1) ++ ts := by
  unfold callee at h
  cases hf : M.funcs[idx]? with
  | none => simp [hf] at h
  | some fn =>
    cases hc : capsOf Γ s cap with
    | none => simp [hf, hc] at h
    | some caps' =>
      cases hs : Γ.sig fn with
      | none => simp [hf, hc, hs] at h
      | some pr =>
        obtain ⟨ps, ret⟩ := pr
        simp only [hf, hc, hs] at h
        cases hp : fitsCaps ps caps' ts with
        | isFalse => rw [hp] at h; cases h
        | isTrue hp' =>
          cases hr : Ty.decEq ret r with
          | isFalse => rw [hp, hr] at h; cases h
          | isTrue hr' =>
            rw [hp, hr] at h
            cases hr'; cases h
            exact ⟨fn, ps, rfl, rfl, hs, hp'⟩

/-- **What a resolved call is**: the closure's check passes, and the call is of function `idx` on
what the closure captured and then the call's arguments. -/
theorem resolve_inv {sig : List Ty × Ty} {pl : Payload (sig.1.map Γ.I)} {c : Invocation Γ M}
    {hc : c.ret = sig.2} (h : resolve Γ M s sig idx cap pl = some ⟨c, hc⟩) :
    ∃ caps, callee Γ M s sig.1 sig.2 idx cap = some caps ∧ c.idx = idx ∧
      c.params = caps.map (·.1) ++ sig.1 ∧ c.args.toList = caps ++ (Args.ofPayload sig.1 pl).toList := by
  unfold resolve at h
  split at h
  · next hlt =>
    split at h
    · next ps r caps hs hcal =>
      split at h
      · next xs hxs =>
        split at h
        · next hr =>
          cases h
          obtain ⟨fn, ps', hf, -, hs', hp⟩ := callee_inv hcal
          obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hf)
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
          exact ⟨caps, hcal, rfl, hp, Args.toList_ofDyn? hxs⟩
        · cases h
      · cases h
    · cases h
  · cases h


/-- **A call resolves exactly where its closure's check passes.** -/
theorem resolve_isSome_iff {sig : List Ty × Ty} {pl : Payload (sig.1.map Γ.I)} :
    (resolve Γ M s sig idx cap pl).isSome ↔ (callee Γ M s sig.1 sig.2 idx cap).isSome := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨caps, hcal, -⟩ := resolve_inv h
    rw [hcal]; rfl
  · intro h
    obtain ⟨caps, hcal⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨fn, ps, hf, -, hs, hp⟩ := callee_inv hcal
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
    have hx := Args.ofDyn?_isSome ps (caps ++ (Args.ofPayload sig.1 pl).toList)
      (by rw [List.map_append, Args.map_fst_toList, hp])
    unfold resolve
    simp only [hlt, ↓reduceDIte]
    split
    · next ps' r caps' hs' hcal' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs'.symm.trans hs))
      obtain rfl := Option.some.inj (hcal'.symm.trans hcal)
      split
      · simp
      · next hn => rw [hn] at hx; cases hx
    · next hn => exact absurd hcal (hn _ _ _ hs)

end

omit [base ≼ env] in
/-- **A cell holds no value of the tag** where it holds nothing, or a value of another tag. -/
theorem Conf.cell?_eq_none {a : Conf Γ env α} {t : Ty} {l : Nat} :
    a.cell? t l = none ↔ ∀ w, a.cur.cells l = some w → w.1 ≠ t := by
  cases hw : a.cur.cells l with
  | none => simp [Conf.cell?, hw]
  | some w => by_cases ht : w.1 = t <;> simp [Conf.cell?, hw, ht]

section
variable {a : Conf Γ env α} {p : Paused Γ env α}

/-- **A read of a cell that holds no value of its tag** fails the run there. -/
theorem Conf.det_get_bad {t : Ty} {l : Nat} {k} (hr : a.top.run = some p)
    (ht : p.tree = .vis (.inl (.get t l)) k) (hc : a.cell? t l = none) :
    a.det Γ D root = some (.ended (.failed [] (a.site root) (.fault (.badCell l)))) := by
  simp [Conf.det, hr, ht, hc]

/-- **A call whose closure's check fails**, in a function's body outside the bracket, fails the
run there with a bad call of the function. -/
theorem Conf.det_call_bad {sig : List Ty × Ty} {idx cap : Nat} {pl} {k}
    (hr : a.top.run = some p) (ht : p.tree = .vis (.inl (.call sig idx cap pl)) k)
    (hroot : root.isFn = true) (hd : a.depth = 0) (hs : sigless Γ M idx = false)
    (hres : resolve Γ M a.now sig idx cap pl = none) :
    a.det Γ D root = some (.ended (.failed [] (a.site root) (.fault (.badCall (fnName M idx))))) := by
  simp [Conf.det, hr, ht, Conf.direct, hroot, hd, hs, hres]

end

/-! ## Deterministic steps -/

/-- A function that a closure's check passes for has a signature. -/
private theorem sigless_of_callee {s : Γ.S} {ts : List Ty} {r : Ty} {idx cap : Nat}
    {caps : List (Dyn Γ.I)} (h : callee Γ M s ts r idx cap = some caps) : sigless Γ M idx = false := by
  obtain ⟨fn, ps, hf, -, hs, -⟩ := callee_inv h
  simp [sigless, hf, hs]

/-- A function that a call resolves to has a signature. -/
private theorem sigless_of_resolve {s : Γ.S} {sig : List Ty × Ty} {idx cap : Nat}
    {args : Payload (sig.1.map Γ.I)} {c} (h : resolve Γ M s sig idx cap args = some c) :
    sigless Γ M idx = false := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨_, hcal, -⟩ := resolve_inv h
  exact sigless_of_callee hcal

/-- **A configuration making a call has no deterministic step**: the call reading's reply is its
step. -/
theorem Conf.Calling.det {a : Conf Γ env α} {c : Invocation Γ M} (h : a.Calling Γ M D root c) :
    a.det Γ D root = none := by
  obtain ⟨hroot, hd, p, sig, idx, cap, args, k, hc, hrun, ht, hres, hpre⟩ := h
  simp [Conf.det, hrun, ht, Conf.direct, hroot, hd, hres, hpre, sigless_of_resolve hres]

/-- **The only step** of a configuration whose next step makes no choice is its deterministic
one. -/
theorem Step.det_unique {C : Calls Γ M} {a : Conf Γ env α}
    {x y : Trace.Config (Conf Γ env α) (Final Γ)}
    (hd : a.det Γ D root = some x) (hs : Step Γ M D C root a y) : y = x := by
  cases hs with
  | det h => exact Option.some.inj (h.symm.trans hd)
  | choose n h₁ h₂ => simp [Conf.det, h₁, h₂] at hd
  | new l h₁ h₂ h₃ h₄ h₅ =>
    have : ∃ l, Γ.fresh a.now l := ⟨l, h₅⟩
    simp [Conf.det, h₁, h₂, Conf.direct, h₃, h₄, this] at hd
  | bind j h₁ h₂ h₃ h₄ h₅ h₆ =>
    have : ∃ j, Γ.freshCaps a.now j := ⟨j, h₆⟩
    simp [Conf.det, h₁, h₂, Conf.direct, h₃, h₄, h₅, sigless_of_callee h₅, this] at hd
  | any v h₁ h₂ h₃ =>
    have : ∃ v, NoHandle Γ a.cur ⟨_, v⟩ := ⟨v, h₃⟩
    simp [Conf.det, h₁, h₂, this] at hd
  | anyState w h₁ h₂ h₃ h₄ h₅ =>
    have : ∃ w, Γ.havoc a.now.world w := ⟨w, h₅⟩
    simp [Conf.det, h₁, h₂, Conf.direct, h₃, h₄, this] at hd
  | call o h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    rw [Conf.Calling.det ⟨h₃, h₄, _, _, _, _, _, _, _, h₁, h₂, h₅, h₆⟩] at hd
    cases hd

/-- `n` deterministic steps from `a`: where they lead, or `none` at a choice. -/
noncomputable def Conf.detN (Γ : Interp) (D : Den Γ env α) (root : Root Γ M) :
    Nat → Conf Γ env α → Option (Trace.Config (Conf Γ env α) (Final Γ))
  | 0, a => some (.running a)
  | n + 1, a =>
    match a.det Γ D root with
    | some (.running a') => Conf.detN Γ D root n a'
    | some (.ended e) => some (.ended e)
    | none => none

/-- **A deterministic run is a run**, under every call reading. -/
theorem Run.of_detN {C : Calls Γ M} : ∀ (n : Nat) {a : Conf Γ env α} {x},
    a.detN Γ D root n = some x → Run Γ M D C root a x
  | 0, a, x, h => by
    simp only [Conf.detN, Option.some.injEq] at h; subst h; exact .refl a
  | n + 1, a, x, h => by
    simp only [Conf.detN] at h
    split at h
    · next a' hd => exact .cons (.det hd) (Run.of_detN n h)
    · next e hd => cases h; exact .ended (.det hd)
    · cases h

/-- **Every run from the start of a deterministic run that ends, ends where it does.** -/
theorem Run.end_of_detN {C : Calls Γ M} : ∀ (n : Nat) {a : Conf Γ env α} {e e' : Final Γ},
    a.detN Γ D root n = some (.ended e) → Run Γ M D C root a (.ended e') → e' = e
  | 0, _, _, _, h, _ => by simp [Conf.detN] at h
  | n + 1, a, e, e', h, hr => by
    simp only [Conf.detN] at h
    split at h
    · next a' hd =>
      cases hr with
      | ended hs => cases Step.det_unique hd hs
      | cons hs hr' =>
        cases Step.det_unique hd hs
        exact Run.end_of_detN n h hr'
    · next e₁ hd =>
      cases h
      cases hr with
      | ended hs => exact Trace.Config.ended.inj (Step.det_unique hd hs)
      | cons hs _ => cases Step.det_unique hd hs
    · cases h

/-- **Every run from the start of a deterministic run that ends, ends**: the total-correctness
precondition of its end holds there. -/
theorem Must.of_detN {C : Calls Γ M} {Q : Final Γ → Prop} : ∀ (n : Nat) {a : Conf Γ env α}
    {e : Final Γ}, a.detN Γ D root n = some (.ended e) → Q e → Must (Step Γ M D C root) Q a
  | 0, _, _, h, _ => by simp [Conf.detN] at h
  | n + 1, a, e, h, hq => by
    simp only [Conf.detN] at h
    split at h
    · next a' hd =>
      refine .intro ⟨_, .det hd⟩ (fun a'' hs => ?_) (fun f hs => ?_)
      · cases Step.det_unique hd hs; exact Must.of_detN n h hq
      · cases Step.det_unique hd hs
    · next e₁ hd =>
      cases h
      refine .intro ⟨_, .det hd⟩ (fun a'' hs => ?_) (fun f hs => ?_)
      · cases Step.det_unique hd hs
      · cases Step.det_unique hd hs; exact hq
    · cases h

/-- **A configuration from which every run ends has a run that ends**, in its end. -/
private theorem Must.exists_end {S F : Type} {step : S → Trace.Config S F → Prop} {Q : F → Prop} {a : S}
    (h : Must step Q a) : ∃ f, Trace.Reach step a (.ended f) ∧ Q f := by
  induction h with
  | intro hstep hrun hend ih =>
    obtain ⟨x, hx⟩ := hstep
    cases x with
    | running a' => obtain ⟨f, hr, hq⟩ := ih a' hx; exact ⟨f, .cons hx hr, hq⟩
    | ended f => exact ⟨f, .ended hx, hend f hx⟩

/-- **Every run that ends, from a configuration from which every run ends in `Q`, ends in `Q`.** -/
private theorem Must.end_of_reach {S F : Type} {step : S → Trace.Config S F → Prop} {Q : F → Prop}
    {a : S} (hm : Must step Q a) {f : F} (hr : Trace.Reach step a (.ended f)) : Q f := by
  induction hm with
  | intro _ _ hend ih =>
    cases hr with
    | ended hs => exact hend _ hs
    | cons hs hr' => exact ih _ hs hr'

/-- **Every run ends in `Q` from a configuration a deterministic stretch leads to one from
which it does.** -/
theorem Must.of_detN_running {C : Calls Γ M} {Q : Final Γ → Prop} : ∀ (n : Nat)
    {a a' : Conf Γ env α}, a.detN Γ D root n = some (.running a') →
      Must (Step Γ M D C root) Q a' → Must (Step Γ M D C root) Q a
  | 0, _, _, h, hm => by
    simp only [Conf.detN, Option.some.injEq, Trace.Config.running.injEq] at h
    subst h; exact hm
  | n + 1, a, a', h, hm => by
    simp only [Conf.detN] at h
    split at h
    · next a₁ hd =>
      refine .intro ⟨_, .det hd⟩ (fun a'' hs => ?_) (fun f hs => ?_)
      · cases Step.det_unique hd hs; exact Must.of_detN_running n h hm
      · cases Step.det_unique hd hs
    · cases h
    · cases h

section
variable (Γ M) in
/-- A contract region's run from `a`, deterministic for `n` steps to the end `e`. -/
abbrev RegionDet (r : Region env α) (a : Conf Γ env α) (n : Nat) (e : Final Γ) : Prop :=
  a.detN Γ (Region.nestedDen Γ M r) (Root.spec : Root Γ M) n = some (.ended e)

/-- **A region whose run is deterministic and returns `v` has the value `v`.** -/
theorem Region.den_of_detN {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S} {args : List (Dyn Γ.I)}
    {a : Conf Γ env α} {n : Nat} {v : Dyn Γ.I} {s' : Γ.S} (ha : Conf.region? r ctx args = some a)
    (hn : RegionDet Γ M r a n (.done v s')) : Region.den Γ M r ctx args = .value v := by
  have hend : ∀ {e'}, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended e') →
      e' = .done v s' := fun hr => Run.end_of_detN n hn hr
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq
  split
  · next hm =>
    obtain ⟨f, hr, s'', hf⟩ := Must.exists_end hm.choose_spec
    subst hf
    cases hend hr
    rfl
  · next hm => exact absurd ⟨v, Must.of_detN n hn ⟨s', rfl⟩⟩ hm

/-- **A region whose run is deterministic and fails is undefined.** -/
theorem Region.den_failed_of_detN {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {a : Conf Γ env α} {n : Nat} {via : List Site} {q : Site} {c : Cause}
    (ha : Conf.region? r ctx args = some a) (hn : RegionDet Γ M r a n (.failed via q c)) :
    Region.den Γ M r ctx args = .undefined := by
  have hend : ∀ {e'}, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended e') →
      e' = .failed via q c := fun hr => Run.end_of_detN n hn hr
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq
  split
  · next hm =>
    obtain ⟨f, hr, s'', hf⟩ := Must.exists_end hm.choose_spec
    subst hf
    cases hend hr
  · rfl

/-- **A region one of whose runs blocks at a false assumption, and none of whose runs ends
unsupported, is undefined**, whatever its other runs end in. -/
theorem Region.den_undefined_of_blocked {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {a : Conf Γ env α} {q : Site} (ha : Conf.region? r ctx args = some a)
    (hr : Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended (.blocked q)))
    (hu : ∀ via q' w,
      ¬ Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended (.unsupported via q' w))) :
    Region.den Γ M r ctx args = .undefined := by
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨via, q', h⟩ := h; exact absurd h (hu via q' _)
  split
  · next h => obtain ⟨via, q', h⟩ := h; exact absurd h (hu via q' _)
  split
  · next hm =>
    obtain ⟨_, hs⟩ := Must.end_of_reach hm.choose_spec hr
    cases hs
  · rfl

/-- **A region whose run is deterministic and blocks at a false assumption is undefined.** -/
theorem Region.den_blocked_of_detN {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {a : Conf Γ env α} {n : Nat} {q : Site}
    (ha : Conf.region? r ctx args = some a) (hn : RegionDet Γ M r a n (.blocked q)) :
    Region.den Γ M r ctx args = .undefined :=
  Region.den_undefined_of_blocked ha (Run.of_detN n hn) fun _ _ _ hr => by
    cases Run.end_of_detN n hn hr

end

/-- **An activation whose run is deterministic to an end ends there**, under every call
reading. -/
theorem Ends.of_detN {C : Calls Γ M} {e : Entry Γ M} {a : Conf Γ env α} {n : Nat} {x : Final Γ}
    (ha : Conf.start? e.call e.state = some a)
    (hn : a.detN Γ (den Γ M) (.fn e.call e.state) n = some (.ended x)) : Ends Γ M C e x :=
  .inl ⟨a, ha, Run.of_detN n hn⟩

/-- **An activation whose run is deterministic to an end ends nowhere else.** -/
theorem Ends.eq_of_detN {C : Calls Γ M} {e : Entry Γ M} {a : Conf Γ env α} {n : Nat}
    {x y : Final Γ} (ha : Conf.start? e.call e.state = some a)
    (hn : a.detN Γ (den Γ M) (.fn e.call e.state) n = some (.ended x)) (h : Ends Γ M C e y) :
    y = x := by
  rcases h with ⟨a', ha', hr⟩ | ⟨ha', -⟩
  · rw [ha] at ha'
    cases ha'
    exact Run.end_of_detN n hn hr
  · rw [ha] at ha'
    cases ha'

/-- **An activation whose run is deterministic to an end ends there and nowhere else.** -/
theorem Ends.only_of_detN {e : Entry Γ M} {x : Final Γ} (n : Nat)
    (h : ∃ a, Conf.start? e.call e.state = some a ∧
      a.detN Γ (den Γ M) (.fn e.call e.state) n = some (.ended x)) (C : Calls Γ M) :
    Ends Γ M C e x ∧ ∀ y, Ends Γ M C e y → y = x :=
  let ⟨_, ha, hn⟩ := h
  ⟨Ends.of_detN ha hn, fun _ hy => Ends.eq_of_detN ha hn hy⟩

variable (Γ M) in
/-- `n` deterministic steps of a contract region's run from its start. -/
noncomputable def Region.detN (r : Region env α) (ctx : Ctx (Dyn Γ.I) Γ.S) (args : List (Dyn Γ.I))
    (n : Nat) : Option (Trace.Config (Conf Γ env α) (Final Γ)) :=
  (Conf.region? r ctx args : Option (Conf Γ env α)).bind
    (·.detN Γ (Region.nestedDen Γ M r) (Root.spec : Root Γ M) n)

/-- **A region whose run from its start is deterministic and returns `v` has the value `v`.** -/
theorem Region.den_of_run {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S} {args : List (Dyn Γ.I)}
    {n : Nat} {v : Dyn Γ.I} {s' : Γ.S}
    (h : Region.detN Γ M r ctx args n = some (.ended (.done v s'))) :
    Region.den Γ M r ctx args = .value v := by
  unfold Region.detN at h
  cases ha : (Conf.region? r ctx args : Option (Conf Γ env α)) with
  | none => rw [ha] at h; cases h
  | some a => rw [ha] at h; exact Region.den_of_detN ha h

/-- **A region whose run from its start is deterministic and fails is undefined.** -/
theorem Region.den_failed_of_run {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {n : Nat} {via : List Site} {q : Site} {c : Cause}
    (h : Region.detN Γ M r ctx args n = some (.ended (.failed via q c))) :
    Region.den Γ M r ctx args = .undefined := by
  unfold Region.detN at h
  cases ha : (Conf.region? r ctx args : Option (Conf Γ env α)) with
  | none => rw [ha] at h; cases h
  | some a => rw [ha] at h; exact Region.den_failed_of_detN ha h

/-- **A region whose run from its start is deterministic and blocks at a false assumption is
undefined.** -/
theorem Region.den_blocked_of_run {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {n : Nat} {q : Site}
    (h : Region.detN Γ M r ctx args n = some (.ended (.blocked q))) :
    Region.den Γ M r ctx args = .undefined := by
  unfold Region.detN at h
  cases ha : (Conf.region? r ctx args : Option (Conf Γ env α)) with
  | none => rw [ha] at h; cases h
  | some a => rw [ha] at h; exact Region.den_blocked_of_detN ha h

/-- **A region whose run is deterministic and ends unsupported is unsupported**, for the same
reason. -/
theorem Region.den_unsupported_of_detN {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {a : Conf Γ env α} {n : Nat} {via : List Site} {q : Site} {w : Why}
    (ha : Conf.region? r ctx args = some a) (hn : RegionDet Γ M r a n (.unsupported via q w)) :
    Region.den Γ M r ctx args = .unsupported w := by
  have hend : ∀ {e'}, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended e') →
      e' = .unsupported via q w := fun hr => Run.end_of_detN n hn hr
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq; rfl
  split
  · next h => obtain ⟨_, _, hq⟩ := h; cases hend hq; rfl
  · next h₁ h₂ =>
    cases w
    · exact absurd ⟨via, q, Run.of_detN n hn⟩ h₂
    · exact absurd ⟨via, q, Run.of_detN n hn⟩ h₁

/-- **A region whose run from its start is deterministic and ends unsupported is unsupported.** -/
theorem Region.den_unsupported_of_run {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {n : Nat} {via : List Site} {q : Site} {w : Why}
    (h : Region.detN Γ M r ctx args n = some (.ended (.unsupported via q w))) :
    Region.den Γ M r ctx args = .unsupported w := by
  unfold Region.detN at h
  cases ha : (Conf.region? r ctx args : Option (Conf Γ env α)) with
  | none => rw [ha] at h; cases h
  | some a => rw [ha] at h; exact Region.den_unsupported_of_detN ha h

/-- **A region from whose start every run ends, returning `v`, has the value `v`**, whatever
choices its runs make. -/
theorem Region.den_of_ends {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S} {args : List (Dyn Γ.I)}
    {a : Conf Γ env α} {v : Dyn Γ.I} (ha : Conf.region? r ctx args = some a)
    (hm : Must (Step Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec) (fun f => ∃ s, f = .done v s)
      a) : Region.den Γ M r ctx args = .value v := by
  have hends : ∀ y, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended y) →
      ∃ s, y = .done v s := fun _ hr => Must.end_of_reach hm hr
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨_, _, hq⟩ := h; obtain ⟨_, he⟩ := hends _ hq; cases he
  split
  · next h => obtain ⟨_, _, hq⟩ := h; obtain ⟨_, he⟩ := hends _ hq; cases he
  split
  · next hm' =>
    obtain ⟨f, hr, s'', hf⟩ := Must.exists_end hm'.choose_spec
    subst hf
    obtain ⟨_, he⟩ := hends _ hr
    cases he
    rfl
  · next hm' => exact absurd ⟨v, hm⟩ hm'

/-- **A region every run of which ends returning a value, two of them different ones, is
undefined.** -/
theorem Region.den_undefined_of_ends {r : Region env α} {ctx : Ctx (Dyn Γ.I) Γ.S}
    {args : List (Dyn Γ.I)} {a : Conf Γ env α} {v₁ v₂ : Dyn Γ.I} {s₁ s₂ : Γ.S}
    (ha : Conf.region? r ctx args = some a)
    (hends : ∀ y, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended y) →
      ∃ v s, y = .done v s)
    (h₁ : Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended (.done v₁ s₁)))
    (h₂ : Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a (.ended (.done v₂ s₂)))
    (hne : v₁ ≠ v₂) : Region.den Γ M r ctx args = .undefined := by
  rw [Region.den_eq, ha]
  simp only
  split
  · next h => obtain ⟨_, _, hq⟩ := h; obtain ⟨_, _, he⟩ := hends _ hq; cases he
  split
  · next h => obtain ⟨_, _, hq⟩ := h; obtain ⟨_, _, he⟩ := hends _ hq; cases he
  split
  · next hm =>
    obtain ⟨v, hv⟩ := hm
    obtain ⟨_, he₁⟩ := Must.end_of_reach hv h₁
    obtain ⟨_, he₂⟩ := Must.end_of_reach hv h₂
    cases he₁; cases he₂
    exact absurd rfl hne
  · rfl

/-! ## One arm of the deterministic step at a time

Equations for the arms of the deterministic step that proofs over the semantics' runs step
through rather than unfolding `Conf.det`: a literal, a loop invariant, an application, a
terminator, a point with no code, a rule's result, fault and exit, and a cell's read and write.
The other arms, such as a rule's rerun, a world update and a region's entry, have none here.
-/

/-- **A literal binds its value** and moves on. -/
theorem Conf.det_const {a : Conf Γ env α} {x : α} {d : ValDecl env} {c : Const} {v : Dyn Γ.I}
    (hr : a.top.run = none) (hc : a.top.code? = some (.insn (.const x d c)))
    (hv : const Γ M c = some v) : a.det Γ D root = some (.running (a.bindNext d.id v)) := by
  simp [Conf.det, hr, hc, hv]

/-- **A loop invariant binds `()`** and moves on: a run does not check it. -/
theorem Conf.det_loopInvariant {a : Conf Γ env α} {ins : Instruction env α}
    (hr : a.top.run = none) (hc : a.top.code? = some (.insn ins)) (hl : ins.isLoopInvariant = true) :
    a.det Γ D root = some (.running (a.bindNext ins.result.id ⟨Γ.unit, Γ.unitVal⟩)) := by
  cases ins with
  | const => cases hl
  | apply => simp [Conf.det, hr, hc, hl, Instruction.result]

/-- **An application starts its rule**, unless it is a loop invariant. -/
theorem Conf.det_apply {a : Conf Γ env α} {x : α} {d : ValDecl env} {isig : InsnSig env}
    {r : InsnRef env isig} {ta : TypeArgs env isig.scope} {args : Array ValId}
    {succs : Array Target.Raw} {regions : Array (Region env α)} {p : Paused Γ env α}
    (hr : a.top.run = none) (hc : a.top.code? = some (.insn (.apply x d r ta args succs regions)))
    (hn : (Instruction.apply x d r ta args succs regions).isLoopInvariant = false)
    (hp : startApp Γ a.top.vals (some d.id) r ta args succs regions = some p) :
    a.det Γ D root = some (.running { a with top := { a.top with run := some p } }) := by
  simp [Conf.det, hr, hc, hn, hp]

/-- **An application whose rule cannot start is ill-typed.** -/
theorem Conf.det_apply_none {a : Conf Γ env α} {x : α} {d : ValDecl env} {isig : InsnSig env}
    {r : InsnRef env isig} {ta : TypeArgs env isig.scope} {args : Array ValId}
    {succs : Array Target.Raw} {regions : Array (Region env α)}
    (hr : a.top.run = none) (hc : a.top.code? = some (.insn (.apply x d r ta args succs regions)))
    (hn : (Instruction.apply x d r ta args succs regions).isLoopInvariant = false)
    (hp : startApp Γ a.top.vals (some d.id) r ta args succs regions = none) :
    a.det Γ D root = some (.ended (.unsupported [] (a.site root) .illTyped)) := by
  simp [Conf.det, hr, hc, hn, hp]

/-- **A terminator starts its rule.** -/
theorem Conf.det_term {a : Conf Γ env α} {x : α} {isig : InsnSig env}
    {r : InsnRef env isig} {ta : TypeArgs env isig.scope} {args : Array ValId}
    {succs : Array Target.Raw} {regions : Array (Region env α)} {p : Paused Γ env α}
    (hr : a.top.run = none) (hc : a.top.code? = some (.term (.apply x r ta args succs regions)))
    (hp : startApp Γ a.top.vals none r ta args succs regions = some p) :
    a.det Γ D root = some (.running { a with top := { a.top with run := some p } }) := by
  simp [Conf.det, hr, hc, hp]

/-- **A terminator whose rule cannot start is ill-typed.** -/
theorem Conf.det_term_none {a : Conf Γ env α} {x : α} {isig : InsnSig env}
    {r : InsnRef env isig} {ta : TypeArgs env isig.scope} {args : Array ValId}
    {succs : Array Target.Raw} {regions : Array (Region env α)}
    (hr : a.top.run = none) (hc : a.top.code? = some (.term (.apply x r ta args succs regions)))
    (hp : startApp Γ a.top.vals none r ta args succs regions = none) :
    a.det Γ D root = some (.ended (.unsupported [] (a.site root) .illTyped)) := by
  simp [Conf.det, hr, hc, hp]

/-- **A point with no code is ill-typed.** -/
theorem Conf.det_code_none {a : Conf Γ env α} (hr : a.top.run = none) (hc : a.top.code? = none) :
    a.det Γ D root = some (.ended (.unsupported [] (a.site root) .illTyped)) := by
  simp [Conf.det, hr, hc]

/-- **A rule's result is bound** and control moves on. -/
theorem Conf.det_ret {a : Conf Γ env α} {p : Paused Γ env α} {x : Res Γ.I p.shape.ret}
    {d : ValId} (hr : a.top.run = some p) (ht : p.tree = .ret x) (hd : p.dst = some d) :
    a.det Γ D root = some (.running (a.bindNext d (Res.dyn p.shape.ret x))) := by
  simp [Conf.det, hr, ht, hd]

/-- **A rule's fault ends the run** by its polarity. -/
theorem Conf.det_fault {a : Conf Γ env α} {p : Paused Γ env α} {f : Fault}
    (hr : a.top.run = some p) (ht : p.tree = .stop (.fault f)) :
    a.det Γ D root = some (.ended (End.ofFault (a.site root) f)) := by
  simp [Conf.det, hr, ht]

/-- **A rule's exit along a successor transfers** the top frame there. -/
theorem Conf.det_exit {a : Conf Γ env α} {p : Paused Γ env α}
    {e : Exit Γ.I p.shape.succs} {k : Target.Raw} (hr : a.top.run = some p)
    (ht : p.tree = .stop (.jump (.exit e))) (hk : p.succs[(Exit.flat e).1]? = some k) :
    a.det Γ D root = some (a.transfer (.unsupported [] (a.site root) .illTyped) (a.exit Γ D root) k
      (Exit.flat e).2) := by
  simp [Conf.det, hr, ht, hk]

/-- **A read of a cell that holds a value of its tag** resumes the rule with it. -/
theorem Conf.det_getCell {a : Conf Γ env α} {p : Paused Γ env α} {t : Ty} {l : Nat}
    {k : Γ.I t → Shape.CTree Γ.I Γ.W p.shape (Γ.StOf p.key)}
    (hr : a.top.run = some p) (ht : p.tree = .vis (.inl (.get t l)) k) {w : Dyn Γ.I}
    (hc : a.cur.cells l = some w) (hw : w.1 = t) :
    a.det Γ D root = some (.running (a.resume p (k (Dyn.as w hw)))) := by
  simp [Conf.det, hr, ht, Conf.cell?, hc, hw]

/-- **A write of a cell that holds a value of its tag**, in a function's body outside the
bracket, stores the value and resumes the rule. -/
theorem Conf.det_setCell {a : Conf Γ env α} {p : Paused Γ env α} {t : Ty} {l : Nat} {x : Γ.I t}
    {k : Unit → Shape.CTree Γ.I Γ.W p.shape (Γ.StOf p.key)}
    (hr : a.top.run = some p) (ht : p.tree = .vis (.inl (.set t l x)) k) (hroot : root.isFn = true)
    (hd : a.depth = 0) {w : Dyn Γ.I} (hc : a.now.cells l = some w) (hw : w.1 = t) :
    a.det Γ D root = some (.running ((a.store t l x).resume p (k ()))) := by
  simp [Conf.det, hr, ht, Conf.direct, hroot, hd, Conf.cell?, Conf.cur, hc, hw]

/-! ## Scripted runs

A run whose deterministic stretches the kernel evaluates, and whose calls a script answers: the
configuration some deterministic steps into an activation (`Entry.at`), the call it makes next
(`Conf.nextCall?`), and the configuration a completed call resumes (`Conf.resumeCall?`).  Each is
a function, so that the kernel evaluates it, and the lemmas below turn their values into steps. -/

/-- A configuration with no code, in the state `s`: what `Entry.at` falls back to. -/
def Conf.idle (s : Γ.S) : Conf Γ env α :=
  ⟨⟨#[], none, ⟨Label.exit, 0⟩, fun _ => none, none⟩, [], s, s, 0⟩

/-- The configuration `n` deterministic steps into the activation of `e`, if they lead to one. -/
noncomputable def Entry.at (e : Entry Γ M) (n : Nat) : Conf Γ env α :=
  match Conf.start? e.call e.state with
  | some a =>
    match a.detN Γ (den Γ M) (.fn e.call e.state) n with
    | some (.running a') => a'
    | _ => Conf.idle e.state
  | none => Conf.idle e.state

/-- Where `n` deterministic steps into the activation of `e` lead. -/
noncomputable def Entry.detN (e : Entry Γ M) (n : Nat) :
    Option (Trace.Config (Conf Γ env α) (Final Γ)) :=
  match Conf.start? e.call e.state with
  | some a => a.detN Γ (den Γ M) (.fn e.call e.state) n
  | none => none

/-- **The activation of `e` reaches the configuration `n` deterministic steps into it.** -/
theorem Entry.reach_at {C : Calls Γ M} {e : Entry Γ M} (n : Nat)
    (h : e.detN n = some (.running (e.at n))) :
    ∃ a₀, Conf.start? e.call e.state = some a₀ ∧
      Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running (e.at n)) := by
  unfold Entry.detN at h
  split at h
  · next a ha => exact ⟨a, ha, Run.of_detN n h⟩
  · cases h

/-- **The activation of `e` ends where `n` deterministic steps into it end.** -/
theorem Entry.ends_of_detN {C : Calls Γ M} {e : Entry Γ M} {x : Final Γ} (n : Nat)
    (h : e.detN n = some (.ended x)) : Ends Γ M C e x := by
  unfold Entry.detN at h
  split at h
  · next a ha => exact Ends.of_detN ha h
  · cases h

/-- **The activation of `e` ends where `n` deterministic steps into it end, and nowhere else.** -/
theorem Entry.ends_only {e : Entry Γ M} {x : Final Γ} (n : Nat) (h : e.detN n = some (.ended x))
    (C : Calls Γ M) : Ends Γ M C e x ∧ ∀ y, Ends Γ M C e y → y = x := by
  unfold Entry.detN at h
  split at h
  · next a ha => exact Ends.only_of_detN n ⟨a, ha, h⟩ C
  · cases h

/-- The call `a` makes next, if it makes one outside a bracket with its `requires` clauses
holding. -/
noncomputable def Conf.nextCall? (D : Den Γ env α) (root : Root Γ M) (a : Conf Γ env α) :
    Option (Invocation Γ M) :=
  match root.isFn, a.depth, a.top.run with
  | true, 0, some p =>
    match p.tree with
    | .vis (.inl (.call sig idx cap args)) _ =>
      match resolve Γ M a.now sig idx cap args with
      | some ⟨c, _⟩ =>
        match preVerdict Γ D c a.now with
        | .ok => some c
        | _ => none
      | none => none
    | _ => none
  | _, _, _ => none

/-- The call `a` makes next is one it is making. -/
theorem Conf.calling_of_nextCall? {a : Conf Γ env α} {c : Invocation Γ M}
    (h : a.nextCall? D root = some c) : a.Calling Γ M D root c := by
  unfold Conf.nextCall? at h
  split at h
  · next p hroot hd hrun =>
    split at h
    · next sig idx cap args k ht =>
      split at h
      · next c' hc hres =>
        split at h
        · next hpre =>
          cases h
          exact ⟨hroot, hd, p, sig, idx, cap, args, k, hc, hrun, ht, hres, hpre⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The configuration a call `a` makes resumes** with the reply's value `v` in the state `s'`. -/
noncomputable def Conf.resumeCall? (a : Conf Γ env α) (v : Dyn Γ.I) (s' : Γ.S) :
    Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.call sig _ _ _)) k =>
      if h : v.1 = sig.2 then some ({ a with now := s' }.resume p (k (Dyn.as v h))) else none
    | _ => none
  | none => none

/-- **A completed call resumes its caller.** -/
theorem Step.of_call_done {C : Calls Γ M} {a a' : Conf Γ env α} {c : Invocation Γ M}
    (h : a.nextCall? D root = some c) {v : Γ.I c.ret} {s' : Γ.S}
    (hC : C c a.now (.ends (.done v s')))
    (hr : a.resumeCall? ⟨c.ret, v⟩ s' = some a') : Step Γ M D C root a (.running a') := by
  obtain ⟨hroot, hd, p, sig, idx, cap, args, k, hc, hrun, ht, hres, hpre⟩ :=
    Conf.calling_of_nextCall? h
  have hstep := Step.call (D := D) (C := C) (root := root) (.ends (.done v s')) hrun ht hroot hd
    hres hpre hC
  unfold Conf.resumeCall? at hr
  rw [hrun] at hr
  simp only [ht, hc, ↓reduceDIte, Option.some.injEq] at hr
  subst hr
  exact hstep

/-- **A call that does not complete ends its caller**, one call site longer. -/
theorem Step.of_call_end {C : Calls Γ M} {a : Conf Γ env α} {c : Invocation Γ M}
    (h : a.nextCall? D root = some c) {o : Reply Γ M c} {e : Final Γ} (hC : C c a.now o)
    (ho : o.lift (a.site root) = some e) : Step Γ M D C root a (.ended e) := by
  obtain ⟨hroot, hd, p, sig, idx, cap, args, k, hc, hrun, ht, hres, hpre⟩ :=
    Conf.calling_of_nextCall? h
  have hstep := Step.call (D := D) (C := C) (root := root) o hrun ht hroot hd hres hpre hC
  rcases o with o | w
  · cases o <;> simp only [Reply.lift, End.lift, Option.some.injEq, reduceCtorEq] at ho <;>
      subst ho <;> exact hstep
  · simp only [Reply.lift, Option.some.injEq] at ho
    subst ho
    exact hstep

/-- **A run that ends passes through every configuration a deterministic stretch reaches.** -/
theorem Run.ends_after_detN {C : Calls Γ M} : ∀ (n : Nat) {a a' : Conf Γ env α} {y : Final Γ},
    a.detN Γ D root n = some (.running a') → Run Γ M D C root a (.ended y) →
      Run Γ M D C root a' (.ended y)
  | 0, a, a', y, h, hr => by
    simp only [Conf.detN, Option.some.injEq, Trace.Config.running.injEq] at h
    subst h; exact hr
  | n + 1, a, a', y, h, hr => by
    simp only [Conf.detN] at h
    split at h
    · next a₁ hd =>
      cases hr with
      | ended hs => cases Step.det_unique hd hs
      | cons hs hr' =>
        cases Step.det_unique hd hs
        exact Run.ends_after_detN n h hr'
    · cases h
    · cases h

/-- A configuration that makes a call next has no deterministic step. -/
private theorem Conf.det_of_nextCall? {a : Conf Γ env α} {c : Invocation Γ M}
    (h : a.nextCall? D root = some c) : a.det Γ D root = none :=
  (Conf.calling_of_nextCall? h).det

/-- **A step from a configuration making a call** is the call reading's reply: a completion
resumes the caller, any other reply ends it. -/
theorem Step.call_inv {C : Calls Γ M} {a : Conf Γ env α} {c : Invocation Γ M}
    {x : Trace.Config (Conf Γ env α) (Final Γ)} (h : a.nextCall? D root = some c)
    (hs : Step Γ M D C root a x) :
    ∃ o, C c a.now o ∧
      ((∃ v s' a', o = .ends (.done v s') ∧ a.resumeCall? ⟨c.ret, v⟩ s' = some a' ∧
          x = .running a') ∨
        ∃ e, o.lift (a.site root) = some e ∧ x = .ended e) := by
  obtain ⟨_, _, p, sig, idx, cap, args, k, hc, hrun, ht, hres, _⟩ := Conf.calling_of_nextCall? h
  cases hs with
  | det h' => rw [Conf.det_of_nextCall? h] at h'; cases h'
  | choose _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | new _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | bind _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | any _ h₁ h₂ _ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | anyState _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
  | call o h₁ h₂ _ _ h₅ _ h₇ =>
    rw [hrun] at h₁
    cases h₁
    rw [ht] at h₂
    cases h₂
    rw [hres] at h₅
    cases h₅
    refine ⟨o, h₇, ?_⟩
    cases o with
    | ends o =>
      cases o with
      | done v s' =>
        refine .inl ⟨v, s', _, rfl, ?_, rfl⟩
        simp [Conf.resumeCall?, hrun, ht, hc]
      | _ => exact .inr ⟨_, rfl, rfl⟩
    | unread => exact .inr ⟨_, rfl, rfl⟩

/-- **A run that ends from a configuration that makes a call** takes the call reading's end
first: a completion resumes the caller, any other end ends it. -/
theorem Run.call_inv {C : Calls Γ M} {a : Conf Γ env α} {c : Invocation Γ M} {y : Final Γ}
    (h : a.nextCall? D root = some c) (hr : Run Γ M D C root a (.ended y)) :
    ∃ o, C c a.now o ∧
      ((∃ v s' a', o = .ends (.done v s') ∧ a.resumeCall? ⟨c.ret, v⟩ s' = some a' ∧
          Run Γ M D C root a' (.ended y)) ∨ o.lift (a.site root) = some y) := by
  cases hr with
  | ended hs =>
    obtain ⟨o, hC, h | ⟨e, he, hx⟩⟩ := Step.call_inv h hs
    · obtain ⟨_, _, _, _, _, hx⟩ := h; cases hx
    · cases hx; exact ⟨o, hC, .inr he⟩
  | cons hs hr' =>
    obtain ⟨o, hC, ⟨v, s', a', ho, hres', hx⟩ | ⟨e, _, hx⟩⟩ := Step.call_inv h hs
    · cases hx; exact ⟨o, hC, .inl ⟨v, s', _, ho, hres', hr'⟩⟩
    · cases hx

/-! ## Binders -/

/-- The configuration `n` deterministic steps from `a`, or `a` where they do not lead to one. -/
noncomputable def Conf.after (D : Den Γ env α) (root : Root Γ M) (n : Nat) (a : Conf Γ env α) :
    Conf Γ env α :=
  match a.detN Γ D root n with
  | some (.running a') => a'
  | _ => a

/-- `n + 1` deterministic steps: one, then `n`. -/
private theorem Conf.detN_succ (n : Nat) (a : Conf Γ env α) :
    a.detN Γ D root (n + 1) =
      match a.det Γ D root with
      | some (.running a') => a'.detN Γ D root n
      | some (.ended e) => some (.ended e)
      | none => none := rfl

/-- **A deterministic stretch extended by one deterministic step.** -/
theorem Conf.detN_succ_of : ∀ (n : Nat) {a a' : Conf Γ env α}
    {x : Trace.Config (Conf Γ env α) (Final Γ)},
    a.detN Γ D root n = some (.running a') → a'.det Γ D root = some x →
      a.detN Γ D root (n + 1) = some x
  | 0, a, a', x, h, hd => by
    simp only [Conf.detN, Option.some.injEq, Trace.Config.running.injEq] at h
    subst h
    rw [Conf.detN_succ, hd]
    cases x <;> rfl
  | n + 1, a, a', x, h, hd => by
    rw [Conf.detN_succ] at h ⊢
    cases hda : a.det Γ D root with
    | none => rw [hda] at h; cases h
    | some y =>
      rw [hda] at h
      cases y with
      | running a₁ => exact Conf.detN_succ_of n h hd
      | ended e => cases h

/-- **Two deterministic stretches, one after the other.** -/
theorem Conf.detN_trans : ∀ (n : Nat) {m : Nat} {a a' : Conf Γ env α}
    {x : Trace.Config (Conf Γ env α) (Final Γ)},
    a.detN Γ D root n = some (.running a') → a'.detN Γ D root m = some x →
      a.detN Γ D root (n + m) = some x
  | 0, m, a, a', x, h, h' => by
    simp only [Conf.detN, Option.some.injEq, Trace.Config.running.injEq] at h
    subst h; rw [Nat.zero_add]; exact h'
  | n + 1, m, a, a', x, h, h' => by
    rw [Nat.add_right_comm, Conf.detN_succ]
    rw [Conf.detN_succ] at h
    cases hda : a.det Γ D root with
    | none => rw [hda] at h; cases h
    | some y =>
      rw [hda] at h
      cases y with
      | running a₁ => exact Conf.detN_trans n h h'
      | ended e => cases h

/-- The universal the top frame's rule asks for next, of a region from an integer or a string
index to the Booleans: its region, whether it is strict, and its index's sort. -/
def Conf.quant? (a : Conf Γ env α) : Option (Region env α × Bool × IndexSort) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inr (.quant slot strict)) _ =>
      match IndexSort.of? Γ (p.shape.regions.get slot) with
      | some s => (p.regions[slot.val]?).map (·, strict, s.1)
      | none => none
    | _ => none
  | none => none

omit [base ≼ env] in
/-- **The universal `a` asks for next**: its rule's request, at a slot from an index of the sort
`s` to the Booleans, and the region there. -/
private theorem Conf.quant?_spec {a : Conf Γ env α} {r : Region env α} {strict : Bool}
    {s : IndexSort} (h : a.quant? = some (r, strict, s)) :
    ∃ p slot k hs, a.top.run = some p ∧ p.tree = .vis (.inr (.quant slot strict)) k ∧
      IndexSort.of? Γ (p.shape.regions.get slot) = some ⟨s, hs⟩ ∧ p.regions[slot.val]? = some r := by
  unfold Conf.quant? at h
  split at h
  · next p hrun =>
    split at h
    · next slot strict' k ht =>
      split at h
      · next s' hof =>
        cases hr : p.regions[slot.val]? with
        | none => rw [hr] at h; cases h
        | some r' =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨p, slot, k, s'.2, hrun, ht, hof, hr⟩
      · cases h
    · cases h
  · cases h

/-- **A strict universal with an index at which its body is undefined fails the step that asks
for it**, for its domain. -/
theorem Conf.det_quant_undefined {a : Conf Γ env α} {r : Region env α} {strict : Bool}
    {s : IndexSort} (h : a.quant? = some (r, strict, s))
    (hq : quantVal Γ strict (fun x : s.Vals Γ => D r a.binderCtx [s.val Γ x]) = .undefined) :
    a.det Γ D root = some (.ended (.failed [] (a.site root) .domain)) := by
  obtain ⟨p, slot, k, hs, hrun, ht, hof, hr⟩ := Conf.quant?_spec h
  simp only [Conf.binderCtx] at hq
  simp only [Conf.det, hrun, ht, hof, hr, hq]

open Classical in
/-- **A strict universal whose body is undefined at some index**, and unsupported at none, is
undefined: an index at which the body's run blocks at a false assumption is one. -/
theorem quantVal_strict_undefined {X : Type} {f : X → SpecVal (Dyn Γ.I)}
    (h : ∃ i, f i = .undefined) (hu : ∀ i w, SpecVal.bool Γ (f i) ≠ .unsupported w) :
    quantVal Γ true f = .undefined := by
  obtain ⟨i, hi⟩ := h
  have hb : ¬ ∀ i, SpecVal.bool Γ (f i) = .value true ∨ SpecVal.bool Γ (f i) = .value false :=
    fun hall => by rcases hall i with h | h <;> rw [hi] at h <;> cases h
  unfold quantVal
  simp only [hu, exists_false, ↓reduceIte, hb]

open Classical in
/-- **A tolerant universal whose body is unsupported at no index** is true unless the body is
false at some index: an index where the body is undefined is ignored. -/
theorem quantVal_tolerant {X : Type} {f : X → SpecVal (Dyn Γ.I)}
    (hu : ∀ i w, SpecVal.bool Γ (f i) ≠ .unsupported w) :
    quantVal Γ false f = .value (decide (¬ ∃ i, SpecVal.bool Γ (f i) = .value false)) := by
  unfold quantVal
  simp only [hu, exists_false, ↓reduceIte, Bool.false_eq_true]

open Classical in
/-- **A universal whose body is unsupported at every index**, for the same reason, a value that is
not a Boolean among them, is unsupported. -/
theorem quantVal_unsupported {strict : Bool} {X : Type} [Nonempty X] {f : X → SpecVal (Dyn Γ.I)}
    {w : Why} (h : ∀ i, SpecVal.bool Γ (f i) = .unsupported w) :
    quantVal Γ strict f = .unsupported w := by
  unfold quantVal
  cases w <;> simp [h]

/-- **A universal that is unsupported ends the step that asks for it unsupported.** -/
theorem Conf.det_quant_unsupported {a : Conf Γ env α} {r : Region env α} {strict : Bool}
    {s : IndexSort} {w : Why} (h : a.quant? = some (r, strict, s))
    (hq : quantVal Γ strict (fun x : s.Vals Γ => D r a.binderCtx [s.val Γ x]) = .unsupported w) :
    a.det Γ D root = some (.ended (.unsupported [] (a.site root) w)) := by
  obtain ⟨p, slot, k, hs, hrun, ht, hof, hr⟩ := Conf.quant?_spec h
  simp only [Conf.binderCtx] at hq
  simp only [Conf.det, hrun, ht, hof, hr, hq]

/-! ## Calls whose `requires` clauses do not hold -/

/-- The typed call the top frame's rule asks for next, outside a bracket. -/
def Conf.callee? (root : Root Γ M) (a : Conf Γ env α) : Option (Invocation Γ M) :=
  match root.isFn, a.depth, a.top.run with
  | true, 0, some p =>
    match p.tree with
    | .vis (.inl (.call sig idx cap args)) _ => (resolve Γ M a.now sig idx cap args).map (·.1)
    | _ => none
  | _, _, _ => none

/-- **The step of a call** is its `requires` verdict's: none when the clauses hold, where the
call reading replies; else the caller's end at the call. -/
theorem Conf.det_callee {a : Conf Γ env α} {c : Invocation Γ M} (h : a.callee? root = some c) :
    a.det Γ D root = match preVerdict Γ D c a.now with
      | .ok => none
      | .fails k => some (.ended (.failed [] (a.site root) (.requires k)))
      | .unsupported w => some (.ended (.unsupported [] (a.site root) w)) := by
  unfold Conf.callee? at h
  split at h
  · next p hroot hd hrun =>
    split at h
    · next sig idx cap args k' ht =>
      cases hres : resolve Γ M a.now sig idx cap args with
      | none => rw [hres] at h; cases h
      | some r =>
        obtain ⟨c', hc⟩ := r
        rw [hres] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Conf.det, hrun, ht, Conf.direct, hroot, hd, BEq.rfl, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, sigless_of_resolve hres, hres]
        cases preVerdict Γ D c' a.now <;> rfl
    · cases h
  · cases h

/-- **A call whose `requires` clause `k` fails** ends its caller failed at the call. -/
theorem Conf.det_call_fails {a : Conf Γ env α} {c : Invocation Γ M} {k : Nat}
    (h : a.callee? root = some c) (hv : preVerdict Γ D c a.now = .fails k) :
    a.det Γ D root = some (.ended (.failed [] (a.site root) (.requires k))) := by
  rw [Conf.det_callee h, hv]

/-! ## Binders with a value -/

open Classical in
/-- **A strict universal whose body is a Boolean at every index** is the classical universal. -/
theorem quantVal_strict_bools {X : Type} {f : X → SpecVal (Dyn Γ.I)} {b : X → Bool}
    (h : ∀ i, f i = .value ⟨Γ.bool, Γ.ofBool (b i)⟩) :
    quantVal Γ true f = .value (decide (∀ i, b i = true)) := by
  obtain rfl : f = fun i => .value ⟨Γ.bool, Γ.ofBool (b i)⟩ := funext h
  unfold quantVal
  simp only [SpecVal.bool_ofBool, reduceCtorEq, exists_false, ↓reduceIte, SpecVal.value.injEq]
  have hb : ∀ i, b i = true ∨ b i = false := fun i => Bool.eq_false_or_eq_true (b i)
  simp only [hb, implies_true, ↓reduceIte]

/-- Where the top frame's rule resumes after its universal with the Boolean `b`. -/
def Conf.resumeQuant? (a : Conf Γ env α) (b : Bool) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inr (.quant slot _)) k =>
      match IndexSort.of? Γ (p.shape.regions.get slot) with
      | some ⟨_, h⟩ => some (a.resume p (k (Dyn.as ⟨Γ.bool, Γ.ofBool b⟩ (congrArg Prod.snd h).symm)))
      | none => none
    | _ => none
  | none => none

/-- **A universal with a value resumes the rule that asks for it.** -/
theorem Conf.det_quant_value {a a' : Conf Γ env α} {r : Region env α} {strict b : Bool}
    {s : IndexSort} (h : a.quant? = some (r, strict, s))
    (hq : quantVal Γ strict (fun x : s.Vals Γ => D r a.binderCtx [s.val Γ x]) = .value b)
    (hr : a.resumeQuant? b = some a') : a.det Γ D root = some (.running a') := by
  obtain ⟨p, slot, k, hs, hrun, ht, hof, hreg⟩ := Conf.quant?_spec h
  unfold Conf.resumeQuant? at hr
  simp only [hrun, ht, hof, Option.some.injEq] at hr
  subst hr
  simp only [Conf.binderCtx] at hq
  simp only [Conf.det, hrun, ht, hof, hreg, hq]

/-! ## Equalities

The relation answers an equality of two values classically, so the kernel cannot evaluate its
answer; a run is evaluated up to it (`Conf.eq?`), and its answer is the truth of the equality,
proved apart (`Conf.det_eq`). -/

/-- The values whose equality the top frame's rule asks next, with their tag. -/
def Conf.eq? (a : Conf Γ env α) : Option ((t : Ty) × Γ.I t × Γ.I t) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inr (.eq t x y)) _ => some ⟨t, x, y⟩
    | _ => none
  | none => none

omit [base ≼ env] in
/-- **The equality `a` asks next**: its rule's request. -/
private theorem Conf.eq?_spec {a : Conf Γ env α} {t : Ty} {x y : Γ.I t} (h : a.eq? = some ⟨t, x, y⟩) :
    ∃ p k, a.top.run = some p ∧ p.tree = .vis (.inr (.eq t x y)) k := by
  unfold Conf.eq? at h
  split at h
  · next p hrun =>
    split at h
    · next k ht => cases h; exact ⟨p, k, hrun, ht⟩
    · cases h
  · cases h

/-- Where the top frame's rule resumes after its equality with the Boolean `b`. -/
def Conf.resumeEq? (a : Conf Γ env α) (b : Bool) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inr (.eq ..)) k => some (a.resume p (k b))
    | _ => none
  | none => none

open Classical in
/-- **An equality resumes the rule that asks it with its truth value.** -/
theorem Conf.det_eq {a a' : Conf Γ env α} {t : Ty} {x y : Γ.I t} {b : Bool}
    (h : a.eq? = some ⟨t, x, y⟩) (hb : x = y ↔ b = true) (hr : a.resumeEq? b = some a') :
    a.det Γ D root = some (.running a') := by
  obtain ⟨p, k, hrun, ht⟩ := Conf.eq?_spec h
  unfold Conf.resumeEq? at hr
  simp only [hrun, ht, Option.some.injEq] at hr
  subst hr
  cases b
  · simp only [Conf.det, hrun, ht, decide_eq_false fun hxy => Bool.false_ne_true (hb.mp hxy)]
  · simp only [Conf.det, hrun, ht, decide_eq_true (hb.mpr rfl)]

/-! ## Inverting runs

What a run can do from a configuration: pass the end of a deterministic stretch, wait at a call
for a reply, take a free location at a new cell.  The link's premises speak of the calls a root
makes, and these lemmas enumerate them: no configuration of a deterministic stretch makes a call,
since each has a deterministic step. -/

/-- **A run to a configuration making a call passes the end of a deterministic stretch.** -/
theorem Run.calling_after_detN {C : Calls Γ M} : ∀ (n : Nat) {a a₁ b : Conf Γ env α}
    {c : Invocation Γ M}, a.detN Γ D root n = some (.running a₁) →
      Run Γ M D C root a (.running b) → b.Calling Γ M D root c → Run Γ M D C root a₁ (.running b)
  | 0, a, a₁, b, c, h, hr, _ => by
    simp only [Conf.detN, Option.some.injEq, Trace.Config.running.injEq] at h
    subst h; exact hr
  | n + 1, a, a₁, b, c, h, hr, hc => by
    rw [Conf.detN_succ] at h
    cases hda : a.det Γ D root with
    | none => rw [hda] at h; cases h
    | some y =>
      rw [hda] at h
      cases y with
      | ended e => cases h
      | running a' =>
        cases hr with
        | refl => rw [hc.det] at hda; cases hda
        | cons hs hr' =>
          cases Step.det_unique hda hs
          exact Run.calling_after_detN n h hr' hc

/-- **A deterministic stretch to an end makes no call.** -/
theorem Run.not_calling_of_detN {C : Calls Γ M} : ∀ (n : Nat) {a b : Conf Γ env α} {e : Final Γ}
    {c : Invocation Γ M}, a.detN Γ D root n = some (.ended e) →
      Run Γ M D C root a (.running b) → ¬ b.Calling Γ M D root c
  | 0, _, _, _, _, h, _, _ => by simp [Conf.detN] at h
  | n + 1, a, b, e, c, h, hr, hc => by
    rw [Conf.detN_succ] at h
    cases hda : a.det Γ D root with
    | none => rw [hda] at h; cases h
    | some y =>
      rw [hda] at h
      cases hr with
      | refl => rw [hc.det] at hda; cases hda
      | cons hs hr' =>
        cases y with
        | ended e' => cases Step.det_unique hda hs
        | running a' =>
          cases Step.det_unique hda hs
          exact Run.not_calling_of_detN n h hr' hc

/-- A configuration making a call makes the call it makes next. -/
theorem Conf.Calling.nextCall? {a : Conf Γ env α} {c : Invocation Γ M}
    (h : a.Calling Γ M D root c) : a.nextCall? D root = some c := by
  obtain ⟨hroot, hd, p, sig, idx, cap, args, k, hc, hrun, ht, hres, hpre⟩ := h
  unfold Conf.nextCall?
  rw [hroot, hd, hrun]
  simp only [ht, hres, hpre]

/-- **A run from a configuration making a call** stays there, or continues from where a completed
call resumes it. -/
theorem Run.call_inv_running {C : Calls Γ M} {a b : Conf Γ env α} {c : Invocation Γ M}
    (h : a.nextCall? D root = some c) (hr : Run Γ M D C root a (.running b)) :
    b = a ∨ ∃ v s' a', C c a.now (.ends (.done v s')) ∧ a.resumeCall? ⟨c.ret, v⟩ s' = some a' ∧
      Run Γ M D C root a' (.running b) := by
  cases hr with
  | refl => exact .inl rfl
  | cons hs hr' =>
    obtain ⟨o, hC, ⟨v, s', a', rfl, hres, hx⟩ | ⟨e, _, hx⟩⟩ := Step.call_inv h hs
    · cases hx; exact .inr ⟨v, s', _, hC, hres, hr'⟩
    · cases hx

/-- Whether the top frame's rule asks for a new cell next. -/
def Conf.newReq (a : Conf Γ env α) : Bool :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.new _ _)) _ => true
    | _ => false
  | none => false

/-- Where the top frame's rule resumes after its new cell takes the location `l`. -/
def Conf.newAt? (a : Conf Γ env α) (l : Nat) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.new t v)) k =>
      some ({ a with now := { a.now with
        cells := fun l' => if l' = l then some ⟨t, v⟩ else a.now.cells l' } }.resume p
          (k (⟨⟨l, trivial⟩⟩ : Ref Exec.Run (Γ.I t))))
    | _ => none
  | none => none

/-- A configuration making a call asks for no new cell. -/
theorem Conf.Calling.newReq {a : Conf Γ env α} {c : Invocation Γ M}
    (h : a.Calling Γ M D root c) : a.newReq = false := by
  obtain ⟨_, _, p, sig, idx, cap, args, k, _, hrun, ht, _, _⟩ := h
  simp [Conf.newReq, hrun, ht]

/-- **A new cell with no place the allocator allows is declined**, in a function's body outside
the bracket. -/
theorem Conf.det_new_full {a : Conf Γ env α} (hn : a.newReq = true) (hroot : root.isFn = true)
    (hd : a.depth = 0) (hfree : ¬ ∃ l, Γ.fresh a.now l) :
    a.det Γ D root = some (.ended (.unsupported [] (a.site root) .declined)) := by
  unfold Conf.newReq at hn
  split at hn
  · next p hrun =>
    split at hn
    · next t v k ht => simp [Conf.det, hrun, ht, Conf.direct, hroot, hd, hfree]
    · cases hn
  · cases hn

/-- **A step of a function's body at a new cell**, outside the bracket: the new cell where the
allocator allows, or, where it allows nowhere, the declined end. -/
theorem Step.new_inv {C : Calls Γ M} {a : Conf Γ env α} {x : Trace.Config (Conf Γ env α) (Final Γ)}
    (hn : a.newReq = true) (hroot : root.isFn = true) (hd : a.depth = 0)
    (hs : Step Γ M D C root a x) :
    (∃ l a', Γ.fresh a.now l ∧ a.newAt? l = some a' ∧ x = .running a') ∨
      x = .ended (.unsupported [] (a.site root) .declined) := by
  unfold Conf.newReq at hn
  split at hn
  · next p hrun =>
    split at hn
    · next t v k ht =>
      cases hs with
      | det h =>
        by_cases hfree : ∃ l, Γ.fresh a.now l
        · simp [Conf.det, hrun, ht, Conf.direct, hroot, hd, hfree] at h
        · simp only [Conf.det, hrun, ht, Conf.direct, hroot, hd, hfree, BEq.rfl, Bool.and_self,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          exact .inr h.symm
      | new l h₁ h₂ _ _ h₅ =>
        rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
        exact .inl ⟨l, _, h₅, by simp [Conf.newAt?, hrun, ht], rfl⟩
      | choose _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | bind _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | any _ h₁ h₂ _ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | anyState _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | call _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
    · cases hn
  · cases hn

/-- **A new cell where the allocator allows is a step** of a function's body, outside the
bracket. -/
theorem Step.of_newAt? {C : Calls Γ M} {a a' : Conf Γ env α} {l : Nat}
    (hroot : root.isFn = true) (hd : a.depth = 0) (hl : Γ.fresh a.now l)
    (ha : a.newAt? l = some a') : Step Γ M D C root a (.running a') := by
  unfold Conf.newAt? at ha
  split at ha
  · next p hrun =>
    split at ha
    · next t v k ht =>
      cases ha
      exact .new l hrun ht hroot hd hl
    · cases ha
  · cases ha

/-- **A run of a function's body from a new cell**, outside the bracket, stays there, continues
from a place the allocator allows, or is declined. -/
theorem Run.new_inv {C : Calls Γ M} {a : Conf Γ env α} {x : Trace.Config (Conf Γ env α) (Final Γ)}
    (hn : a.newReq = true) (hroot : root.isFn = true) (hd : a.depth = 0)
    (hr : Run Γ M D C root a x) :
    x = .running a ∨ (∃ l a', Γ.fresh a.now l ∧ a.newAt? l = some a' ∧ Run Γ M D C root a' x) ∨
      x = .ended (.unsupported [] (a.site root) .declined) := by
  cases hr with
  | refl => exact .inl rfl
  | ended hs =>
    rcases Step.new_inv hn hroot hd hs with ⟨_, _, _, _, hx⟩ | hx
    · cases hx
    · exact .inr (.inr hx)
  | cons hs hr' =>
    rcases Step.new_inv hn hroot hd hs with ⟨l, a', hl, ha', hx⟩ | hx
    · cases hx; exact .inr (.inl ⟨l, _, hl, ha', hr'⟩)
    · cases hx

/-- The tag and the location the top frame's rule reads next. -/
def Conf.reads? (a : Conf Γ env α) : Option (Ty × Nat) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.get t l)) _ => some (t, l)
    | _ => none
  | none => none

/-- Where the top frame's rule resumes after its read gives `v`, if `v` has the tag it reads. -/
def Conf.getAt? (a : Conf Γ env α) (v : Dyn Γ.I) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.get t _)) k => if h : v.1 = t then some (a.resume p (k (h ▸ v.2))) else none
    | _ => none
  | none => none

/-- **A read of a cell that holds a value of its tag** resumes the rule with it. -/
theorem Conf.det_get {a a' : Conf Γ env α} {t : Ty} {l : Nat} {v : Dyn Γ.I}
    (h : a.reads? = some (t, l)) (hc : a.cur.cells l = some v) (ha : a.getAt? v = some a') :
    a.det Γ D root = some (.running a') := by
  unfold Conf.reads? at h
  unfold Conf.getAt? at ha
  split at h
  · next p hrun =>
    rw [hrun] at ha
    split at h
    · next t' l' k ht =>
      simp only [ht] at ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split at ha
      · next hv =>
        cases ha
        simp [Conf.det, hrun, ht, Conf.cell?, hc, hv]
      · cases ha
    · cases h
  · cases h

/-- **A reading with nothing transparent reaches only its root.** -/
theorem Reached.of_opaque {C : Calls Γ M} {T : Name → Bool} (hT : ∀ n, T n = false)
    {d e : Entry Γ M} {via : List Site} (h : Reached Γ M C T d e via) : e = d ∧ via = [] := by
  induction h with
  | root => exact ⟨rfl, rfl⟩
  | call _ _ _ _ hc => simp [Transparent, hT] at hc

/-- A root reaches with an empty chain only itself. -/
theorem Reached.nil {C : Calls Γ M} {T : Name → Bool} {d e : Entry Γ M}
    (h : Reached Γ M C T d e []) : e = d := by
  generalize hv : ([] : List Site) = via at h
  induction h with
  | root => rfl
  | call => simp at hv

/-- **At a new cell where the allocator allows a place**, a function's body outside the bracket
makes no deterministic step: the relation chooses the location. -/
private theorem Conf.det_new_free {a : Conf Γ env α} (hn : a.newReq = true) (hroot : root.isFn = true)
    (hd : a.depth = 0) (hfree : ∃ l, Γ.fresh a.now l) : a.det Γ D root = none := by
  unfold Conf.newReq at hn
  split at hn
  · next p hrun =>
    split at hn
    · next t v k ht => simp [Conf.det, hrun, ht, Conf.direct, hroot, hd, hfree]
    · cases hn
  · cases hn

/-- **A step at a new cell where the allocator allows a place** takes one. -/
theorem Step.new_inv_free {C : Calls Γ M} {a : Conf Γ env α}
    {x : Trace.Config (Conf Γ env α) (Final Γ)} (hn : a.newReq = true) (hroot : root.isFn = true)
    (hd : a.depth = 0) (hfree : ∃ l, Γ.fresh a.now l) (hs : Step Γ M D C root a x) :
    ∃ l a', Γ.fresh a.now l ∧ a.newAt? l = some a' ∧ x = .running a' := by
  rcases Step.new_inv hn hroot hd hs with h | rfl
  · exact h
  · exfalso
    generalize hx : (Trace.Config.ended (.unsupported [] (a.site root) .declined) :
      Trace.Config (Conf Γ env α) (Final Γ)) = x at hs
    cases hs with
    | det h => rw [Conf.det_new_free hn hroot hd hfree] at h; cases h
    | call _ h₁ h₂ => simp [Conf.newReq, h₁, h₂] at hn
    | _ => cases hx

/-- **A run from a new cell where the allocator allows a place** stays there or continues from
one. -/
theorem Run.new_inv_free {C : Calls Γ M} {a : Conf Γ env α}
    {x : Trace.Config (Conf Γ env α) (Final Γ)} (hn : a.newReq = true) (hroot : root.isFn = true)
    (hd : a.depth = 0) (hfree : ∃ l, Γ.fresh a.now l) (hr : Run Γ M D C root a x) :
    x = .running a ∨ ∃ l a', Γ.fresh a.now l ∧ a.newAt? l = some a' ∧ Run Γ M D C root a' x := by
  cases hr with
  | refl => exact .inl rfl
  | ended hs => obtain ⟨_, _, _, _, hx⟩ := Step.new_inv_free hn hroot hd hfree hs; cases hx
  | cons hs hr' =>
    obtain ⟨l, a', hl, ha', hx⟩ := Step.new_inv_free hn hroot hd hfree hs
    cases hx
    exact .inr ⟨l, _, hl, ha', hr'⟩


/-! ## Choices

A choice's steps are the relation's, so a run that makes one is evaluated up to it, and each
answer resumes it (`Conf.chooseAt?`, `Conf.bindAt?`, `Conf.havocTo?`). -/

/-- Where the top frame's rule resumes after it chooses the number `n`. -/
def Conf.chooseAt? (a : Conf Γ env α) (n : Nat) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .choose k => some (a.resume p (k n))
    | _ => none
  | none => none

/-- **A choice of a number is a step.** -/
theorem Step.of_chooseAt? {C : Calls Γ M} {a a' : Conf Γ env α} {n : Nat}
    (ha : a.chooseAt? n = some a') : Step Γ M D C root a (.running a') := by
  unfold Conf.chooseAt? at ha
  split at ha
  · next p hrun =>
    split at ha
    · next k ht => cases ha; exact .choose n hrun ht
    · cases ha
  · cases ha

/-- **Every step of a configuration whose rule chooses a number is a choice of one.** -/
theorem Step.choose_inv {C : Calls Γ M} {a : Conf Γ env α}
    {x : Trace.Config (Conf Γ env α) (Final Γ)} (hc : (a.chooseAt? 0).isSome)
    (hs : Step Γ M D C root a x) : ∃ n a', a.chooseAt? n = some a' ∧ x = .running a' := by
  unfold Conf.chooseAt? at hc
  split at hc
  · next p hrun =>
    split at hc
    · next k ht =>
      cases hs with
      | det h => simp [Conf.det, hrun, ht] at h
      | choose n h₁ h₂ =>
        rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
        exact ⟨n, _, by simp [Conf.chooseAt?, hrun, ht], rfl⟩
      | new _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | bind _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | any _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | anyState _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
      | call _ h₁ h₂ => rw [hrun] at h₁; cases h₁; rw [ht] at h₂; cases h₂
    · cases hc
  · cases hc

/-- Where the top frame's rule resumes after its new closure takes the captures cell `j`. -/
def Conf.bindAt? (a : Conf Γ env α) (j : Nat) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inl (.bind t v sig idx cap)) k =>
      match callee Γ M a.now (t :: sig.1) sig.2 idx cap with
      | some caps =>
        some ({ a with now := { a.now with
          caps := fun j' =>
            if j' = j then some (caps ++ [(⟨t, v⟩ : Dyn Γ.I)]) else a.now.caps j' } }.resume
          p (k (⟨⟨idx, j, trivial⟩⟩ : FnRef Exec.Run (sig.1.map Γ.I) (Γ.I sig.2))))
      | none => none
    | _ => none
  | none => none

/-- **A new closure at a captures cell the allocator allows is a step** of a function's body,
outside the bracket. -/
theorem Step.of_bindAt? {C : Calls Γ M} {a a' : Conf Γ env α} {j : Nat}
    (hroot : root.isFn = true) (hd : a.depth = 0) (hj : Γ.freshCaps a.now j)
    (ha : a.bindAt? (M := M) j = some a') : Step Γ M D C root a (.running a') := by
  unfold Conf.bindAt? at ha
  split at ha
  · next p hrun =>
    split at ha
    · next t v sig idx cap k ht =>
      split at ha
      · next caps hc => cases ha; exact .bind j hrun ht hroot hd hc hj
      · cases ha
    · cases ha
  · cases ha

/-- Where the top frame's rule resumes after its havoc of the state gives the world `w`. -/
def Conf.havocTo? (a : Conf Γ env α) (w : Γ.W) : Option (Conf Γ env α) :=
  match a.top.run with
  | some p =>
    match p.tree with
    | .vis (.inr .anyState) k => some ({ a with now := { a.now with world := w } }.resume p (k ()))
    | _ => none
  | none => none

/-- **A havoc of the state to a world the interpretation allows is a step** of a function's
body, outside the bracket. -/
theorem Step.of_havocTo? {C : Calls Γ M} {a a' : Conf Γ env α} {w : Γ.W}
    (hroot : root.isFn = true) (hd : a.depth = 0) (hw : Γ.havoc a.now.world w)
    (ha : a.havocTo? w = some a') : Step Γ M D C root a (.running a') := by
  unfold Conf.havocTo? at ha
  split at ha
  · next p hrun =>
    split at ha
    · next k ht => cases ha; exact .anyState w hrun ht hroot hd hw
    · cases ha
  · cases ha

end

end Strata.Dyn.ContractSem
