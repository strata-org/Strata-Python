/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Calls
public import StrataDyn.ContractSem.Cover

set_option autoImplicit false

/-!
# Obligations, the whole program, the modular reading, and the link theorem

**Obligations.**  A check at a site fails on a run of an activation that ends failed or
unsupported there, as the activation's own end (an empty chain): a rule's failure, a failed
`requires` clause at a call, a checked `ensures` clause or the frame at an exit, a call of a
contract the reading cannot read, an ill-typed step.  A head invariant, a loop
invariant's instruction, fails at a visit (a reached configuration about to run it) where its
region is not true, as a checked clause would fail, and every invariant it is conditional on
holds (`Heads.guards`).  Which head invariants are owed (`Heads.owed`), and what each is
conditional on, are a parameter: the translation that states the invariants supplies them.  A
loop invariant never stops a run.

**The whole program** (`Whole`) reads every function by body; its obligations fail on the runs of
every activation a root reaches.  **The modular reading** (`Modular`) of a transparent set `T` has
the procedure activations as entries (the defined functions outside `T`), every call of a
procedure read by contract; an obligation is anchored at the procedure activation by the chain of
transparent calls down to the activation it fails in.

**The link theorem** (`link_done`, `link_fails`): for `T ⊆ T'`, from an entry of a procedure,
under the reading `T'`, every completion is a completion under `T`; and every obligation that
fails, in the root's activation or in one it reaches, fails under `T` from an admitted procedure
entry the root reaches, anchored there by the rest of its chain of calls.  The proof builds that
entry as the nearest procedure activation that encloses the failure (`Reached.split`), and the
failing activation as the same one; the statement says only that they exist.  It assumes no
termination and no proof of any function's contract.  Its premises (`LinkPremises`) are per root
and speak only of the calls the root makes: no defined function has a free `ensures` clause; at
each call the root makes of a procedure of `T` that `T'` reads by body, the arguments are sound,
and every completed run of the body keeps what every call keeps (`Lawful`: the call law, the live
cells with their tags, the captures cells, a valid result in a sound state).  That last premise is about bodies' runs, and no class of modules discharges it
here: it is the reason a body may be replaced by its contract.  The roots are procedures, defined
functions that the modular reading reads by contract rather than transparent ones, and the
theorem starts from their admitted entries (`Admitted`: the `requires` clauses hold, the arguments
and state are sound).  A root whose `requires` holds at no state has no admitted entry and is
vacuously safe as a root, while no call of it gets past its `requires`: a false or undefined
clause fails the caller, an unsupported one ends it unsupported.  The completions move by
induction on the reading's depth, each run carrying the calls its root makes.  With `T'` every
function it is safety coverage from the whole program to the modular reading (`link_covers`), and
the assume-guarantee rule (`link_safe`).
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-! ## Obligations -/

/-- The head invariants that a translation states: which are owed, and, for each, the points of the
invariants of its head it is conditional on. -/
structure Heads where
  owed : Site → Prop
  guards : Site → List Point

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- The region of the loop invariant whose instruction is at the frame's point. -/
def Frame.invariant? (f : Frame Γ env α) : Option (Region env α) :=
  match f.code? with
  | some (.insn ins@(.apply _ _ _ _ _ _ regions)) => if ins.isLoopInvariant then regions[0]? else none
  | _ => none

variable (Γ M) in
/-- **A visit of the head invariant at `p` fails at `a`**: `a` is about to run the instruction at
`p`, a loop invariant whose region is not true there (undefined, a false assumption in it
included, false, unsupported or not a Boolean), and every invariant at the points `H` makes it
conditional on is true there. -/
def HeadFailsAt (H : Heads) (root : Root Γ M) (a : Conf Γ env α) (p : Site) : Prop :=
  a.top.run = none ∧ a.site root = p ∧
    ∃ r, a.top.invariant? = some r ∧
      (∀ q ∈ H.guards p, ∃ rq, ({ a.top with point := q }).invariant? = some rq ∧
        SpecVal.bool Γ (den Γ M rq a.binderCtx []) = .value true) ∧
      SpecVal.bool Γ (den Γ M r a.binderCtx []) ≠ .value true

variable (Γ M) in
/-- **The obligation `o` fails in the activation of `e` itself**, its calls read by `C`. -/
def OwnFails (H : Heads) (C : Calls Γ M) (e : Entry Γ M) : Obl → Prop
  | .check p => (∃ c, Ends Γ M C e (.failed [] p c)) ∨ ∃ w, Ends Γ M C e (.unsupported [] p w)
  | .head p => ∃ a₀ a, Conf.start? e.call e.state = some a₀ ∧
      Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a) ∧
      HeadFailsAt Γ M H (.fn e.call e.state) a p

/-- The owed obligations: every check, and the head invariants that `H` says are owed. -/
def Obl.Owed (H : Heads) : Obl → Prop
  | .check _ => True
  | .head p => H.owed p

end

/-! ## The whole program and the modular reading -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- The transparent set of the whole program: every function. -/
def allFns : Name → Bool := fun _ => true

/-- **The whole program**, its calls read by `C`: from the admitted entries of the roots; an
obligation fails on a run of any activation a root reaches.  A step `C` meant for an actual SDK,
whose externs answer as their implementations do, gives completions, an exception being a value of
the result, and `.unread` where the caller is to see an unsupported end at the call: an extern's
`.ends (.unsupported …)` reply carries the call site in its chain, so it is no failure of the
caller's own activation. -/
def WholeWith (C : Calls Γ M) (H : Heads) (roots : Name → Prop) : Sys where
  Entry := Entry Γ M
  Out := Dyn Γ.I × Γ.S
  Obl := Obl
  admitted d := roots d.call.fn.name ∧ d.call.defined = true ∧ Admitted Γ M d
  done d x := Ends Γ M C d (.done x.1 x.2)
  fails d o := ∃ e via, Reached Γ M C allFns d e via ∧ OwnFails Γ M H C e o
  owed := Obl.Owed H

/-- **The whole program** under the call law `law`: every function read by body, every extern by
its contract. -/
abbrev Whole (law : Law Γ M) (H : Heads) (roots : Name → Prop) : Sys :=
  WholeWith Γ M (callsBy Γ M law allFns) H roots

/-- A procedure of the transparent set `T`: a defined function outside it. -/
def Procedure (T : Name → Bool) (c : Invocation Γ M) : Prop :=
  c.defined = true ∧ T c.fn.name = false

/-- **The modular reading of the transparent set `T`**: the admitted entries of the procedures,
every call of a procedure read by contract; an obligation, anchored by its chain of transparent
calls, fails on a run of an activation the entry reaches through them. -/
def Modular (law : Law Γ M) (H : Heads) (T : Name → Bool) : Sys where
  Entry := Entry Γ M
  Out := Dyn Γ.I × Γ.S
  Obl := Anchored
  admitted e := Procedure Γ M T e.call ∧ Admitted Γ M e
  done e x := Ends Γ M (callsBy Γ M law T) e (.done x.1 x.2)
  fails e o := ∃ e', Reached Γ M (callsBy Γ M law T) T e e' o.via ∧
    OwnFails Γ M H (callsBy Γ M law T) e' o.leaf
  owed o := Obl.Owed H o.leaf

/-- **Modular safety of the function `f`**: no owed obligation fails from an admitted entry of
`f` in the modular reading. -/
def ModSafe (law : Law Γ M) (H : Heads) (T : Name → Bool) (f : Name) : Prop :=
  ∀ e o, (Modular Γ M law H T).admitted e → e.call.fn.name = f → (Modular Γ M law H T).owed o →
    ¬ (Modular Γ M law H T).fails e o

/-- **What the link theorem keeps from the root `d`**, for the transparent sets `T ⊆ T'` under the
call law `law`: a defined function's `ensures` clauses are checked; and at every call of a
procedure of `T` that `T'` reads by body and that `d` makes under `T'`, a completed body keeps what
every call keeps and the arguments are sound. -/
structure LinkPremises (law : Law Γ M) (T T' : Name → Bool) (d : Entry Γ M) : Prop where
  sub : ∀ n, T n = true → T' n = true
  checked : ∀ f ∈ M.funcs, f.extern = false → ∀ k ∈ f.contract.ensures.toList, k.free = false
  lawful : ∀ c s, Makes Γ M (callsBy Γ M law T') T' d c s → Transparent Γ M T' c = true →
    Transparent Γ M T c = false → ∀ v s',
      BodyRun Γ M (callsBy Γ M law T') c s (.ends (.done v s')) → Lawful Γ M law c s v s'
  entry : ∀ c s, Makes Γ M (callsBy Γ M law T') T' d c s → Transparent Γ M T' c = true →
    Transparent Γ M T c = false → Sound Γ M c s

end

/-! ## Moving runs between readings -/

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- An end the activation reaches by a step of its own: a configuration, a completion, or a
failure or an unsupported end at its own site.  A call step never ends this way, except by
resuming or by an unread contract. -/
def Own : Trace.Config (Conf Γ env α) (Final Γ) → Prop
  | .running _ => True
  | .ended (.done ..) => True
  | .ended (.failed via _ _) => via = []
  | .ended (.unsupported via _ _) => via = []
  | .ended (.blocked _) => False

/-- A reply the caller continues from, or ends at as its own: a completion, or an unread
contract. -/
def Reply.Own {c : Invocation Γ M} : Reply Γ M c → Prop
  | .ends (.done ..) => True
  | .unread _ => True
  | .ends _ => False

variable {D : Den Γ env α} {root : Root Γ M} {C C' : Calls Γ M}

/-- **A step of its own moves to another call reading** that gives its call the same replies of
its own. -/
theorem Step.transfer {a x}
    (hC : ∀ c o, a.Calling Γ M D root c → o.Own → C' c a.now o → C c a.now o)
    (hs : Step Γ M D C' root a x) (hx : Own x) : Step Γ M D C root a x := by
  cases hs with
  | det h => exact .det h
  | choose n h₁ h₂ => exact .choose n h₁ h₂
  | new l h₁ h₂ h₃ h₄ h₅ => exact .new l h₁ h₂ h₃ h₄ h₅
  | bind j h₁ h₂ h₃ h₄ h₅ h₆ => exact .bind j h₁ h₂ h₃ h₄ h₅ h₆
  | any v h₁ h₂ h₃ => exact .any v h₁ h₂ h₃
  | anyState w h₁ h₂ h₃ h₄ h₅ => exact .anyState w h₁ h₂ h₃ h₄ h₅
  | call o h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    have hcall := (⟨h₃, h₄, _, _, _, _, _, _, _, h₁, h₂, h₅, h₆⟩ : a.Calling Γ M D root _)
    cases o with
    | ends o =>
      cases o with
      | done v s' => exact .call (.ends (.done v s')) h₁ h₂ h₃ h₄ h₅ h₆ (hC _ _ hcall trivial h₇)
      | _ => simp [Own] at hx
    | unread w => exact .call (.unread w) h₁ h₂ h₃ h₄ h₅ h₆ (hC _ _ hcall trivial h₇)

/-- **A run to an end of its own moves to another call reading** that gives the same replies of
its own to every call the run makes from `a₀`. -/
private theorem Run.transfer_from {a₀ : Conf Γ env α}
    (hC : ∀ a c o, Run Γ M D C' root a₀ (.running a) → a.Calling Γ M D root c → o.Own →
      C' c a.now o → C c a.now o) :
    ∀ {a x}, Run Γ M D C' root a₀ (.running a) → Run Γ M D C' root a x → Own x →
      Run Γ M D C root a x := by
  intro a x hp hr hx
  induction hr with
  | refl s => exact .refl s
  | ended hs => exact .ended (hs.transfer (fun c o => hC _ c o hp) hx)
  | cons hs _ ih =>
    exact .cons (hs.transfer (fun c o => hC _ c o hp) trivial) (ih (hp.tail hs) hx)

variable {T : Name → Bool}

/-- The calls of `C'` that the root `d` makes under the transparent set `T` have the same
replies of their own under `C`. -/
abbrev Agree (C C' : Calls Γ M) (T : Name → Bool) (d : Entry Γ M) : Prop :=
  ∀ c s o, Makes Γ M C' T d c s → o.Own → C' c s o → C c s o

/-- **A reached activation's run to an end of its own moves** to a reading that agrees. -/
private theorem Run.transfer_at {d e : Entry Γ M} {via : List Site} (hC : Agree C C' T d)
    (he : Reached Γ M C' T d e via) {a₀ : Conf Γ env α} (ha₀ : Conf.start? e.call e.state = some a₀)
    {x} (hr : Run Γ M (den Γ M) C' (.fn e.call e.state) a₀ x) (hx : Own x) :
    Run Γ M (den Γ M) C (.fn e.call e.state) a₀ x :=
  Run.transfer_from (fun _ c o hp hc => hC c _ o ⟨e, via, a₀, _, he, ha₀, hp, hc, rfl⟩)
    (.refl a₀) hr hx

/-- A reached activation's ends of its own move to a reading that agrees. -/
theorem Ends.transfer {d e : Entry Γ M} {via : List Site} (hC : Agree C C' T d)
    (he : Reached Γ M C' T d e via) {x} (h : Ends Γ M C' e x)
    (hx : Own (Trace.Config.ended (S := Conf Γ env α) x)) :
    Ends Γ M C e x :=
  h.imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, Run.transfer_at hC he ha hr hx⟩) id

/-- **The activations a root reaches move** to a reading that agrees. -/
theorem Reached.transfer {d e : Entry Γ M} {via : List Site} (hC : Agree C C' T d)
    (h : Reached Γ M C' T d e via) : Reached Γ M C T d e via := by
  induction h with
  | root => exact .root
  | call he ha₀ hrun hcall hT ih => exact .call ih ha₀ (Run.transfer_at hC he ha₀ hrun trivial) hcall hT

/-- An obligation that fails in a reached activation's own run fails under a reading that
agrees. -/
theorem OwnFails.transfer {H : Heads} {d e : Entry Γ M} {via : List Site} (hC : Agree C C' T d)
    (he : Reached Γ M C' T d e via) {o} (h : OwnFails Γ M H C' e o) : OwnFails Γ M H C e o := by
  cases o with
  | check p =>
    rcases h with ⟨c, h⟩ | ⟨w, h⟩
    · exact .inl ⟨c, h.transfer hC he rfl⟩
    · exact .inr ⟨w, h.transfer hC he rfl⟩
  | head p =>
    obtain ⟨a₀, a, ha₀, hr, hf⟩ := h
    exact ⟨a₀, a, ha₀, Run.transfer_at hC he ha₀ hr trivial, hf⟩

end

/-! ## A completed body meets its exit obligations -/

section
variable {Γ : Interp} {M : Module.Raw env α} {D : Den Γ env α}

omit [base ≼ env] in
/-- A transfer that ends does so with its own end `bad`, or with what the exit does. -/
private theorem Conf.transfer_ended {a : Conf Γ env α} {bad : Final Γ}
    {out : Dyn Γ.I → Trace.Config (Conf Γ env α) (Final Γ)} {k : Target.Raw} {pay : List (Dyn Γ.I)}
    {e : Final Γ} (h : a.transfer bad out k pay = .ended e) : e = bad ∨ ∃ v, out v = .ended e := by
  unfold Conf.transfer at h
  split at h
  · exact .inl (Trace.Config.ended.inj h).symm
  · split at h
    · split at h
      · exact .inr ⟨_, h⟩
      · exact .inl (Trace.Config.ended.inj h).symm
    · split at h
      · exact .inl (Trace.Config.ended.inj h).symm
      · split at h
        · exact .inl (Trace.Config.ended.inj h).symm
        · cases h

/-- **The exit of a function's body that completes** is its exit obligations' completion. -/
private theorem Conf.exit_done {c : Invocation Γ M} {s : Γ.S} {a : Conf Γ env α} {v x : Dyn Γ.I} {s' : Γ.S}
    (h : a.exit Γ D (.fn c s) v = .ended (.done x s')) :
    exitEnd Γ D c s a.now (a.site (.fn c s)) v = .done x s' := by
  unfold Conf.exit at h
  split at h
  · exact Trace.Config.ended.inj h
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h
      · cases h
    · cases h

/-- **A deterministic step of a function's body that completes** is its exit's completion: every
other arm of the step runs on, makes a choice, or ends otherwise. -/
private theorem Conf.det_done {c : Invocation Γ M} {s : Γ.S} {a : Conf Γ env α} {x : Dyn Γ.I} {s' : Γ.S}
    (h : a.det Γ D (.fn c s) = some (.ended (.done x s'))) :
    ∃ v, exitEnd Γ D c s a.now (a.site (.fn c s)) v = .done x s' := by
  cases hr : a.top.run with
  | none =>
    cases hc : a.top.code? with
    | none => simp [Conf.det, hr, hc] at h
    | some code =>
      cases code with
      | insn i =>
        cases i with
        | const => simp only [Conf.det, hr, hc] at h; split at h <;> simp at h
        | apply =>
          simp only [Conf.det, hr, hc] at h
          split at h
          · simp at h
          · split at h <;> simp at h
      | term t =>
        cases t with
        | apply => simp only [Conf.det, hr, hc] at h; split at h <;> simp at h
  | some p =>
    simp only [Conf.det, hr] at h
    cases ht : p.tree with
    | ret => simp only [ht] at h; split at h <;> simp at h
    | stop st =>
      cases st with
      | jump j =>
        cases j with
        | exit e =>
          simp only [ht] at h
          split at h
          · rcases Conf.transfer_ended (Option.some.inj h) with he | ⟨v, hv⟩
            · cases he
            · exact ⟨v, Conf.exit_done hv⟩
          · simp at h
        | again => simp [ht] at h
      | fault f =>
        simp only [ht, Option.some.injEq, Trace.Config.ended.injEq] at h
        cases f <;> simp [End.ofFault] at h
    | choose => simp [ht] at h
    | update =>
      simp only [ht] at h
      split at h
      · simp at h
      · split at h <;> simp at h
    | vis q k =>
      cases q with
      | inl q =>
        cases q with
        | region =>
          simp only [ht] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h <;> simp at h
        | call =>
          simp only [ht] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h <;> simp at h
        | new | set | modify =>
          simp only [ht] at h
          split at h
          · simp at h
          · split at h <;> simp at h
        | get => simp only [ht] at h; split at h <;> simp at h
        | bind =>
          simp only [ht] at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · split at h <;> simp at h
              · simp at h
      | inr q =>
        cases q with
        | quant =>
          simp only [ht] at h
          split at h
          · split at h
            · simp at h
            · split at h <;> simp at h
          · simp at h
        | any => simp only [ht] at h; split at h <;> simp at h
        | eq => simp [ht] at h
        | atEntry enter =>
          cases enter with
          | true => simp [ht] at h
          | false => simp only [ht] at h; split at h <;> simp at h
        | locs =>
          simp only [ht] at h
          split at h
          · split at h <;> simp at h
          · simp at h
        | anyState =>
          simp only [ht] at h
          split at h
          · simp at h
          · split at h <;> simp at h

/-- **A step of a function's body that completes** is its exit's completion. -/
private theorem Step.done_exit {C : Calls Γ M} {c : Invocation Γ M} {s : Γ.S} {a : Conf Γ env α}
    {y : Trace.Config (Conf Γ env α) (Final Γ)} {x : Dyn Γ.I} {s' : Γ.S}
    (hs : Step Γ M D C (.fn c s) a y) (hy : y = .ended (.done x s')) :
    ∃ v, exitEnd Γ D c s a.now (a.site (.fn c s)) v = .done x s' := by
  cases hs with
  | det h => subst hy; exact Conf.det_done h
  | call o _ _ _ _ _ _ _ =>
    cases o with
    | ends o => cases o <;> simp at hy
    | unread => simp at hy
  | _ => cases hy

/-- **A run of a function's body that completes** ends at an exit whose obligations complete. -/
private theorem Run.done_exit {C : Calls Γ M} {c : Invocation Γ M} {s : Γ.S} {a₀ : Conf Γ env α}
    {x : Dyn Γ.I} {s' : Γ.S} (hr : Run Γ M D C (.fn c s) a₀ (.ended (.done x s'))) :
    ∃ a : Conf Γ env α, ∃ v, exitEnd Γ D c s a.now (a.site (.fn c s)) v = .done x s' := by
  generalize hy : (Trace.Config.ended (End.done x s') : Trace.Config (Conf Γ env α) (Final Γ)) = y
    at hr
  induction hr with
  | refl => cases hy
  | ended hs => exact ⟨_, Step.done_exit hs hy.symm⟩
  | cons _ _ ih => exact ih hy

open Classical in
/-- **An exit's obligations that complete**: the value has the result's tag, the checked
`ensures` clauses hold, and the `writes` frame holds. -/
private theorem exitEnd_done {c : Invocation Γ M} {s s' s'' : Γ.S} {p : Site} {v x : Dyn Γ.I}
    (h : exitEnd Γ D c s s' p v = .done x s'') :
    x = v ∧ s'' = s' ∧ v.1 = c.ret ∧ postVerdict Γ D c s s' v = .ok ∧
      (match frameOf Γ D c s with
        | .none => True
        | .some ls => FrameHolds Γ s s' ls
        | .unsupported _ => False) := by
  unfold exitEnd at h
  split at h
  · cases h
  · next hret =>
    split at h <;> try cases h
    next hpost =>
    split at h
    · next hf => cases h; exact ⟨rfl, rfl, not_not.mp hret, hpost, by rw [hf]; trivial⟩
    · next ls hf =>
      split at h
      · next hh => cases h; exact ⟨rfl, rfl, not_not.mp hret, hpost, by rw [hf]; exact hh⟩
      · cases h
    · cases h

/-- A completion of an activation has the tag of its function's result. -/
theorem Ends.done_ret {C : Calls Γ M} {e : Entry Γ M} {y : Dyn Γ.I} {s : Γ.S}
    (h : Ends Γ M C e (.done y s)) : y.1 = e.call.ret := by
  rcases h with ⟨_, -, hr⟩ | ⟨-, hx⟩
  · obtain ⟨_, _, he⟩ := Run.done_exit hr
    obtain ⟨hx, -, hret, -⟩ := exitEnd_done he
    rw [hx]; exact hret
  · cases hx

omit [base ≼ env] in
/-- Checked clauses whose verdict is `ok` are all true. -/
private theorem Verdict.ofChecked_ok : ∀ {l : List (Nat × SpecVal (Dyn Γ.I))},
    Verdict.ofChecked Γ l = .ok → ∀ q ∈ l, SpecVal.bool Γ q.2 = .value true
  | [], _, _, hq => nomatch hq
  | (k, v) :: vs, h, q, hq => by
    unfold Verdict.ofChecked at h
    split at h
    · next ht =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ht
      · exact Verdict.ofChecked_ok h q hq
    all_goals cases h

end

/-! ## The link theorem -/

section
variable {Γ : Interp} {M : Module.Raw env α} {law : Law Γ M} {T T' : Name → Bool}
  {d : Entry Γ M}

/-- **A completed body is allowed by its contract** when it keeps what every call keeps and the
`ensures` clauses of defined functions are checked. -/
private theorem allowed_of_body {C : Calls Γ M}
    (hchk : ∀ f ∈ M.funcs, f.extern = false → ∀ k ∈ f.contract.ensures.toList, k.free = false)
    {c : Invocation Γ M} {s : Γ.S} {v : Γ.I c.ret} {s' : Γ.S} (hdef : c.defined = true)
    (hlaw : Lawful Γ M law c s v s') (h : BodyRun Γ M C c s (.ends (.done v s'))) :
    Allowed Γ M law c s v s' := by
  rcases h with ⟨a₀, -, hr⟩ | ⟨-, he⟩
  · obtain ⟨a, w, he⟩ := Run.done_exit hr
    obtain ⟨hx, hs, -, hpost, hframe⟩ := exitEnd_done he
    subst hx hs
    refine ⟨fun k hk => ?_, hframe, hlaw⟩
    have hfree : k.free = false :=
      hchk c.fn (Array.getElem_mem c.lt) (by simpa [Invocation.defined] using hdef) k hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    have hz : (k, i) ∈ c.fn.contract.ensures.toList.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr hi
    have ht := Verdict.ofChecked_ok hpost (i, den Γ M k.region ⟨c.vals, s, a.now, 0⟩ [⟨c.ret, v⟩])
      (List.mem_map.mpr ⟨(k, i), List.mem_filter.mpr ⟨hz, by simp [hfree]⟩, rfl⟩)
    simp only [Clause.Ok, hfree, Bool.false_eq_true, ↓reduceIte]
    exact ht
  · cases he

/-- A call that is not transparent in `T'` is not transparent in `T ⊆ T'`. -/
private theorem LinkPremises.opaque (P : LinkPremises Γ M law T T' d) {c : Invocation Γ M}
    (h : Transparent Γ M T' c = false) : Transparent Γ M T c = false := by
  unfold Transparent at h ⊢
  cases hT : T c.fn.name
  · rfl
  · rw [P.sub _ hT] at h; exact h

/-- The callee's calls of a call `d` makes, of a function transparent in `T`, are calls `d`
makes. -/
private theorem Makes.callee {C : Calls Γ M} {c : Invocation Γ M} {s : Γ.S} (h : Makes Γ M C T d c s)
    (hT : Transparent Γ M T c = true) {a₀ a : Conf Γ env α} {c' : Invocation Γ M}
    (ha₀ : Conf.start? c s = some a₀) (hr : Run Γ M (den Γ M) C (.fn c s) a₀ (.running a))
    (hc : a.Calling Γ M (den Γ M) (.fn c s) c') : Makes Γ M C T d c' a.now := by
  obtain ⟨e, via, b₀, b, he, hb₀, hbr, hbc, rfl⟩ := h
  exact ⟨⟨c, b.now⟩, _, a₀, a, .call he hb₀ hbr hbc hT, ha₀, hr, hc, rfl⟩

/-- **Every reply of its own of a call the root makes under `T'` is one under `T`**, by induction
on the depth: a procedure's completion is allowed, so its contract step has it; an unread
contract is unread in both. -/
private theorem LinkPremises.done (P : LinkPremises Γ M law T T' d) :
    ∀ n {c s o}, Makes Γ M (callsBy Γ M law T') T' d c s → o.Own →
      reading Γ M law T' n c s o → callsBy Γ M law T c s o
  | 0, _, _, _, _, _, ⟨hT', hb⟩ => (callsBy_opaque (P.opaque hT')).mpr hb
  | n + 1, c, s, o, hm, ho, h => by
    unfold reading at h
    split at h
    · next hT' =>
      cases o with
      | unread w => exact h.elim
      | ends o =>
        cases o with
        | done v s' =>
          have hb : BodyRun Γ M (callsBy Γ M law T) c s (.ends (.done v s')) :=
            h.imp (fun ⟨a₀, ha₀, hr⟩ => ⟨a₀, ha₀, Run.transfer_from
              (fun _ _ _ hp hc' ho' h' =>
                P.done n (hm.callee hT' ha₀ (hp.mono fun _ _ _ h => ⟨n, h⟩) hc') ho' h')
              (.refl a₀) hr trivial⟩) id
          cases hT : Transparent Γ M T c
          · refine (callsBy_opaque hT).mpr (allowed_of_body P.checked ?_
              (P.lawful c s hm hT' hT v s' (h.mono fun _ _ _ h => ⟨n, h⟩)) h)
            simp only [Transparent, Bool.and_eq_true] at hT'
            exact hT'.2
          · exact (callsBy_transparent hT).mpr hb
        | _ => exact ho.elim
    · next hT' => exact (callsBy_opaque (P.opaque (Bool.not_eq_true _ ▸ hT'))).mpr h

/-- The readings of `T'` and `T` agree on the calls the root makes under `T'`. -/
private theorem LinkPremises.agree (P : LinkPremises Γ M law T T' d) :
    Agree (callsBy Γ M law T) (callsBy Γ M law T') T' d :=
  fun _ _ _ hm ho ⟨n, h⟩ => P.done n hm ho h

/-- **The link theorem, completions**: from the root, every completion under the
reading `T'` is a completion under `T`. -/
theorem link_done (P : LinkPremises Γ M law T T' d) {v : Dyn Γ.I} {s' : Γ.S}
    (h : Ends Γ M (callsBy Γ M law T') d (.done v s')) :
    Ends Γ M (callsBy Γ M law T) d (.done v s') :=
  h.transfer P.agree .root trivial

/-- The call a configuration makes next has its `requires` clauses holding. -/
private theorem Conf.Calling.pre {D : Den Γ env α} {root : Root Γ M} {a : Conf Γ env α}
    {c : Invocation Γ M} (h : a.Calling Γ M D root c) : preVerdict Γ D c a.now = .ok :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpre⟩ := h
  hpre

/-- **The root of a chain of reached activations and its last procedure**: every activation a
root reaches is reached from the nearest procedure activation that encloses it (the root, or the
entry of a call of a procedure that the root makes, with its `requires` clauses holding) through
calls of `T`. -/
theorem Reached.split {C : Calls Γ M} {e : Entry Γ M} {via : List Site}
    (h : Reached Γ M C T' d e via) :
    ∃ p via₁ via₂, via = via₁ ++ via₂ ∧ Reached Γ M C T' d p via₁ ∧
      (p = d ∨ (Procedure Γ M T p.call ∧ Pre Γ M p.call p.state ∧
        Makes Γ M C T' d p.call p.state ∧ Transparent Γ M T' p.call = true)) ∧
      Reached Γ M C T p e via₂ := by
  induction h with
  | root => exact ⟨_, [], [], rfl, .root, .inl rfl, .root⟩
  | @call e via a₀ a c hprev ha₀ hrun hcall hT ih =>
    obtain ⟨p, via₁, via₂, rfl, hp, hpd, hpe⟩ := ih
    cases hTc : Transparent Γ M T c
    · refine ⟨⟨c, a.now⟩, via₁ ++ via₂ ++ [a.site (.fn e.call e.state)], [], by simp,
        .call hprev ha₀ hrun hcall hT,
        .inr ⟨⟨?_, ?_⟩, hcall.pre, ⟨e, _, a₀, a, hprev, ha₀, hrun, hcall, rfl⟩, hT⟩, .root⟩
      · simp only [Transparent, Bool.and_eq_true] at hT; exact hT.2
      · simp only [Transparent, Bool.and_eq_false_iff] at hTc
        simp only [Transparent, Bool.and_eq_true] at hT
        rcases hTc with h | h
        · exact h
        · rw [hT.2] at h; cases h
    · exact ⟨p, via₁, via₂ ++ [a.site (.fn e.call e.state)], by simp, hp, hpd,
        .call hpe ha₀ hrun hcall hTc⟩

/-- **The link theorem, failures**: from an admitted entry of a procedure, every
obligation that fails under the reading `T'`, in the root's activation or in one it reaches,
fails under `T` from an admitted procedure entry that the root reaches, anchored there by the rest
of the failure's chain of calls.  The witness is the nearest procedure activation that encloses
the failure (`Reached.split`), and the failure is the same activation's; the statement keeps
neither. -/
theorem link_fails (P : LinkPremises Γ M law T T' d) {H : Heads}
    (hd : Procedure Γ M T d.call) (hadm : Admitted Γ M d) {e : Entry Γ M} {via : List Site}
    {o : Obl} (hr : Reached Γ M (callsBy Γ M law T') T' d e via)
    (hf : OwnFails Γ M H (callsBy Γ M law T') e o) :
    ∃ p via₁ via₂, via = via₁ ++ via₂ ∧ Reached Γ M (callsBy Γ M law T') T' d p via₁ ∧
      (Modular Γ M law H T).admitted p ∧ (Modular Γ M law H T).fails p ⟨via₂, o⟩ := by
  obtain ⟨p, via₁, via₂, rfl, hp, hpd, hpe⟩ := hr.split
  have hC : Agree (callsBy Γ M law T) (callsBy Γ M law T') T p :=
    fun _ _ _ hm => P.agree _ _ _ ((hm.sub P.sub).of_reached hp)
  refine ⟨p, via₁, via₂, rfl, hp, ?_, e, hpe.transfer hC, hf.transfer hC hpe⟩
  rcases hpd with rfl | ⟨hproc, hpre, hm, hT'⟩
  · exact ⟨hd, hadm⟩
  · have hT : Transparent Γ M T p.call = false := by
      simp only [Transparent, hproc.2, Bool.false_and]
    exact ⟨hproc, hpre, P.entry _ _ hm hT' hT⟩

/-- **The link theorem as safety coverage** from the whole program to the modular reading of `T`,
for roots that are procedures, with the link's premises from every admitted root: an entry is
related to the procedure activations it reaches, a completion to itself, and an obligation to its
anchorings. -/
theorem link_covers {H : Heads} {roots : Name → Prop}
    (P : ∀ d, (Whole Γ M law H roots).admitted d → LinkPremises Γ M law T allFns d)
    (hroots : ∀ n, roots n → T n = false) :
    Covers (Whole Γ M law H roots) (Modular Γ M law H T)
      (fun d p => ∃ via, Reached Γ M (callsBy Γ M law allFns) allFns d p via)
      (· = ·) (fun o o' => o'.leaf = o) where
  entry d hd := ⟨d, ⟨[], .root⟩, ⟨hd.2.1, hroots _ hd.1⟩, hd.2.2⟩
  owed o o' ho h := by subst h; exact ho
  fails d o hd _ hf := by
    obtain ⟨e, via, hr, hfe⟩ := hf
    obtain ⟨p, via₁, via₂, -, hp, hadm, hmf⟩ :=
      link_fails (P d hd) ⟨hd.2.1, hroots _ hd.1⟩ hd.2.2 hr hfe
    exact ⟨p, ⟨via₁, hp⟩, hadm, ⟨via₂, o⟩, rfl, hmf⟩
  done d x hd hx :=
    ⟨d, ⟨[], .root⟩, ⟨⟨hd.2.1, hroots _ hd.1⟩, hd.2.2⟩, .inl ⟨x, link_done (P d hd) hx, rfl⟩⟩

/-- **The assume-guarantee rule**: if every function is modularly safe, no owed obligation fails
in the whole program from an admitted root that is a procedure.  The safety it transfers is
relative to the head invariants `H` it is given, on both sides: which are owed and what each is
conditional on.  An invariant `H` does not owe, or one whose guard does not hold, can fail without
breaking it; the translation that states the invariants is to fix `H`. -/
theorem link_safe {H : Heads} {roots : Name → Prop}
    (P : ∀ d, (Whole Γ M law H roots).admitted d → LinkPremises Γ M law T allFns d)
    (hroots : ∀ n, roots n → T n = false) (hmod : ∀ f, ModSafe Γ M law H T f) :
    ∀ d o, (Whole Γ M law H roots).admitted d → (Whole Γ M law H roots).owed o →
      ¬ (Whole Γ M law H roots).fails d o :=
  (link_covers P hroots).safe fun e o he ho hf => hmod e.call.fn.name e o he rfl ho hf

end

end

end Strata.Dyn.ContractSem
