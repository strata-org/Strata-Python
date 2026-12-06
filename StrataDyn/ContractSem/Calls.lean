/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Allowed

set_option autoImplicit false

/-!
# The call readings

A reading is fixed by a set `T` of functions, the **transparent** ones; the defined functions in
`T` run their bodies, and every other call, of a defined function or an extern, is read by its
contract: its replies are the completions `Allowed` of it, and the contract unread where it is
unsupported at some reply, which ends the caller unsupported at the call.  A system whose other
calls answer otherwise, as an implementation does, reads them by a step of its own
(`readingWith`, `callsWith`); the contract reading is that reading at the contract step
(`reading_eq_readingWith`).  No body runs, no
termination is promised, and a forbidden reply is not a reply.  An activation that cannot start
(a function with no entry block, or one whose entry block does not take the arguments) ends
unsupported as ill-typed at its start.  A call of a transparent function runs its activation, with its own calls read the
same way one level down (`reading`, by depth; `callsBy`, at some depth).  The `requires` check is
in the caller's step and the exit obligations in the callee's run, so they are the same in every
reading.

* **Whole program**: `T` holds every function.
* **Modular**: `T` holds the functions the conversion turns into Core definitions.

`Reached` gives the activations a root reaches: itself, and the entry of every call of a
transparent function that a reached activation makes with its `requires` clauses holding, with the
chain of call sites, outermost first; `Makes`, the calls those activations make.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type}

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **The contract step** of a call of `c` from `s`, under the call law `law`. -/
def byContract (law : Law Γ M) (c : Invocation Γ M) (s : Γ.S) : Reply Γ M c → Prop
  | .ends (.done v s') => Allowed Γ M law c s v s'
  | .unread w => Unsupp Γ M law c s w
  | .ends _ => False

/-- The site of a function's start: the first point of its entry block. -/
def startSite (c : Invocation Γ M) : Site :=
  ⟨c.fn.name, [], ⟨(c.fn.blocks[0]?.map (·.label)).getD Label.exit, 0⟩⟩

/-- **The activation of `e` ends in `x`**, its calls read by `C`: a run from its start ends in
`x`, or it cannot start and `x` is its ill-typed end at its start. -/
def Ends (C : Calls Γ M) (e : Entry Γ M) (x : Final Γ) : Prop :=
  (∃ a, Conf.start? e.call e.state = some a ∧
    Run Γ M (den Γ M) C (.fn e.call e.state) a (.ended x)) ∨
  (Conf.start? (α := α) e.call e.state = none ∧ x = .unsupported [] (startSite Γ M e.call) .illTyped)

/-- **The body step** of a call of `c` from `s`, its own calls read by `C`: the ends of its
activation, with a value of its result's tag. -/
def BodyRun (C : Calls Γ M) (c : Invocation Γ M) (s : Γ.S) : Reply Γ M c → Prop
  | .ends o => Ends Γ M C ⟨c, s⟩ (o.map fun v => ⟨c.ret, v⟩)
  | .unread _ => False

/-- A body step is its activation's end, at the result's tag. -/
theorem bodyRun_iff_ends {C : Calls Γ M} {c : Invocation Γ M} {s : Γ.S}
    {o : End (Γ.I c.ret) Γ.S} :
    BodyRun Γ M C c s (.ends o) ↔ Ends Γ M C ⟨c, s⟩ (o.map fun v => ⟨c.ret, v⟩) := Iff.rfl

/-- Whether a call of `c` runs its body in the reading of the transparent set `T`. -/
def Transparent (T : Name → Bool) (c : Invocation Γ M) : Bool := T c.fn.name && c.defined

/-- **The reading of the transparent set `T`, to depth `n`**, under the call law `law`. -/
def reading (law : Law Γ M) (T : Name → Bool) : Nat → Calls Γ M
  | 0 => fun c s o => Transparent Γ M T c = false ∧ byContract Γ M law c s o
  | n + 1 => fun c s o =>
    if Transparent Γ M T c then BodyRun Γ M (reading law T n) c s o else byContract Γ M law c s o

/-- **The reading of the transparent set `T`**, at some depth. -/
def callsBy (law : Law Γ M) (T : Name → Bool) : Calls Γ M :=
  fun c s o => ∃ n, reading Γ M law T n c s o

/-- **The reading of the transparent set `T`, to depth `n`**, every other call read by `op`. -/
def readingWith (op : Calls Γ M) (T : Name → Bool) : Nat → Calls Γ M
  | 0 => fun c s o => Transparent Γ M T c = false ∧ op c s o
  | n + 1 => fun c s o =>
    if Transparent Γ M T c then BodyRun Γ M (readingWith op T n) c s o else op c s o

/-- **The reading of the transparent set `T`**, every other call read by `op`, at some depth. -/
def callsWith (op : Calls Γ M) (T : Name → Bool) : Calls Γ M :=
  fun c s o => ∃ n, readingWith Γ M op T n c s o

end

section
variable {Γ : Interp} {M : Module.Raw env α} {law : Law Γ M} {T : Name → Bool}

/-- An activation's ends are monotone in the call reading. -/
theorem Ends.mono {C C' : Calls Γ M} (h : ∀ c s o, C c s o → C' c s o) {e x}
    (he : Ends Γ M C e x) : Ends Γ M C' e x :=
  he.imp (fun ⟨a, ha, hr⟩ => ⟨a, ha, hr.mono h⟩) id

/-- A body step is monotone in the call reading. -/
theorem BodyRun.mono {C C' : Calls Γ M} (h : ∀ c s o, C c s o → C' c s o) {c s} :
    ∀ {o}, BodyRun Γ M C c s o → BodyRun Γ M C' c s o
  | .ends _, hb => Ends.mono h hb
  | .unread _, hb => hb

/-- **The reading grows with depth.** -/
private theorem reading_succ : ∀ (n : Nat) {c s o},
    reading Γ M law T n c s o → reading Γ M law T (n + 1) c s o
  | 0, c, _, _, ⟨hT, hb⟩ => by simp only [reading, hT]; exact hb
  | n + 1, c, s, o, h => by
    unfold reading at h ⊢
    split at h
    · next hT => simp only [hT, ↓reduceIte]; exact h.mono fun _ _ _ => reading_succ n
    · next hT => simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact h

/-- The reading at a depth is part of the reading at every greater depth. -/
private theorem reading_le {m n : Nat} (hmn : m ≤ n) {c s o} (h : reading Γ M law T m c s o) :
    reading Γ M law T n c s o := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact reading_succ _ ih

/-- **A run under the reading is a run under the reading to some depth**: it makes finitely many
calls. -/
theorem Run.depth {D : Den Γ env α} {root : Root Γ M} {a x}
    (hr : Run Γ M D (callsBy Γ M law T) root a x) :
    ∃ n, Run Γ M D (reading Γ M law T n) root a x := by
  have step : ∀ {a x}, Step Γ M D (callsBy Γ M law T) root a x →
      ∃ n, Step Γ M D (reading Γ M law T n) root a x := by
    intro a x hs
    cases hs with
    | det h => exact ⟨0, .det h⟩
    | choose n h₁ h₂ => exact ⟨0, .choose n h₁ h₂⟩
    | new l h₁ h₂ h₃ h₄ h₅ => exact ⟨0, .new l h₁ h₂ h₃ h₄ h₅⟩
    | bind j h₁ h₂ h₃ h₄ h₅ h₆ => exact ⟨0, .bind j h₁ h₂ h₃ h₄ h₅ h₆⟩
    | any v h₁ h₂ h₃ => exact ⟨0, .any v h₁ h₂ h₃⟩
    | anyState w h₁ h₂ h₃ h₄ h₅ => exact ⟨0, .anyState w h₁ h₂ h₃ h₄ h₅⟩
    | call o h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      obtain ⟨n, hn⟩ := h₇
      exact ⟨n, .call o h₁ h₂ h₃ h₄ h₅ h₆ hn⟩
  induction hr with
  | refl s => exact ⟨0, .refl s⟩
  | ended hs => obtain ⟨n, hn⟩ := step hs; exact ⟨n, .ended hn⟩
  | cons hs _ ih =>
    obtain ⟨n, hn⟩ := step hs
    obtain ⟨m, hm⟩ := ih
    exact ⟨max n m, .cons (hn.mono fun _ _ _ => reading_le (Nat.le_max_left n m))
      (hm.mono fun _ _ _ => reading_le (Nat.le_max_right n m))⟩

/-- A body step under the reading is a body step under the reading to some depth. -/
theorem BodyRun.depth {c s} :
    ∀ {o}, BodyRun Γ M (callsBy Γ M law T) c s o → ∃ n, BodyRun Γ M (reading Γ M law T n) c s o
  | .ends _, .inl ⟨a, ha, hr⟩ => let ⟨n, hn⟩ := Run.depth hr; ⟨n, .inl ⟨a, ha, hn⟩⟩
  | .ends _, .inr h => ⟨0, .inr h⟩
  | .unread _, h => h.elim

/-- **The reading of a transparent call is its body step** under the reading. -/
theorem callsBy_transparent {c s o} (hT : Transparent Γ M T c = true) :
    callsBy Γ M law T c s o ↔ BodyRun Γ M (callsBy Γ M law T) c s o := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn.1 (by rw [hT]; decide)
    | succ n =>
      simp only [reading, hT, ↓reduceIte] at hn
      exact hn.mono fun _ _ _ h => ⟨n, h⟩
  · intro h
    obtain ⟨n, hn⟩ := BodyRun.depth h
    exact ⟨n + 1, by simp only [reading, hT, ↓reduceIte]; exact hn⟩

/-- **The reading of any other call is its contract step.** -/
theorem callsBy_opaque {c s o} (hT : Transparent Γ M T c = false) :
    callsBy Γ M law T c s o ↔ byContract Γ M law c s o := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.2
    | succ n => simpa only [reading, hT, Bool.false_eq_true, ↓reduceIte] using hn
  · intro h
    exact ⟨0, hT, h⟩

/-- **The contract reading is the reading at the contract step**, at each depth. -/
theorem reading_eq_readingWith :
    ∀ n, reading Γ M law T n = readingWith Γ M (byContract Γ M law) T n
  | 0 => rfl
  | n + 1 => by
    funext c s o
    simp only [reading, readingWith, reading_eq_readingWith n]

/-- **The contract reading is the reading at the contract step.** -/
theorem callsBy_eq_callsWith : callsBy Γ M law T = callsWith Γ M (byContract Γ M law) T := by
  funext c s o
  simp only [callsBy, callsWith, reading_eq_readingWith]

end

section
variable {Γ : Interp} {M : Module.Raw env α} {op : Calls Γ M} {T : Name → Bool}

/-- **The reading at a step grows with depth.** -/
private theorem readingWith_succ : ∀ (n : Nat) {c s o},
    readingWith Γ M op T n c s o → readingWith Γ M op T (n + 1) c s o
  | 0, c, _, _, ⟨hT, hb⟩ => by simp only [readingWith, hT]; exact hb
  | n + 1, c, s, o, h => by
    unfold readingWith at h ⊢
    split at h
    · next hT => simp only [hT, ↓reduceIte]; exact h.mono fun _ _ _ => readingWith_succ n
    · next hT => simp only [hT, Bool.false_eq_true, ↓reduceIte]; exact h

/-- The reading at a step to a depth is part of the reading at every greater depth. -/
private theorem readingWith_le {m n : Nat} (hmn : m ≤ n) {c s o}
    (h : readingWith Γ M op T m c s o) : readingWith Γ M op T n c s o := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact readingWith_succ _ ih

/-- **A run under the reading at a step is a run under it to some depth.** -/
private theorem Run.depthWith {D : Den Γ env α} {root : Root Γ M} {a x}
    (hr : Run Γ M D (callsWith Γ M op T) root a x) :
    ∃ n, Run Γ M D (readingWith Γ M op T n) root a x := by
  have step : ∀ {a x}, Step Γ M D (callsWith Γ M op T) root a x →
      ∃ n, Step Γ M D (readingWith Γ M op T n) root a x := by
    intro a x hs
    cases hs with
    | det h => exact ⟨0, .det h⟩
    | choose n h₁ h₂ => exact ⟨0, .choose n h₁ h₂⟩
    | new l h₁ h₂ h₃ h₄ h₅ => exact ⟨0, .new l h₁ h₂ h₃ h₄ h₅⟩
    | bind j h₁ h₂ h₃ h₄ h₅ h₆ => exact ⟨0, .bind j h₁ h₂ h₃ h₄ h₅ h₆⟩
    | any v h₁ h₂ h₃ => exact ⟨0, .any v h₁ h₂ h₃⟩
    | anyState w h₁ h₂ h₃ h₄ h₅ => exact ⟨0, .anyState w h₁ h₂ h₃ h₄ h₅⟩
    | call o h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      obtain ⟨n, hn⟩ := h₇
      exact ⟨n, .call o h₁ h₂ h₃ h₄ h₅ h₆ hn⟩
  induction hr with
  | refl s => exact ⟨0, .refl s⟩
  | ended hs => obtain ⟨n, hn⟩ := step hs; exact ⟨n, .ended hn⟩
  | cons hs _ ih =>
    obtain ⟨n, hn⟩ := step hs
    obtain ⟨m, hm⟩ := ih
    exact ⟨max n m, .cons (hn.mono fun _ _ _ => readingWith_le (Nat.le_max_left n m))
      (hm.mono fun _ _ _ => readingWith_le (Nat.le_max_right n m))⟩

/-- A body step under the reading at a step is one under it to some depth. -/
private theorem BodyRun.depthWith {c s} :
    ∀ {o}, BodyRun Γ M (callsWith Γ M op T) c s o →
      ∃ n, BodyRun Γ M (readingWith Γ M op T n) c s o
  | .ends _, .inl ⟨a, ha, hr⟩ => let ⟨n, hn⟩ := Run.depthWith hr; ⟨n, .inl ⟨a, ha, hn⟩⟩
  | .ends _, .inr h => ⟨0, .inr h⟩
  | .unread _, h => h.elim

/-- **The reading at a step of a transparent call is its body step** under that reading. -/
theorem callsWith_transparent {c s o} (hT : Transparent Γ M T c = true) :
    callsWith Γ M op T c s o ↔ BodyRun Γ M (callsWith Γ M op T) c s o := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact absurd hn.1 (by rw [hT]; decide)
    | succ n =>
      simp only [readingWith, hT, ↓reduceIte] at hn
      exact hn.mono fun _ _ _ h => ⟨n, h⟩
  · intro h
    obtain ⟨n, hn⟩ := BodyRun.depthWith h
    exact ⟨n + 1, by simp only [readingWith, hT, ↓reduceIte]; exact hn⟩

/-- **The reading at a step of any other call is that step.** -/
theorem callsWith_opaque {c s o} (hT : Transparent Γ M T c = false) :
    callsWith Γ M op T c s o ↔ op c s o := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.2
    | succ n => simpa only [readingWith, hT, Bool.false_eq_true, ↓reduceIte] using hn
  · intro h
    exact ⟨0, hT, h⟩

end

/-! ## The activations a root reaches -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **The call `a` makes next**: its top frame's rule asks for a call that resolves to `c`, outside
a bracket, with the `requires` clauses of `c` holding in the current state. -/
def Conf.Calling (D : Den Γ env α) (root : Root Γ M) (a : Conf Γ env α) (c : Invocation Γ M) :
    Prop :=
  root.isFn = true ∧ a.depth = 0 ∧ ∃ p sig idx cap args k hc,
    a.top.run = some p ∧ p.tree = .vis (.inl (.call sig idx cap args)) k ∧
    resolve Γ M a.now sig idx cap args = some ⟨c, hc⟩ ∧ preVerdict Γ D c a.now = .ok

/-- **The activations `root` reaches** under the call reading `C`, through calls of the
transparent set `T`, each with the chain of call sites that reaches it. -/
inductive Reached (C : Calls Γ M) (T : Name → Bool) (root : Entry Γ M) :
    Entry Γ M → List Site → Prop where
  | root : Reached C T root root []
  | call {e via a₀ a c} : Reached C T root e via → Conf.start? e.call e.state = some a₀ →
      Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a) →
      a.Calling Γ M (den Γ M) (.fn e.call e.state) c → Transparent Γ M T c = true →
      Reached C T root ⟨c, a.now⟩ (via ++ [a.site (.fn e.call e.state)])

/-- `Reached.call`, with its chain of call sites given. -/
theorem Reached.call_eq {Γ : Interp} {M : Module.Raw env α} {C : Calls Γ M} {T : Name → Bool}
    {root e : Entry Γ M} {via via' : List Site} {a₀ a : Conf Γ env α} {c : Invocation Γ M}
    (h : Reached Γ M C T root e via) (ha₀ : Conf.start? e.call e.state = some a₀)
    (hr : Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a))
    (hc : a.Calling Γ M (den Γ M) (.fn e.call e.state) c) (hT : Transparent Γ M T c = true)
    (hvia : via ++ [a.site (.fn e.call e.state)] = via') : Reached Γ M C T root ⟨c, a.now⟩ via' :=
  hvia ▸ .call h ha₀ hr hc hT

/-- **A call the activation of `d` makes**, in itself or in an activation it reaches through calls
of `T`: of `c`, from the state `s`. -/
def Makes (C : Calls Γ M) (T : Name → Bool) (d : Entry Γ M) (c : Invocation Γ M) (s : Γ.S) :
    Prop :=
  ∃ e via a₀ a, Reached Γ M C T d e via ∧ Conf.start? e.call e.state = some a₀ ∧
    Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a) ∧
    a.Calling Γ M (den Γ M) (.fn e.call e.state) c ∧ a.now = s

end

section
variable {Γ : Interp} {M : Module.Raw env α} {C : Calls Γ M} {T T' : Name → Bool}

/-- Reaching composes. -/
theorem Reached.trans {d p e : Entry Γ M} {via₁ via₂ : List Site}
    (h₁ : Reached Γ M C T d p via₁) (h₂ : Reached Γ M C T p e via₂) :
    Reached Γ M C T d e (via₁ ++ via₂) := by
  induction h₂ with
  | root => simpa using h₁
  | call _ ha₀ hr hc hT ih => exact ih.call_eq ha₀ hr hc hT (by simp)

/-- Reaching through calls of `T` is reaching through calls of any `T' ⊇ T`. -/
theorem Reached.sub (hT : ∀ n, T n = true → T' n = true) {d e : Entry Γ M} {via : List Site}
    (h : Reached Γ M C T d e via) : Reached Γ M C T' d e via := by
  induction h with
  | root => exact .root
  | call _ ha₀ hr hc hTc ih =>
    refine .call ih ha₀ hr hc ?_
    simp only [Transparent, Bool.and_eq_true] at hTc ⊢
    exact ⟨hT _ hTc.1, hTc.2⟩

/-- A call that an activation `d` reaches makes is one `d` makes. -/
theorem Makes.of_reached {d p : Entry Γ M} {via : List Site} (hp : Reached Γ M C T d p via)
    {c s} (h : Makes Γ M C T p c s) : Makes Γ M C T d c s :=
  let ⟨e, via', a₀, a, he, ha₀, hr, hc, hs⟩ := h
  ⟨e, via ++ via', a₀, a, hp.trans he, ha₀, hr, hc, hs⟩

/-- A call made through calls of `T` is made through calls of any `T' ⊇ T`. -/
theorem Makes.sub (hT : ∀ n, T n = true → T' n = true) {d : Entry Γ M} {c s}
    (h : Makes Γ M C T d c s) : Makes Γ M C T' d c s :=
  let ⟨e, via, a₀, a, he, ha₀, hr, hc, hs⟩ := h
  ⟨e, via, a₀, a, he.sub hT, ha₀, hr, hc, hs⟩

end

end

end Strata.Dyn.ContractSem
