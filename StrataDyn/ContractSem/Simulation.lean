/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Link
public import StrataDyn.ContractSem.Coverage

set_option autoImplicit false

/-!
# One activation simulated by another, and the lift to the whole program

How a pass that keeps the call structure is proved, over the contract semantics:

* **The link theorem is exact** (`link_coversExact`), so exact passes compose down to the modular
  reading.
* **One activation simulated by another** (`ActSim`): a relation of configurations that each
  source step keeps, at every source configuration, the target allowed to lag; an end, an own
  failure, a head visit that fails and a call of the source are matched by the target or answered
  by an escape: an obligation of the escape set `E'` failing in the target activation, or a call
  the target makes into an activation that is `Bad`.
* **The lift** (`whole_covers`, `whole_coversExact`): a simulation of every pair of related
  activations, for every source call reading whose replies the target's whole-program reading
  matches up to `Bad`, gives coverage of the whole-program systems, by induction on the depth of
  the source's reading.  The support is the simulation's, widened by the escape set; with an
  empty escape set it is exact.

An escape is how an approximating pass is stated: a target obligation that may fail where the
source does not (an assertion the pass adds where it approximates, say) supports every source
obligation, and may answer a completion, so one escape anywhere conditions every per-site
verdict.  An exact pass has none.

**Scope.**  The simulation matches each source call by a related target call of the same
transparency, and each source activation by one target activation: the passes that keep the call
structure.  A pass that inlines a callee or elides a call relates a source activation to a stretch
of a target caller instead, and needs a lift of its own.  The lift concludes into the
whole-program systems on both sides.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

/-! ## The link theorem is exact -/

section
variable {env : Env Unit} [base ≼ env] {α : Type} {Γ : Interp} {M : Module.Raw env α}
  {law : Law Γ M} {H : Heads} {roots : Name → Prop} {T : Name → Bool}

/-- **The link theorem as exact coverage**: every completion of the whole program from an admitted
root is the same completion of the root's procedure activation in the modular reading.  So a chain
of exact passes stays exact down to the modular reading. -/
theorem link_coversExact
    (P : ∀ d, (Whole Γ M law H roots).admitted d → LinkPremises Γ M law T allFns d)
    (hroots : ∀ n, roots n → T n = false) :
    CoversExact (Whole Γ M law H roots) (Modular Γ M law H T)
      (fun d p => ∃ via, Reached Γ M (callsBy Γ M law allFns) allFns d p via)
      (· = ·) (fun o o' => o'.leaf = o) :=
  .of_covers (link_covers P hroots) fun d x hd hx =>
    ⟨d, ⟨[], .root⟩, ⟨⟨hd.2.1, hroots _ hd.1⟩, hd.2.2⟩, x, link_done (P d hd) hx, rfl⟩

end

/-! ## One activation simulated by another -/

section
variable {env env' : Env Unit} [base ≼ env] [base ≼ env'] {α β : Type} {Γ Γ' : Interp}
  {M : Module.Raw env α} {M' : Module.Raw env' β}

/-- A configuration the target activation of `e'` reaches from its start, its calls read by
`C'`. -/
def Reaches (C' : Calls Γ' M') (e' : Entry Γ' M') (b : Conf Γ' env' β) : Prop :=
  ∃ b₀, Conf.start? e'.call e'.state = some b₀ ∧
    Run Γ' M' (den Γ' M') C' (.fn e'.call e'.state) b₀ (.running b)

/-- An end that is a check's own failure at `p`: failed or unsupported there, with an empty
chain. -/
def OwnEnd (x : Final Γ) (p : Site) : Prop :=
  (∃ c, x = .failed [] p c) ∨ ∃ w, x = .unsupported [] p w

variable (H' : Heads) (C' : Calls Γ' M') (E' : Obl → Prop) (Bad : Entry Γ' M' → Prop) in
/-- **The escape of the target activation of `e'`**: an obligation of the escape set fails in it,
or it reaches a call into an activation that is `Bad`. -/
def Escapes (e' : Entry Γ' M') : Prop :=
  (∃ o', E' o' ∧ OwnFails Γ' M' H' C' e' o') ∨
    ∃ b c', Reaches C' e' b ∧ b.Calling Γ' M' (den Γ' M') (.fn e'.call e'.state) c' ∧
      Bad ⟨c', b.now⟩

variable (H H' : Heads) (C : Calls Γ M) (C' : Calls Γ' M')
  (re : Entry Γ M → Entry Γ' M' → Prop) (ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop)
  (support : Obl → Obl → Prop) (E' : Obl → Prop) (Bad : Entry Γ' M' → Prop) in
/-- **A simulation of the activation of `e` by that of `e'`**, `R` relating a
source configuration to a target one, at two interpretations: the starts are related; each
source step to a configuration is matched by target steps to a related one; a completion by a
completion related by `ro`; a check's own failure and a failing visit of an owed head invariant
by a failure of an obligation of its support in the target activation; a call by a related call
the target makes.  Each may instead be answered by the target's escape (`Escapes`).  The clauses
are given the target configuration's reachability, so `R` may speak of what the target has
already passed: a failure in the source may be matched by a visit the target made earlier. -/
structure ActSim (e : Entry Γ M) (e' : Entry Γ' M') (R : Conf Γ env α → Conf Γ' env' β → Prop) :
    Prop where
  start : ∀ a₀, Conf.start? e.call e.state = some a₀ →
    (∃ b₀, Conf.start? e'.call e'.state = some b₀ ∧ R a₀ b₀) ∨ Escapes H' C' E' Bad e'
  unstarted : Conf.start? (α := α) e.call e.state = none →
    (∃ o', support (.check (startSite Γ M e.call)) o' ∧ OwnFails Γ' M' H' C' e' o') ∨
      Escapes H' C' E' Bad e'
  step : ∀ a b a', R a b → Reaches C' e' b →
    Step Γ M (den Γ M) C (.fn e.call e.state) a (.running a') →
    (∃ b', Run Γ' M' (den Γ' M') C' (.fn e'.call e'.state) b (.running b') ∧ R a' b') ∨
      Escapes H' C' E' Bad e'
  done : ∀ a b v s, R a b → Reaches C' e' b →
    Step Γ M (den Γ M) C (.fn e.call e.state) a (.ended (.done v s)) →
    (∃ v' s', Run Γ' M' (den Γ' M') C' (.fn e'.call e'.state) b (.ended (.done v' s')) ∧
      ro (v, s) (v', s')) ∨ Escapes H' C' E' Bad e'
  fails : ∀ a b x p, R a b → Reaches C' e' b →
    Step Γ M (den Γ M) C (.fn e.call e.state) a (.ended x) → OwnEnd x p →
    (∃ o', support (.check p) o' ∧ OwnFails Γ' M' H' C' e' o') ∨ Escapes H' C' E' Bad e'
  head : ∀ a b p, R a b → Reaches C' e' b → H.owed p →
    HeadFailsAt Γ M H (.fn e.call e.state) a p →
    (∃ o', support (.head p) o' ∧ OwnFails Γ' M' H' C' e' o') ∨ Escapes H' C' E' Bad e'
  calls : ∀ a b c, R a b → Reaches C' e' b →
    a.Calling Γ M (den Γ M) (.fn e.call e.state) c →
    (∃ b' c', Run Γ' M' (den Γ' M') C' (.fn e'.call e'.state) b (.running b') ∧
      b'.Calling Γ' M' (den Γ' M') (.fn e'.call e'.state) c' ∧ re ⟨c, a.now⟩ ⟨c', b'.now⟩) ∨
      Escapes H' C' E' Bad e'

section
variable {H H' : Heads} {C : Calls Γ M} {C' : Calls Γ' M'}
  {re : Entry Γ M → Entry Γ' M' → Prop} {ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop}
  {support : Obl → Obl → Prop} {E' : Obl → Prop}
  {Bad : Entry Γ' M' → Prop} {e : Entry Γ M} {e' : Entry Γ' M'}
  {R : Conf Γ env α → Conf Γ' env' β → Prop}

/-- A configuration reached from one the target reaches is reached. -/
theorem Reaches.run {b b' : Conf Γ' env' β} (hb : Reaches C' e' b)
    (hr : Run Γ' M' (den Γ' M') C' (.fn e'.call e'.state) b (.running b')) : Reaches C' e' b' :=
  let ⟨b₀, hb₀, hr₀⟩ := hb
  ⟨b₀, hb₀, Run.trans hr₀ hr⟩

variable (H' C' ro support E' Bad e' R) in
/-- What a source run from a related pair gives the target: a related configuration it reaches,
a related completion, a witness for a check's own failure; or the escape. -/
def ActSim.Fwd : Trace.Config (Conf Γ env α) (Final Γ) → Prop
  | .running a => (∃ b, Reaches C' e' b ∧ R a b) ∨ Escapes H' C' E' Bad e'
  | .ended x =>
    (∀ v s, x = .done v s →
      (∃ y, Ends Γ' M' C' e' (.done y.1 y.2) ∧ ro (v, s) y) ∨ Escapes H' C' E' Bad e') ∧
      ∀ p, OwnEnd x p →
        (∃ o', support (.check p) o' ∧ OwnFails Γ' M' H' C' e' o') ∨ Escapes H' C' E' Bad e'

/-- **The simulation along a source run**, from a related pair whose target is reached. -/
theorem ActSim.forward (S : ActSim H H' C C' re ro support E' Bad e e' R) {a : Conf Γ env α}
    {b : Conf Γ' env' β} {x} (hR : R a b) (hb : Reaches C' e' b)
    (hr : Run Γ M (den Γ M) C (.fn e.call e.state) a x) :
    ActSim.Fwd H' C' ro support E' Bad e' R x := by
  induction hr generalizing b with
  | refl => exact .inl ⟨b, hb, hR⟩
  | ended hs =>
    refine ⟨fun v s hx => ?_, fun p hp => S.fails _ _ _ p hR hb hs hp⟩
    subst hx
    rcases S.done _ _ v s hR hb hs with ⟨v', s', h, hro⟩ | h
    · obtain ⟨b₀, hb₀, hr₀⟩ := hb
      exact .inl ⟨(v', s'), .inl ⟨b₀, hb₀, Run.trans hr₀ h⟩, hro⟩
    · exact .inr h
  | cons hs _ ih =>
    rcases S.step _ _ _ hR hb hs with ⟨b', hr', hR'⟩ | h
    · exact ih hR' (hb.run hr')
    · cases ‹Trace.Config _ _› with
      | running => exact .inr h
      | ended => exact ⟨fun _ _ _ => .inr h, fun _ _ => .inr h⟩

/-- The source run from the start reaches configurations related to ones the target reaches. -/
theorem ActSim.reached (S : ActSim H H' C C' re ro support E' Bad e e' R) {a₀ a : Conf Γ env α}
    (ha₀ : Conf.start? e.call e.state = some a₀)
    (hr : Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a)) :
    (∃ b, Reaches C' e' b ∧ R a b) ∨ Escapes H' C' E' Bad e' := by
  rcases S.start a₀ ha₀ with ⟨b₀, hb₀, hR⟩ | h
  · exact S.forward hR ⟨b₀, hb₀, .refl b₀⟩ hr
  · exact .inr h

/-- **A completion of the source activation has a related one of the target's**, or the target
escapes. -/
theorem ActSim.ends_done (S : ActSim H H' C C' re ro support E' Bad e e' R) {v : Dyn Γ.I}
    {s : Γ.S} (h : Ends Γ M C e (.done v s)) :
    (∃ y, Ends Γ' M' C' e' (.done y.1 y.2) ∧ ro (v, s) y) ∨ Escapes H' C' E' Bad e' := by
  rcases h with ⟨a₀, ha₀, hr⟩ | ⟨-, hx⟩
  · rcases S.start a₀ ha₀ with ⟨b₀, hb₀, hR⟩ | h
    · exact (S.forward hR ⟨b₀, hb₀, .refl b₀⟩ hr).1 v s rfl
    · exact .inr h
  · cases hx

/-- **An owed obligation failing in the source activation** has an obligation of its support
failing in the target activation, or the target escapes. -/
theorem ActSim.ownFails (S : ActSim H H' C C' re ro support E' Bad e e' R) {o : Obl}
    (ho : Obl.Owed H o) (h : OwnFails Γ M H C e o) :
    (∃ o', support o o' ∧ OwnFails Γ' M' H' C' e' o') ∨ Escapes H' C' E' Bad e' := by
  cases o with
  | check p =>
    have hend : ∀ x, Ends Γ M C e x → OwnEnd x p →
        (∃ o', support (.check p) o' ∧ OwnFails Γ' M' H' C' e' o') ∨
          Escapes H' C' E' Bad e' := by
      intro x hx hp
      rcases hx with ⟨a₀, ha₀, hr⟩ | ⟨hn, rfl⟩
      · rcases S.start a₀ ha₀ with ⟨b₀, hb₀, hR⟩ | h
        · exact (S.forward hR ⟨b₀, hb₀, .refl b₀⟩ hr).2 p hp
        · exact .inr h
      · rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · cases hp
        · cases hp; exact S.unstarted hn
    rcases h with ⟨c, hc⟩ | ⟨w, hw⟩
    · exact hend _ hc (.inl ⟨c, rfl⟩)
    · exact hend _ hw (.inr ⟨w, rfl⟩)
  | head p =>
    obtain ⟨a₀, a, ha₀, hr, hf⟩ := h
    rcases S.reached ha₀ hr with ⟨b, hb, hR⟩ | h
    · exact S.head a b p hR hb ho hf
    · exact .inr h

/-- **A call the source activation makes** is matched by a related call the target makes, or the
target escapes. -/
theorem ActSim.calling (S : ActSim H H' C C' re ro support E' Bad e e' R) {a₀ a : Conf Γ env α}
    {c : Invocation Γ M} (ha₀ : Conf.start? e.call e.state = some a₀)
    (hr : Run Γ M (den Γ M) C (.fn e.call e.state) a₀ (.running a))
    (hc : a.Calling Γ M (den Γ M) (.fn e.call e.state) c) :
    (∃ b c', Reaches C' e' b ∧ b.Calling Γ' M' (den Γ' M') (.fn e'.call e'.state) c' ∧
      re ⟨c, a.now⟩ ⟨c', b.now⟩) ∨ Escapes H' C' E' Bad e' := by
  rcases S.reached ha₀ hr with ⟨b, hb, hR⟩ | h
  · rcases S.calls a b c hR hb hc with ⟨b', c', hr', hc', hre⟩ | h
    · exact .inl ⟨b', c', hb.run hr', hc', hre⟩
    · exact .inr h
  · exact .inr h

end

/-! ## The lift to the whole program -/

omit [base ≼ env] in
/-- A value of a given tag is one of its carrier's. -/
private theorem Dyn.of_tag {I : Ty → Type} (y : Dyn I) {t : Ty} (h : y.1 = t) :
    ∃ v : I t, y = ⟨t, v⟩ := by
  obtain ⟨u, v⟩ := y
  cases h
  exact ⟨v, rfl⟩

section
variable (Γ Γ' M M') in
/-- **What the lift asks of a pass**, besides a simulation of each activation, for the
transparent sets `T` and `T'`: related entries call functions the readings treat alike; at a call
the source reads by contract, each reply its contract allows has a related reply the related
call's contract allows in the target, and an unread contract is unread there; and the escape set
is owed. -/
structure LiftPremises (law : Law Γ M) (law' : Law Γ' M') (T : Name → Bool) (T' : Name → Bool)
    (H' : Heads) (re : Entry Γ M → Entry Γ' M' → Prop)
    (ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop) (E' : Obl → Prop) : Prop where
  transparent : ∀ e e', re e e' → Transparent Γ' M' T' e'.call = Transparent Γ M T e.call
  allowed : ∀ c s c' s', re ⟨c, s⟩ ⟨c', s'⟩ → Transparent Γ M T c = false →
    ∀ v s₁, Allowed Γ M law c s v s₁ →
      ∃ v' s₁', Allowed Γ' M' law' c' s' v' s₁' ∧ ro (⟨c.ret, v⟩, s₁) (⟨c'.ret, v'⟩, s₁')
  unsupp : ∀ c s c' s', re ⟨c, s⟩ ⟨c', s'⟩ → Transparent Γ M T c = false →
    ∀ w, Unsupp Γ M law c s w → Unsupp Γ' M' law' c' s' w
  escapeOwed : ∀ o', E' o' → Obl.Owed H' o'

variable (C' : Calls Γ' M') (T' : Name → Bool) (H' : Heads) (E' : Obl → Prop) in
/-- **A target activation that escapes for good**: it runs a transparent function, and an
obligation of the escape set fails in an activation it reaches through transparent calls. -/
def Escaping (e' : Entry Γ' M') : Prop :=
  Transparent Γ' M' T' e'.call = true ∧
    ∃ o' e'' via, E' o' ∧ Reached Γ' M' C' T' e' e'' via ∧ OwnFails Γ' M' H' C' e'' o'

variable (C : Calls Γ M) (C' : Calls Γ' M') (re : Entry Γ M → Entry Γ' M' → Prop)
  (ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop) (Bad : Entry Γ' M' → Prop) in
/-- **The target's reading matches the source's replies up to `Bad`**: at related calls, a
completion of the source's has a related one of the target's, and an unread contract is unread
in the target; or the target's callee is `Bad`. -/
def RepliesMatch : Prop :=
  ∀ c s c' s', re ⟨c, s⟩ ⟨c', s'⟩ →
    (∀ v s₁, C c s (.ends (.done v s₁)) →
      (∃ v' s₁', C' c' s' (.ends (.done v' s₁')) ∧ ro (⟨c.ret, v⟩, s₁) (⟨c'.ret, v'⟩, s₁')) ∨
        Bad ⟨c', s'⟩) ∧
    (∀ w, C c s (.unread w) → C' c' s' (.unread w) ∨ Bad ⟨c', s'⟩)

variable {law : Law Γ M} {law' : Law Γ' M'} {T T' : Name → Bool} {H H' : Heads}
  {re : Entry Γ M → Entry Γ' M' → Prop} {ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop}
  {support : Obl → Obl → Prop} {E' : Obl → Prop}

local notation "C'T" => callsBy Γ' M' law' T'
local notation "BadT" => Escaping (callsBy Γ' M' law' T') T' H' E'

/-- The activation of a transparent call a reached target configuration makes is reached. -/
private theorem Reaches.reached {e' : Entry Γ' M'} {b : Conf Γ' env' β} {c' : Invocation Γ' M'}
    (hb : Reaches C'T e' b) (hc : b.Calling Γ' M' (den Γ' M') (.fn e'.call e'.state) c')
    (hT : Transparent Γ' M' T' c' = true) :
    Reached Γ' M' C'T T' e' ⟨c', b.now⟩ [b.site (.fn e'.call e'.state)] :=
  let ⟨_, hb₀, hr⟩ := hb
  .call_eq .root hb₀ hr hc hT rfl

/-- The target activations a target root reaches: an escape of one of them is an obligation of
the escape set failing in an activation the root reaches. -/
private theorem Escapes.reached {d' e' : Entry Γ' M'} {via : List Site}
    (hr : Reached Γ' M' C'T T' d' e' via) (h : Escapes H' C'T E' BadT e') :
    ∃ o' e'' via', E' o' ∧ Reached Γ' M' C'T T' d' e'' via' ∧ OwnFails Γ' M' H' C'T e'' o' := by
  rcases h with ⟨o', hE, hf⟩ | ⟨b, c', hb, hc, hT', o', e'', via', hE, hr', hf⟩
  · exact ⟨o', e', via, hE, hr, hf⟩
  · exact ⟨o', e'', _, hE, hr.trans ((Reaches.reached hb hc hT').trans hr'), hf⟩

/-- **An escape of a target activation that runs a transparent function** is escaping for
good. -/
private theorem Escapes.escaping {e' : Entry Γ' M'} (hT : Transparent Γ' M' T' e'.call = true)
    (h : Escapes H' C'T E' BadT e') : BadT e' :=
  ⟨hT, Escapes.reached .root h⟩

variable (H H' re ro support E' law law' T T') in
/-- **A simulation of every pair of related activations**, for every source call reading below the
source's reading of `T` whose replies the target's reading of `T'` matches up to `Escaping`.  Below
the real reading, so a pass whose correctness is conditional on facts about the real runs can
state its simulation. -/
abbrev Simulates : Prop :=
  ∀ C : Calls Γ M, (∀ c s o, C c s o → callsBy Γ M law T c s o) →
    RepliesMatch C C'T re ro BadT →
    ∀ e e', re e e' → ∃ R, ActSim H H' C C'T re ro support E' BadT e e' R

/-- The replies of a call the source reads by contract are matched in the target. -/
private theorem contract_match (P : LiftPremises Γ Γ' M M' law law' T T' H' re ro E')
    {c : Invocation Γ M} {s : Γ.S} {c' : Invocation Γ' M'} {s' : Γ'.S}
    (hre : re ⟨c, s⟩ ⟨c', s'⟩) (hT : Transparent Γ M T c = false) :
    (∀ v s₁, byContract Γ M law c s (.ends (.done v s₁)) →
      ∃ v' s₁', C'T c' s' (.ends (.done v' s₁')) ∧ ro (⟨c.ret, v⟩, s₁) (⟨c'.ret, v'⟩, s₁')) ∧
    (∀ w, byContract Γ M law c s (.unread w) → C'T c' s' (.unread w)) := by
  have hT' : Transparent Γ' M' T' c' = false := (P.transparent _ _ hre).trans hT
  refine ⟨fun v s₁ h => ?_, fun w h => (callsBy_opaque hT').mpr (P.unsupp c s c' s' hre hT w h)⟩
  obtain ⟨v', s₁', hv', hro⟩ := P.allowed c s c' s' hre hT v s₁ h
  exact ⟨v', s₁', (callsBy_opaque hT').mpr hv', hro⟩

/-- **The source's reading to every depth has replies the target's reading matches**, by
induction on the depth: a call read by contract by its contract, a transparent call by the
simulation of its activation under the reading one level down. -/
theorem repliesMatch_reading (P : LiftPremises Γ Γ' M M' law law' T T' H' re ro E')
    (sim : Simulates law law' T T' H H' re ro support E') :
    ∀ n, RepliesMatch (reading Γ M law T n) C'T re ro BadT := by
  intro n
  induction n with
  | zero =>
    intro c s c' s' hre
    exact ⟨fun v s₁ h => .inl ((contract_match P hre h.1).1 v s₁ h.2),
      fun w h => .inl ((contract_match P hre h.1).2 w h.2)⟩
  | succ n ih =>
    intro c s c' s' hre
    cases hT : Transparent Γ M T c with
    | false =>
      have hc := contract_match P hre hT
      refine ⟨fun v s₁ h => ?_, fun w h => ?_⟩
      · simp only [reading, hT, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl (hc.1 v s₁ h)
      · simp only [reading, hT, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl (hc.2 w h)
    | true =>
      have hT' : Transparent Γ' M' T' c' = true := (P.transparent _ _ hre).trans hT
      obtain ⟨R, S⟩ := sim _ (fun _ _ _ h => ⟨n, h⟩) ih ⟨c, s⟩ ⟨c', s'⟩ hre
      refine ⟨fun v s₁ h => ?_, fun w h => ?_⟩
      · simp only [reading, hT, ↓reduceIte] at h
        rcases S.ends_done (v := ⟨c.ret, v⟩) h with ⟨⟨y, ys⟩, hy, hro⟩ | h'
        · obtain ⟨v', rfl⟩ := Dyn.of_tag y (Ends.done_ret hy)
          exact .inl ⟨v', ys, (callsBy_transparent hT').mpr hy, hro⟩
        · exact .inr (Escapes.escaping hT' h')
      · simp only [reading, hT, ↓reduceIte] at h
        exact h.elim

/-- **The source's reading has replies the target's reading matches.** -/
theorem repliesMatch_callsBy (P : LiftPremises Γ Γ' M M' law law' T T' H' re ro E')
    (sim : Simulates law law' T T' H H' re ro support E') :
    RepliesMatch (callsBy Γ M law T) C'T re ro BadT := fun c s c' s' hre =>
  ⟨fun v s₁ ⟨n, h⟩ => (repliesMatch_reading P sim n c s c' s' hre).1 v s₁ h,
    fun w ⟨n, h⟩ => (repliesMatch_reading P sim n c s c' s' hre).2 w h⟩

/-- **Every activation a source root reaches has a related one the target root reaches**, or an
obligation of the escape set fails in an activation the target root reaches. -/
theorem reached_match (P : LiftPremises Γ Γ' M M' law law' T T' H' re ro E')
    (sim : Simulates law law' T T' H H' re ro support E') {d e : Entry Γ M} {via : List Site}
    (h : Reached Γ M (callsBy Γ M law T) T d e via) {d' : Entry Γ' M'} (hd : re d d') :
    (∃ e' via', Reached Γ' M' C'T T' d' e' via' ∧ re e e') ∨
      ∃ o' e'' via', E' o' ∧ Reached Γ' M' C'T T' d' e'' via' ∧ OwnFails Γ' M' H' C'T e'' o' := by
  induction h with
  | root => exact .inl ⟨d', [], .root, hd⟩
  | call _ ha₀ hrun hcall hT ih =>
    rcases ih with ⟨e', via', hr', hre⟩ | h
    · obtain ⟨R, S⟩ := sim _ (fun _ _ _ h => h) (repliesMatch_callsBy P sim) _ _ hre
      rcases S.calling ha₀ hrun hcall with ⟨b, c', hb, hc, hre'⟩ | h
      · have hT' : Transparent Γ' M' T' c' = true := (P.transparent _ _ hre').trans hT
        exact .inl ⟨_, _, hr'.trans (Reaches.reached hb hc hT'), hre'⟩
      · exact .inr (Escapes.reached hr' h)
    · exact .inr h

end

section
variable {law : Law Γ M} {law' : Law Γ' M'} {H H' : Heads} {roots : Name → Prop}
  {roots' : Name → Prop} {re : Entry Γ M → Entry Γ' M' → Prop}
  {ro : Dyn Γ.I × Γ.S → Dyn Γ'.I × Γ'.S → Prop} {support : Obl → Obl → Prop} {E' : Obl → Prop}

/-- **The lift to the whole program**: a simulation of every pair of related activations gives
coverage of the whole-program systems, the support widened by the escape set. -/
theorem whole_covers (P : LiftPremises Γ Γ' M M' law law' allFns allFns H' re ro E')
    (sim : Simulates law law' allFns allFns H H' re ro support E')
    (entry : ∀ d, (Whole Γ M law H roots).admitted d →
      ∃ d', re d d' ∧ (Whole Γ' M' law' H' roots').admitted d')
    (owed : ∀ o o', Obl.Owed H o → support o o' → Obl.Owed H' o') :
    Covers (Whole Γ M law H roots) (Whole Γ' M' law' H' roots') re ro
      (fun o o' => support o o' ∨ E' o') where
  entry := entry
  owed o o' ho h := h.elim (owed o o' ho) (P.escapeOwed o')
  fails d o hd ho hf := by
    obtain ⟨e, via, hr, hfe⟩ := hf
    obtain ⟨d', hre, had'⟩ := entry d hd
    rcases reached_match P sim hr hre with ⟨e', via', hr', hre'⟩ | ⟨o', e'', via', hE, hr', hf'⟩
    · obtain ⟨R, S⟩ := sim _ (fun _ _ _ h => h) (repliesMatch_callsBy P sim) _ _ hre'
      rcases S.ownFails ho hfe with ⟨o', hs, hf'⟩ | h
      · exact ⟨d', hre, had', o', .inl hs, e', via', hr', hf'⟩
      · obtain ⟨o', e'', via'', hE, hr'', hf''⟩ := Escapes.reached hr' h
        exact ⟨d', hre, had', o', .inr hE, e'', via'', hr'', hf''⟩
    · exact ⟨d', hre, had', o', .inr hE, e'', via', hr', hf'⟩
  done d x hd hx := by
    obtain ⟨d', hre, had'⟩ := entry d hd
    obtain ⟨R, S⟩ := sim _ (fun _ _ _ h => h) (repliesMatch_callsBy P sim) _ _ hre
    rcases S.ends_done hx with ⟨y, hy, hro⟩ | h
    · exact ⟨d', hre, had', .inl ⟨y, hy, hro⟩⟩
    · obtain ⟨o', e'', via, hE, hr, hf⟩ := Escapes.reached .root h
      exact ⟨d', hre, had', .inr ⟨o', P.escapeOwed o' hE, e'', via, hr, hf⟩⟩

/-- **The lift of an exact pass**: with no escape, a simulation of every pair
of related activations gives exact coverage of the whole-program systems. -/
theorem whole_coversExact
    (P : LiftPremises Γ Γ' M M' law law' allFns allFns H' re ro (fun _ => False))
    (sim : Simulates law law' allFns allFns H H' re ro support (fun _ => False))
    (entry : ∀ d, (Whole Γ M law H roots).admitted d →
      ∃ d', re d d' ∧ (Whole Γ' M' law' H' roots').admitted d')
    (owed : ∀ o o', Obl.Owed H o → support o o' → Obl.Owed H' o') :
    CoversExact (Whole Γ M law H roots) (Whole Γ' M' law' H' roots') re ro support where
  entry := entry
  owed := owed
  fails d o hd ho hf := by
    obtain ⟨e, he, hae, o', hs, hfe⟩ := (whole_covers P sim entry owed).fails d o hd ho hf
    exact ⟨e, he, hae, o', hs.resolve_right id, hfe⟩
  done d x hd hx := by
    obtain ⟨d', hre, had'⟩ := entry d hd
    obtain ⟨R, S⟩ := sim _ (fun _ _ _ h => h) (repliesMatch_callsBy P sim) _ _ hre
    rcases S.ends_done hx with ⟨y, hy, hro⟩ | h
    · exact ⟨d', hre, had', y, hy, hro⟩
    · obtain ⟨_, _, _, hE, -⟩ := Escapes.reached .root h
      exact hE.elim

end

end


/-! ## Monotonicity in the call reading

A call law that allows fewer replies reads fewer runs: each run, activation reached and failure
under the stronger reading is one under the weaker, so the whole program and the modular reading
under it are covered, exactly and at the identities, by the same systems under the weaker one.
A pass proved at a stronger law than the next pass's composes with it through these. -/

section
variable {env : Env Unit} [base ≼ env] {α : Type} {Γ : Interp} {M : Module.Raw env α}
  {C C' : Calls Γ M}

/-- The activations reached are monotone in the call reading. -/
theorem Reached.mono_calls (h : ∀ c s o, C c s o → C' c s o) {T : Name → Bool} {d e : Entry Γ M}
    {via : List Site} (hr : Reached Γ M C T d e via) : Reached Γ M C' T d e via := by
  induction hr with
  | root => exact .root
  | call _ ha₀ hrun hc hT ih => exact .call ih ha₀ (hrun.mono h) hc hT

/-- An activation's own failures are monotone in the call reading. -/
theorem OwnFails.mono_calls (h : ∀ c s o, C c s o → C' c s o) {H : Heads} {e : Entry Γ M} :
    ∀ {o}, OwnFails Γ M H C e o → OwnFails Γ M H C' e o
  | .check _, hf => hf.imp (fun ⟨c, hc⟩ => ⟨c, Ends.mono h hc⟩) (fun ⟨w, hw⟩ => ⟨w, Ends.mono h hw⟩)
  | .head _, ⟨a₀, a, ha₀, hr, hf⟩ => ⟨a₀, a, ha₀, hr.mono h, hf⟩

variable {law law' : Law Γ M} {H : Heads}

/-- A contract step under a law is one under a weaker one. -/
theorem byContract.law_mono (hl : ∀ c s v s', law' c s v s' → law c s v s') {c : Invocation Γ M}
    {s : Γ.S} : ∀ {o}, byContract Γ M law' c s o → byContract Γ M law c s o
  | .ends (.done ..), ⟨hp, hf, hw⟩ => ⟨hp, hf, ⟨hl _ _ _ _ hw.1, hw.2⟩⟩
  | .unread _, ⟨v, s', hw, hu⟩ => ⟨v, s', ⟨hl _ _ _ _ hw.1, hw.2⟩, hu⟩
  | .ends (.failed ..), hb | .ends (.unsupported ..), hb | .ends (.blocked _), hb => hb.elim

/-- The reading of a law to a depth is part of the reading of a weaker one to that depth. -/
theorem reading.law_mono (hl : ∀ c s v s', law' c s v s' → law c s v s') (T : Name → Bool) :
    ∀ n c s o, reading Γ M law' T n c s o → reading Γ M law T n c s o
  | 0, _, _, _, ⟨hT, hb⟩ => ⟨hT, byContract.law_mono hl hb⟩
  | n + 1, c, s, o, hr => by
    unfold reading at hr ⊢
    split
    · next hT =>
      simp only [hT, ↓reduceIte] at hr
      exact hr.mono (reading.law_mono hl T n)
    · next hT =>
      simp only [hT, Bool.false_eq_true, ↓reduceIte] at hr
      exact byContract.law_mono hl hr

/-- **The reading of a law is part of the reading of a weaker one.** -/
theorem callsBy.law_mono (hl : ∀ c s v s', law' c s v s' → law c s v s') (T : Name → Bool) :
    ∀ c s o, callsBy Γ M law' T c s o → callsBy Γ M law T c s o :=
  fun c s o ⟨n, hn⟩ => ⟨n, reading.law_mono hl T n c s o hn⟩

/-- **The whole program is monotone in its call reading**: under a law whose reading has fewer
replies, it is covered, exactly, by the whole program under the weaker one. -/
theorem whole_calls_mono {roots : Name → Prop}
    (hC : ∀ c s o, callsBy Γ M law' allFns c s o → callsBy Γ M law allFns c s o) :
    CoversExact (Whole Γ M law' H roots) (Whole Γ M law H roots) (· = ·) (· = ·) (· = ·) where
  entry d hd := ⟨d, rfl, hd⟩
  owed _ _ ho h := h ▸ ho
  fails d o hd _ hf :=
    let ⟨e, via, hr, hfe⟩ := hf
    ⟨d, rfl, hd, o, rfl, e, via, hr.mono_calls hC, hfe.mono_calls hC⟩
  done d x hd hx := ⟨d, rfl, hd, x, Ends.mono hC hx, rfl⟩

/-- **The whole program is monotone in its call law.** -/
theorem whole_law_mono {roots : Name → Prop} (hl : ∀ c s v s', law' c s v s' → law c s v s') :
    CoversExact (Whole Γ M law' H roots) (Whole Γ M law H roots) (· = ·) (· = ·) (· = ·) :=
  whole_calls_mono (callsBy.law_mono hl allFns)

/-- **The modular reading is monotone in its call reading.** -/
theorem modular_calls_mono {T : Name → Bool}
    (hC : ∀ c s o, callsBy Γ M law' T c s o → callsBy Γ M law T c s o) :
    CoversExact (Modular Γ M law' H T) (Modular Γ M law H T) (· = ·) (· = ·) (· = ·) where
  entry d hd := ⟨d, rfl, hd⟩
  owed _ _ ho h := h ▸ ho
  fails d o hd _ hf :=
    let ⟨e, hr, hfe⟩ := hf
    ⟨d, rfl, hd, o, rfl, e, hr.mono_calls hC, hfe.mono_calls hC⟩
  done d x hd hx := ⟨d, rfl, hd, x, Ends.mono hC hx, rfl⟩

/-- **The whole program is monotone in its roots**, on the admitted entries: where the roots of
every admitted entry under `roots` are roots under `roots'`, it is covered, exactly, by the whole
program from `roots'`.  The roots are read only at an admitted entry's function, which is one of
the module's: a root set needs to hold only of the functions an analysis names. -/
theorem whole_roots_mono {roots roots' : Name → Prop}
    (hr : ∀ d, (Whole Γ M law H roots).admitted d → roots' d.call.fn.name) :
    CoversExact (Whole Γ M law H roots) (Whole Γ M law H roots') (· = ·) (· = ·) (· = ·) where
  entry d hd := ⟨d, rfl, hr d hd, hd.2⟩
  owed _ _ ho h := h ▸ ho
  fails d o hd _ hf := ⟨d, rfl, ⟨hr d hd, hd.2⟩, o, rfl, hf⟩
  done d x hd hx := ⟨d, rfl, ⟨hr d hd, hd.2⟩, x, hx, rfl⟩

/-- **The modular reading is monotone in its call law.** -/
theorem modular_law_mono {T : Name → Bool} (hl : ∀ c s v s', law' c s v s' → law c s v s') :
    CoversExact (Modular Γ M law' H T) (Modular Γ M law H T) (· = ·) (· = ·) (· = ·) :=
  modular_calls_mono (callsBy.law_mono hl T)

end

end

end Strata.Dyn.ContractSem
