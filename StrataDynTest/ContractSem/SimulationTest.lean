/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Simulation

set_option autoImplicit false

/-!
# The identity pass, simulated by itself

The simulation method (`StrataDyn/ContractSem/Simulation.lean`) at its simplest pass: every module
simulated by itself, at every interpretation and call law, with configurations related by
equality, entries, completions and obligations by the identity, and no escape.  Each activation
simulates itself, each source step matched by the same step (`identity_actSim`); with the lift's
premises (`identity_liftPremises`) the lift gives coverage of the whole program by itself, plain
(`identity_whole_covers`) and exact (`identity_whole_coversExact`).  So every clause of `ActSim`
and `LiftPremises` can be met at once, by a relation that relates every reached configuration.

These cover the lift's interface, not the semantics: exact coverage of a system by itself holds of
every system, whatever it admits, ends in or fails, so the last two pin nothing of the whole
program.  `StrataDynTest/ContractSem/MiniTest.lean` pins what it admits, ends in and fails.
-/

namespace Strata.Dyn.ContractSemTest.Simulation

open Exec ContractSem

variable {env : Env Unit} [base ≼ env] {α : Type} {Γ : ContractSem.Interp} {M : Module.Raw env α}
  {law : Law Γ M} {H : Heads}

/-- **An activation simulates itself**, its calls read by any reading below the whole program's
and the target's by the whole program's: equal configurations, each source step the same target
step, each end, failure, head visit and call the target's own, with no escape. -/
theorem identity_actSim {C : Calls Γ M} (hC : ∀ c s o, C c s o → callsBy Γ M law allFns c s o)
    (e : Entry Γ M) :
    ActSim H H C (callsBy Γ M law allFns) (· = ·) (· = ·) (· = ·) (fun _ => False)
      (Escaping (callsBy Γ M law allFns) allFns H (fun _ => False)) e e (· = ·) where
  start a₀ ha₀ := .inl ⟨a₀, ha₀, rfl⟩
  unstarted hn := .inl ⟨_, rfl, .inr ⟨_, .inr ⟨hn, rfl⟩⟩⟩
  step a b a' hab _ hs := by
    subst hab
    exact .inl ⟨a', .cons (hs.mono hC) (.refl a'), rfl⟩
  done a b v s hab _ hs := by
    subst hab
    exact .inl ⟨v, s, .ended (hs.mono hC), rfl⟩
  fails a b x p hab hb hs hp := by
    subst hab
    obtain ⟨b₀, hb₀, hr⟩ := hb
    have hx : Ends Γ M (callsBy Γ M law allFns) e x :=
      .inl ⟨b₀, hb₀, hr.trans (.ended (hs.mono hC))⟩
    refine .inl ⟨.check p, rfl, ?_⟩
    rcases hp with ⟨c, rfl⟩ | ⟨w, rfl⟩
    · exact .inl ⟨c, hx⟩
    · exact .inr ⟨w, hx⟩
  head a b p hab hb _ hf := by
    subst hab
    obtain ⟨b₀, hb₀, hr⟩ := hb
    exact .inl ⟨.head p, rfl, b₀, a, hb₀, hr, hf⟩
  calls a b c hab _ hc := by
    subst hab
    exact .inl ⟨a, c, .refl a, hc, rfl⟩

/-- **Every pair of related activations simulates**: the identity pass meets the lift's
simulation premise, at the relation of equal configurations. -/
theorem identity_simulates :
    Simulates law law allFns allFns H H (· = ·) (· = ·) (· = ·) (fun _ => False) := by
  intro C hC _ e e' he
  subst he
  exact ⟨(· = ·), identity_actSim hC e⟩

/-- **The identity pass meets the lift's other premises**: it reads the same functions by body,
each contract reply is its own, and there is no escape to owe. -/
theorem identity_liftPremises :
    LiftPremises Γ Γ M M law law allFns allFns H (· = ·) (· = ·) (fun _ => False) where
  transparent e e' he := by subst he; rfl
  allowed c s c' s' he _ v s₁ hv := by
    cases he
    exact ⟨v, s₁, hv, rfl⟩
  unsupp c s c' s' he _ w hw := by
    cases he
    exact hw
  escapeOwed _ h := h.elim

/-- **The lift of the identity pass**: the whole program covers itself, at the identities, each
owed obligation supported by itself or by the empty escape set. -/
theorem identity_whole_covers {roots : Name → Prop} :
    Covers (Whole Γ M law H roots) (Whole Γ M law H roots) (· = ·) (· = ·)
      (fun o o' => o = o' ∨ False) :=
  whole_covers identity_liftPremises identity_simulates (fun d hd => ⟨d, rfl, hd⟩)
    (fun _ _ ho h => h ▸ ho)

/-- **The exact lift of the identity pass**: with no escape, the whole program covers itself
exactly, at the identities, as every system does. -/
theorem identity_whole_coversExact {roots : Name → Prop} :
    CoversExact (Whole Γ M law H roots) (Whole Γ M law H roots) (· = ·) (· = ·) (· = ·) :=
  whole_coversExact identity_liftPremises identity_simulates (fun d hd => ⟨d, rfl, hd⟩)
    (fun _ _ ho h => h ▸ ho)

end Strata.Dyn.ContractSemTest.Simulation
