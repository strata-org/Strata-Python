/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# Safety coverage

A system of runs (`Sys`) has entries, some admitted, completions, obligations, some owed, and the
obligations that fail on a finite run from an entry.  **Safety coverage** from `A` to `B`
(`Covers`), at a relation of entries, a relation of completions and a support map from `A`'s
obligations to sets of `B`'s, says:

* every admitted `A` entry has a related admitted `B` entry;
* an owed obligation's support is owed;
* every owed obligation that fails from an admitted `A` entry has some obligation of its support
  failing from a related admitted `B` entry;
* every completion from an admitted `A` entry has, from a related admitted `B` entry, a related
  completion or an owed failure.

It is not inclusion of runs: a target that only fails covers every source completion.  It
reflects safety (`Covers.safe`).
-/

namespace Strata.Dyn.ContractSem

@[expose] public section

universe u v w

/-- **A system of runs**, its entries, completions and obligations at any universes, so that
systems of two semantics (Dyn's, whose entries are in `Type`, and Core's, in `Type 1`) are
related by one notion of coverage. -/
structure Sys where
  Entry : Type u
  Out : Type v
  Obl : Type w
  admitted : Entry → Prop
  done : Entry → Out → Prop
  fails : Entry → Obl → Prop
  owed : Obl → Prop

/-- **Safety coverage** from `A` to `B`. -/
structure Covers (A B : Sys) (re : A.Entry → B.Entry → Prop) (ro : A.Out → B.Out → Prop)
    (support : A.Obl → B.Obl → Prop) : Prop where
  entry : ∀ d, A.admitted d → ∃ e, re d e ∧ B.admitted e
  owed : ∀ o o', A.owed o → support o o' → B.owed o'
  fails : ∀ d o, A.admitted d → A.owed o → A.fails d o →
    ∃ e, re d e ∧ B.admitted e ∧ ∃ o', support o o' ∧ B.fails e o'
  done : ∀ d x, A.admitted d → A.done d x →
    ∃ e, re d e ∧ B.admitted e ∧ ((∃ y, B.done e y ∧ ro x y) ∨ ∃ o', B.owed o' ∧ B.fails e o')

variable {A B : Sys}

/-- **Coverage reflects safety**: if no owed obligation fails from an admitted target entry, none
fails from an admitted source entry. -/
theorem Covers.safe {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
    {support : A.Obl → B.Obl → Prop} (h : Covers A B re ro support)
    (hB : ∀ e o, B.admitted e → B.owed o → ¬ B.fails e o) :
    ∀ d o, A.admitted d → A.owed o → ¬ A.fails d o := by
  intro d o hd ho hf
  obtain ⟨e, -, hae, o', hs, hfe⟩ := h.fails d o hd ho hf
  exact hB e o' hae (h.owed o o' ho hs) hfe

end

end Strata.Dyn.ContractSem
