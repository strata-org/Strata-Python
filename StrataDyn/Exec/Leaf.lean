/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem

set_option autoImplicit false

/-!
# A rule's tree read at a world

`leaf t w` follows the world's updates from `w` to the tree's first leaf, a result or a stop, and
the world there; a choice or a request is no leaf (`none`). It reads a tree alone, with no state
of the contract semantics, so a product definition may use it. A fact stated with it is about the
tree, not about the machine's steps: how a run of the contract semantics reaches the leaf and what
it does there are separate statements. In particular the contract semantics declines a
world-changing update inside a region (`ContractSem/Step.lean`), so there `xs + ys` on two lists, or
`1 + "a"`, ends unsupported, where `leaf` follows the update.
The names are in the contract semantics' namespace, beside
the runs that they describe.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

section
variable {ε : Eff} {E α : Type}

/-- **The first leaf of `t` from the world `w`**, with the world there: through updates only. -/
noncomputable def leaf (t : Sem ε E α) : ε.W → Option ((α ⊕ Stop E) × ε.W) :=
  Exec.Sem.rec (motive_1 := fun _ => ε.W → Option ((α ⊕ Stop E) × ε.W))
    (motive_2 := fun _ => Option ((α ⊕ Stop E) × ε.W))
    (fun a w => some (.inl a, w)) (fun s w => some (.inr s, w))
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ ih w => ih w) (fun w _ ih => ih w) t

/-- A result is its own leaf. -/
theorem leaf_ret (a : α) (w : ε.W) : leaf (Sem.ret a : Sem ε E α) w = some (.inl a, w) := rfl

/-- A stop is its own leaf. -/
theorem leaf_stop (s : Stop E) (w : ε.W) : leaf (Sem.stop s : Sem ε E α) w = some (.inr s, w) :=
  rfl

/-- An update's leaf is its continuation's, from the world that the update makes. -/
theorem leaf_update (f : ε.W → ε.W × Sem ε E α) (w : ε.W) :
    leaf (Sem.update f) w = leaf (f w).2 (f w).1 := rfl

end

end

end Strata.Dyn.ContractSem
