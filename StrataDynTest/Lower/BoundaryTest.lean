/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Demote

set_option autoImplicit false

/-!
# The shape the conversion takes

A stage the conversion takes is demoted under the target's binders (`DemotedUnder`), demotion's
shape at the instruction that keeps a binder's regions (`DemotedBy`).  It unfolds to a
conjunction: plain control under the binders, no block parameters, and every reference a private
cell, which a function's own blocks keep, the blocks of the regions they hold not looked into.
-/

namespace Strata.Dyn.BoundaryTest

variable {env : Env Unit} [base ≼ env] {α : Type}

example (binder : Name → Bool) (m : Module.Raw env α) :
    DemotedUnder binder m ↔ PlainControlUnder binder m ∧ NoBlockParams m ∧ PrivateCells m :=
  Iff.rfl

example (fn : Func env α) :
    fn.PrivateCells ↔
      (∀ p ∈ fn.params, p.type.isRef = false) ∧ ∀ b ∈ fn.blocks, b.PrivateCellsIn fn.entryCells.contains :=
  Iff.rfl

end Strata.Dyn.BoundaryTest
