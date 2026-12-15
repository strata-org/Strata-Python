/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Demote
public import StrataDyn.Core.Vocab
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The shape the conversion to Core reads

The shapes of a module's bodies are in `StrataDyn/Shape.lean` and `StrataDyn/Demote.lean`.  The
conversion to Core (`StrataDyn/Lower/Convert.lean`) reads a demoted module in which the logical
binders of the Core vocabulary (`Core.logicalOwner`, the quantifiers) and the loop invariants
keep their regions (`Core.keepsRegions`), which are expressions, and its functions' contracts:

* `DemotedUnder binder` (`StrataDyn/Demote.lean`): `Demoted`, but that an instruction applying an operation `binder` holds
  of may keep its regions.  A demoted module is one under any binder (`Demoted.under`): this
  file's one theorem.
* `ContractsPlain`: the regions of every contract, its clauses and the regions of its `writes`
  frame, are bodies in plain control, the logical binders' regions kept; a `writes` frame names
  no cell, only an extern has one, and no contract has a `reads` frame.  An extern's frame is a
  premise the threading of the heap states after each call of it; a function with a body has
  none: the lowering checks one written empty at the body's exits (`Func.IsCheckedBody`), the
  threading of the heap states it after each call and consumes it, and refuses any other, which
  would be a claim about the body that nothing checks.  What more a
  region must be for a clause to become an expression, Convert decides as it reads it.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- A demoted module is demoted under any binders. -/
theorem Demoted.under {m : Module.Raw env α} (binder : Name → Bool) (h : Demoted m) :
    DemotedUnder binder m :=
  ⟨PlainControl.under binder h.1, h.2.1, h.2.2⟩

/-- The function has a `writes` frame only if it is an extern: a frame is a premise of an
extern.  A body's frame written empty the lowering checks at its exits and the threading of the
heap consumes (`Lower.Stage.thread`), so no body the conversion to Core reads has one. -/
@[expose] def Func.FramedExtern (fn : Func env α) : Prop := fn.extern ∨ fn.contract.writes.isNone

instance (fn : Func env α) : Decidable fn.FramedExtern :=
  inferInstanceAs (Decidable (fn.extern ∨ fn.contract.writes.isNone))

/-- The function has a body and its `writes` frame is written empty, `writes()`: the frame the
lowering checks at the body's exits and the threading of the heap states after each call of it
(`Lower.Stage.thread`).  A frame that names no object but is not written empty, a region returning
`core.noLoc` say, is not one, and threading refuses it as a frame nothing checks. -/
@[expose] def Func.IsCheckedBody (fn : Func env α) : Prop :=
  fn.extern = false ∧ fn.contract.writes.map (·.isEmpty) = some true

instance (fn : Func env α) : Decidable fn.IsCheckedBody :=
  inferInstanceAs (Decidable (fn.extern = false ∧ fn.contract.writes.map (·.isEmpty) = some true))

/-- The contract of the function is one the conversion to Core reads: every block of every
region of it, the clauses' and the frame regions', is in plain control, the logical binders'
regions kept, its `writes` frame names no cell and is an extern's (`Func.FramedExtern`), and it
has no `reads` frame. -/
@[expose] def Func.ContractPlain (fn : Func env α) : Prop :=
  (∀ r ∈ fn.contract.regions, ∀ b ∈ r.blocks, b.PlainControlUnder Core.logicalOwner) ∧
    FrameEntry.cellsOf fn.contract.writes = [] ∧ fn.FramedExtern ∧ fn.contract.reads.isNone

instance (fn : Func env α) : Decidable fn.ContractPlain :=
  inferInstanceAs (Decidable
    ((∀ r ∈ fn.contract.regions, ∀ b ∈ r.blocks, b.PlainControlUnder Core.logicalOwner) ∧
      FrameEntry.cellsOf fn.contract.writes = [] ∧ fn.FramedExtern ∧ fn.contract.reads.isNone))

/-- Every function's contract is one the conversion to Core reads. -/
@[expose] def ContractsPlain (m : Module.Raw env α) : Prop := ∀ fn ∈ m.funcs, fn.ContractPlain

instance (m : Module.Raw env α) : Decidable (ContractsPlain m) :=
  inferInstanceAs (Decidable (∀ fn ∈ m.funcs, fn.ContractPlain))

end

end Strata.Dyn
