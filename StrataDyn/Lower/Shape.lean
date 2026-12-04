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

* `DemotedUnder binder`: `Demoted`, but that an instruction applying an operation `binder` holds
  of may keep its regions.  A demoted module is one under any binder (`Demoted.under`): this
  file's one theorem, it stays beside the two predicates it relates.
* `ContractsPlain`: the regions of every contract, its clauses and the regions of its `writes`
  frame, are bodies in plain control, the logical binders' regions kept; a `writes` frame names
  no cell, only an extern has one, and no contract has a `reads` frame.  An extern's frame is a
  premise the threading of the heap states after each call of it; a function with a body has
  none, since its frame would be a claim about the body that nothing checks.  What more a region
  must be for a clause to become an expression, Convert decides as it reads it.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- `Demoted`, but that an instruction applying an operation `binder` holds of may keep its
regions. -/
@[expose] def DemotedUnder (binder : Name → Bool) (m : Module.Raw env α) : Prop :=
  PlainControlUnder binder m ∧ NoBlockParams m ∧ PrivateCells m

instance (binder : Name → Bool) (m : Module.Raw env α) : Decidable (DemotedUnder binder m) :=
  inferInstanceAs (Decidable (PlainControlUnder binder m ∧ NoBlockParams m ∧ PrivateCells m))

/-- A demoted module is demoted under any binders. -/
theorem Demoted.under {m : Module.Raw env α} (binder : Name → Bool) (h : Demoted m) :
    DemotedUnder binder m :=
  ⟨h.1.under binder, h.2.1, h.2.2⟩

/-- The function has a `writes` frame only if it is an extern: a frame is a premise of an
extern, and a claim about a body that nothing checks. -/
@[expose] def Func.FramedExtern (fn : Func env α) : Prop := fn.extern ∨ fn.contract.writes.isNone

instance (fn : Func env α) : Decidable fn.FramedExtern :=
  inferInstanceAs (Decidable (fn.extern ∨ fn.contract.writes.isNone))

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
