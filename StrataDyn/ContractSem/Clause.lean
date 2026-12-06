/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Step

set_option autoImplicit false

/-!
# What a clause means

A contract region (a clause, a frame region, an invariant, a binder's body) is run by the step
relation as a contract region's activation (`Root.spec`): it sees the values it may see, the state
at the call, the current state and the bracket depth it starts in, makes no call, allocates
nothing and writes nothing.  The region of `old` is run inside the activation that reaches it, as
a frame of its own inside the entry-state bracket.  A region's value (`Region.den`) is

* **unsupported** when some run reaches a gap, a call, an allocation, a bind, a write, a havoc of
  the state or an ill-typed step;
* else **the value** every run returns, when every run ends by returning it (`Must`, the demonic
  total-correctness precondition, an inductive predicate over the step relation);
* else **undefined**: some run fails, blocks at a false assumption, does not end, or disagrees
  with another.

An assumption in a contract region is part of the region's domain: where it is false the region
has no value, as where its run fails, so a checked clause fails there and a free one assumes
nothing, and a strict binder with such an index is undefined.

The denotation is defined by recursion on the regions' nesting (`Region.depth`): the binders of a
region read their bodies, which are nested in it, at the denotation already defined for them.

A clause *holds* when its value is true.  What a caller relies on of a clause (`Clause.Ok`): a
checked clause holds; a free one is undefined or holds, so an undefined free clause assumes
nothing.  A checked clause fails, at the call or at an exit, by the verdict of the clauses read in
order (`Verdict.ofChecked`): the first that is undefined or false.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-! ## The nesting of regions -/

mutual
/-- The nesting depth of a region: one more than the deepest of its instructions' and
terminators' regions. -/
def Region.depth : Region env α → Nat
  | ⟨⟨bs⟩⟩ => Block.depthList bs + 1

/-- The deepest region of the blocks' instructions and terminators. -/
def Block.depthList : List (Block env α) → Nat
  | [] => 0
  | ⟨_, _, ⟨is⟩, t, _⟩ :: bs =>
    max (max (Instruction.depthList is) (Terminator.depth t)) (Block.depthList bs)

/-- The deepest region of the instructions. -/
def Instruction.depthList : List (Instruction env α) → Nat
  | [] => 0
  | .const .. :: is => Instruction.depthList is
  | .apply _ _ _ _ _ _ ⟨rs⟩ :: is => max (Region.depthList rs) (Instruction.depthList is)

/-- The deepest region of the terminator. -/
def Terminator.depth : Terminator env α → Nat
  | .apply _ _ _ _ _ ⟨rs⟩ => Region.depthList rs

/-- The deepest of the regions. -/
def Region.depthList : List (Region env α) → Nat
  | [] => 0
  | r :: rs => max (Region.depth r) (Region.depthList rs)
end

/-! ## Total correctness -/

/-- **Every run from `a` ends, in an end that satisfies `Q`**: `a` has a step, every step to a
configuration leads to one from which this holds again, and every step to an end ends in `Q`.
Inductive, so every run is finite; demonic, so every choice is taken. -/
inductive Must {S F : Type} (step : S → Trace.Config S F → Prop) (Q : F → Prop) : S → Prop where
  | intro {a : S} : (∃ x, step a x) → (∀ a', step a (.running a') → Must step Q a') →
      (∀ f, step a (.ended f) → Q f) → Must step Q a

/-! ## The denotation -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- A contract region's call reading: it makes no call, so none is ever asked. -/
def noCalls : Calls Γ M := fun _ _ _ => False

open Classical in
/-- **The value of a contract region** `r`, run on `args` in the context `ctx`.  See the module's
documentation. -/
noncomputable def Region.den (r : Region env α) (ctx : Ctx (Dyn Γ.I) Γ.S)
    (args : List (Dyn Γ.I)) : SpecVal (Dyn Γ.I) :=
  let D : Den Γ env α := fun r' ctx' args' =>
    if _h : Region.depth r' < Region.depth r then Region.den r' ctx' args'
    else .unsupported .declined
  match (Conf.region? r ctx args : Option (Conf Γ env α)) with
  | none => .unsupported .illTyped
  | some a =>
    if ∃ via q, Run Γ M D (noCalls Γ M) .spec a (.ended (.unsupported via q .illTyped)) then
      .unsupported .illTyped
    else if ∃ via q, Run Γ M D (noCalls Γ M) .spec a (.ended (.unsupported via q .declined)) then
      .unsupported .declined
    else if h : ∃ v, Must (Step Γ M D (noCalls Γ M) .spec) (fun f => ∃ s, f = .done v s) a then
      .value h.choose
    else .undefined
termination_by Region.depth r

/-- The region denotation that the run of `r` reads its binders by: the denotation of the regions
nested in it. -/
noncomputable def Region.nestedDen (r : Region env α) : Den Γ env α := fun r' ctx' args' =>
  if _h : Region.depth r' < Region.depth r then Region.den Γ M r' ctx' args'
  else .unsupported .declined

open Classical in
/-- The denotation of `r`, unfolded once. -/
theorem Region.den_eq (r : Region env α) (ctx : Ctx (Dyn Γ.I) Γ.S) (args : List (Dyn Γ.I)) :
    Region.den Γ M r ctx args =
      match (Conf.region? r ctx args : Option (Conf Γ env α)) with
      | none => .unsupported .illTyped
      | some a =>
        if ∃ via q, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a
            (.ended (.unsupported via q .illTyped)) then .unsupported .illTyped
        else if ∃ via q, Run Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec a
            (.ended (.unsupported via q .declined)) then .unsupported .declined
        else if h : ∃ v, Must (Step Γ M (Region.nestedDen Γ M r) (noCalls Γ M) .spec)
            (fun f => ∃ s, f = .done v s) a then .value h.choose
        else .undefined := by
  rw [Region.den]; rfl

/-- The region denotation the step relation reads every clause by. -/
noncomputable abbrev den : Den Γ env α := Region.den Γ M

end

/-! ## Clauses -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- The clause `k` holds: its value is true. -/
def Clause.Holds (k : Clause env α) (ctx : Ctx (Dyn Γ.I) Γ.S) (args : List (Dyn Γ.I)) : Prop :=
  SpecVal.bool Γ (Region.den Γ M k.region ctx args) = .value true

/-- **What a caller relies on of the clause `k`**: a checked clause holds; a free one is
undefined or holds. -/
def Clause.Ok (k : Clause env α) (ctx : Ctx (Dyn Γ.I) Γ.S) (args : List (Dyn Γ.I)) : Prop :=
  if k.free then Region.den Γ M k.region ctx args = .undefined ∨ Clause.Holds Γ M k ctx args
  else Clause.Holds Γ M k ctx args

end

end

end Strata.Dyn.ContractSem
