/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Shape

set_option autoImplicit false

/-!
# Shapes for case lowering

Bodies are flat. Contract regions may remain nested, for example under old or a quantifier;
only their control flow is lowered. These shapes include frames and ghost regions.

`CasesInput` is what case lowering takes and `Cased` what it returns. Two theorems connect
them to other passes: `casesInput_cased` makes the result admissible input again, and
`demotable_cased` gives the two body shapes of `StrataDyn/Shape.lean` that demotion assumes.

Each is one definition over what a body's instruction must be (`plain`, as `PlainControlBy` is):
`Instruction.Plain`, falling through without regions, gives the strict shapes, and
`Instruction.PlainUnder binder` those in which an instruction applying a logical binder, such as
a quantifier, keeps its regions, which are an expression's and add no edge to the body
(`CasesInputUnder`, `CasedUnder`).  Case lowering rewrites the binders' regions as it does a
clause's.

The instances run only as compiled code. Besides the name tests of the body shapes,
`Terminator.CaseControl` looks the operation up in the environment's hash map, which the kernel
does not reduce.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- A base control terminator, or a datatype case with no regions. -/
@[expose] def Terminator.CaseControl (t : Terminator env α) : Prop :=
  t.PlainControl ∨ match t with
    | .apply _ r _ _ _ rs => r.caseAddr?.isSome ∧ rs.size = 0

instance (t : Terminator env α) : Decidable t.CaseControl := by
  unfold Terminator.CaseControl
  cases t
  infer_instance

/-- Every instruction of every function's body is `plain`. Specification instructions are not
constrained. -/
abbrev FlatBodiesBy (plain : Instruction env α → Prop) (m : Module.Raw env α) : Prop :=
  ∀ fn ∈ m.funcs, ∀ b ∈ fn.blocks, ∀ i ∈ b.instrs, plain i

/-- The input of Cases, a body's instructions `plain`: flat bodies, and only base control or
case terminators throughout, specifications included. -/
abbrev CasesInputBy (plain : Instruction env α → Prop) (m : Module.Raw env α) : Prop :=
  FlatBodiesBy plain m ∧ ∀ b ∈ m.allBlocks, b.term.CaseControl

/-- The output of Cases, a body's instructions `plain`: flat bodies, and only plain
terminators with bare branch arms throughout, specifications included. -/
abbrev CasedBy (plain : Instruction env α → Prop) (m : Module.Raw env α) : Prop :=
  FlatBodiesBy plain m ∧ ∀ b ∈ m.allBlocks, b.term.PlainControl ∧ b.term.BareBranch

instance (plain : Instruction env α → Prop) [DecidablePred plain] (m : Module.Raw env α) :
    Decidable (CasesInputBy plain m) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (plain : Instruction env α → Prop) [DecidablePred plain] (m : Module.Raw env α) :
    Decidable (CasedBy plain m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The input of Cases: flat bodies, and only base control or case terminators throughout,
specifications included. -/
abbrev CasesInput (m : Module.Raw env α) : Prop := CasesInputBy Instruction.Plain m

/-- The output of Cases: flat bodies, and only plain terminators with bare branch arms
throughout, specifications included. -/
abbrev Cased (m : Module.Raw env α) : Prop := CasedBy Instruction.Plain m

/-- The input of Cases in which an instruction applying an operation `binder` holds of may keep
its regions. -/
abbrev CasesInputUnder (binder : Name → Bool) (m : Module.Raw env α) : Prop :=
  CasesInputBy (·.PlainUnder binder) m

/-- The output of Cases in which an instruction applying an operation `binder` holds of may
keep its regions. -/
abbrev CasedUnder (binder : Name → Bool) (m : Module.Raw env α) : Prop :=
  CasedBy (·.PlainUnder binder) m

/-- Lowered control is also admissible input: a second application needs no case accessors. -/
theorem casesInput_cased {plain : Instruction env α → Prop} {m : Module.Raw env α}
    (h : CasedBy plain m) : CasesInputBy plain m :=
  ⟨h.1, fun b hb => .inl (h.2 b hb).1⟩

/-- Cases supplies the plain control and bare branches that demotion assumes of bodies. -/
theorem demotable_cased {plain : Instruction env α → Prop} {m : Module.Raw env α}
    (h : CasedBy plain m) : PlainControlBy plain m ∧ BareBranches m :=
  ⟨fun fn hfn b hb => ⟨h.1 fn hfn b hb, (h.2 b (Module.Raw.mem_allBlocks hfn hb)).1⟩,
    fun _ hfn b hb => (h.2 b (Module.Raw.mem_allBlocks hfn hb)).2⟩

end

end Strata.Dyn
