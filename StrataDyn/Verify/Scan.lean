/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR

set_option autoImplicit false

/-!
# Scanning a module for what a verification run refuses

A verification run refuses some modules before it lowers them, by what they hold anywhere: in a
function's body, its nested regions at any depth, its contract, or a ghost's regions.
- `Region.foldInstrsList` gives a function every instruction of some regions, at any depth, each
  once, in the order they print; `Module.Raw.foldInstrs` does it for every function and ghost of a
  module. Terminators aren't given, but the instructions of their regions are.
- `Module.Raw.ghostRefs` lists the ghosts that a module declares or that a constant of it names.
- `Func.isStub` says whether a function is a stub, as `Build.stub` builds one.

Each scan visits every instruction once, so it is linear in the module's size.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} {α : Type}

@[expose] section

mutual

/-- `f` over the instruction `i`, then over every instruction of its regions, at any depth. -/
def Instruction.foldInstrs {β : Type} (f : β → Instruction env α → β) (acc : β) :
    Instruction env α → β
  | i@(.const ..) => f acc i
  | i@(.apply _ _ _ _ _ _ ⟨regions⟩) => Region.foldInstrsList f (f acc i) regions

/-- `Instruction.foldInstrs` over each instruction, in order. -/
def Instruction.foldInstrsList {β : Type} (f : β → Instruction env α → β) (acc : β) :
    List (Instruction env α) → β
  | [] => acc
  | i :: is => Instruction.foldInstrsList f (Instruction.foldInstrs f acc i) is

/-- `f` over every instruction of the blocks: each block's own, then those of its terminator's
regions, at any depth. -/
def Block.foldInstrsList {β : Type} (f : β → Instruction env α → β) (acc : β) :
    List (Block env α) → β
  | [] => acc
  | ⟨_, _, ⟨is⟩, .apply _ _ _ _ _ ⟨regions⟩, _⟩ :: bs =>
    Block.foldInstrsList f (Region.foldInstrsList f (Instruction.foldInstrsList f acc is) regions) bs

/-- `f` over every instruction of the regions, at any depth. -/
def Region.foldInstrsList {β : Type} (f : β → Instruction env α → β) (acc : β) :
    List (Region env α) → β
  | [] => acc
  | ⟨⟨bs⟩⟩ :: rs => Region.foldInstrsList f (Block.foldInstrsList f acc bs) rs

end

/-- `f` over every instruction of function `fn`: of its body, then of its contract's regions, at any
depth. -/
def Func.foldInstrs {β : Type} (f : β → Instruction env α → β) (acc : β) (fn : Func env α) : β :=
  Region.foldInstrsList f (Block.foldInstrsList f acc fn.blocks.toList) fn.contract.regions

/-- `f` over every instruction of module `m`: of each function, then of each ghost's regions. -/
def Module.Raw.foldInstrs [base ≼ env] {β : Type} (f : β → Instruction env α → β) (acc : β)
    (m : Module.Raw env α) : β :=
  m.ghosts.foldl (fun acc g => Region.foldInstrsList f acc g.regions) (m.funcs.foldl (Func.foldInstrs f) acc)

/-- The ghosts that module `m` declares, then those that its constants name, anywhere, in order. -/
def Module.Raw.ghostRefs [base ≼ env] (m : Module.Raw env α) : Array Name :=
  m.foldInstrs (fun acc i => match i with
    | .const _ _ (.ghost g) => acc.push g
    | _ => acc) (m.ghosts.map (·.name))

/-- Whether function `f` is a stub, as `Build.stub` builds one: one block, with no instruction,
that ends with `unreachable`. -/
def Func.isStub [base ≼ env] (f : Func env α) : Bool :=
  match f.blocks.toList with
  | [b] => b.instrs.isEmpty &&
    match b.term with
    | .apply _ r _ _ _ _ => r.name == (Base.unreachable.ref (e := env)).name
  | _ => false

end

end -- public section

end Strata.Dyn
