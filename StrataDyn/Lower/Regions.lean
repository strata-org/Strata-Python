/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
public import StrataDyn.Lower.Stage
public import StrataDyn.Shape
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Region owners: the regions the chain keeps

A region-owning operation such as

```text
insn forEach (iterable : Value) (&body (item : Value) : raising Unit) (^err (exc : Value)) : Unit
```

has no first-order fragment: how often and in what order it runs `body`, with what argument and
what it does with the result, is the owner's semantics.  This pass lowers no such owner:
`regions` admits a module whose every region owner, at any depth, is one the caller keeps
(`retained`: a loop invariant, `base.loopInvariant`, whose region is the specification of its
head, and the owners whose regions the fragment table lowers itself, `Lower.Table.region`), and
refuses any other at the first, located, with a `Lower.Regions.Reason`: an owner the chain does
not keep, or a terminal operation with regions.  Contracts, extern functions and
ghosts are left as they are: a contract's regions are specification, which `lower` and the
conversion to Core read, not computation.

The stage is its input, with its shape, every region of a body a retained owner's
(`RegionsRetained`, `NoRegions` without any), decided.
-/

namespace Strata.Dyn

public section

/-- Every instruction of a body that owns regions, at any depth, applies an operation
`retained` holds of, and no terminator of a body owns any: what `regions` establishes. -/
@[expose] def RegionsRetained {env : Env Unit} [base ≼ env] {α : Type}
    (retained : Name → Bool) (m : Module.Raw env α) : Prop :=
  ∀ fn ∈ m.funcs, ∀ b ∈ Block.withNestedList fn.blocks.toList,
    b.term.regions.size = 0 ∧ ∀ i ∈ b.instrs, i.regions.size = 0 ∨ i.applies retained = true

instance {env : Env Unit} [base ≼ env] {α : Type} (retained : Name → Bool)
    (m : Module.Raw env α) : Decidable (RegionsRetained retained m) := by
  unfold RegionsRetained
  infer_instance

/-- No instruction of a body owns regions: what `regions` establishes without retained
owners. -/
abbrev NoRegions {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) : Prop :=
  RegionsRetained (fun _ => false) m

namespace Lower.Regions

/-- Why `regions` refuses a module. -/
inductive Reason where
  /-- The operation `op` owns regions and is not one the chain keeps. -/
  | unretained (op : Name)
  /-- The terminator `op` owns regions, which the chain does not keep. -/
  | terminal (op : Name)
  /-- The module is not well formed once the chain numbers its loop invariants (`Pipeline.run`),
  which does not change whether a module is. -/
  | illFormed (functions : Array Name)
deriving BEq

/-- `r` as a sentence. -/
def Reason.text : Reason → String
  | .unretained op => s!"{op.escaped} owns regions, which the chain neither keeps nor lowers"
  | .terminal op => s!"{op.escaped} is a terminal operation with regions, which the chain does not keep"
  | .illFormed fs => s!"the result is not well formed: {", ".intercalate (fs.toList.map (·.escaped))}"

instance : ToString Reason := ⟨Reason.text⟩

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- That the block `b` owns regions only by instructions that apply an owner `retained` holds of:
`RegionsRetained` at one block. -/
private abbrev Kept (retained : Name → Bool) (b : Block env α) : Prop :=
  b.term.regions.size = 0 ∧ ∀ i ∈ b.instrs, i.regions.size = 0 ∨ i.applies retained = true

/-- The refusal of the block `b` of the function `f`, which is not `Kept`: at its first
instruction that owns regions of an owner `retained` does not hold of, else at its terminator. -/
private def refusal (retained : Name → Bool) (f : Name) (b : Block env α) : Located Reason :=
  let unkept := b.instrs.toList.zipIdx.findSome? fun (i, k) => match i with
    | .apply _ _ r .. => if i.regions.size != 0 && !retained r.name then some (r.name, k) else none
    | .const .. => none
  match unkept with
  | some (op, k) => { function := f, point := some ⟨b.label, k⟩, reason := .unretained op }
  | none =>
    let .apply _ op .. := b.term
    { function := f, point := some ⟨b.label, b.instrs.size⟩, reason := .terminal op.name }

/-- The refusal at the first block of `m`, in a function's order and at any depth, that is not
`Kept`; none if every one is. -/
private def offender (retained : Name → Bool) (m : Module.Raw env α) : Option (Located Reason) :=
  m.funcs.toList.findSome? fun fn =>
    ((Block.withNestedList fn.blocks.toList).find? fun b => !decide (Kept retained b)).map
      (refusal retained fn.name)

/-- A scan that finds no offender certifies the shape: every block of every body of `m`, at any
depth, terminators included, is `Kept`, so the stage `regions` returns has `RegionsRetained` of
the very module it scanned, without rechecking it. -/
private theorem retained_of_offender {retained : Name → Bool} {m : Module.Raw env α}
    (h : offender retained m = none) : RegionsRetained retained m := by
  intro fn hfn b hb
  simp only [offender, List.findSome?_eq_none_iff, Option.map_eq_none_iff, List.find?_eq_none,
    Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at h
  exact h fn (Array.mem_toList_iff.mpr hfn) b hb

end Lower.Regions

/-- The stage `s` as the next stage, if every region owner of a body, at any depth, is one
`retained` holds of (`RegionsRetained`); else the refusal at the first that is not. -/
def regions {env : Env Unit} [base ≼ env] {α : Type} {P : Module.Raw env α → Prop}
    (s : Lower.Stage env α P) (retained : Name → Bool := fun _ => false) :
    Except (Lower.Located Lower.Regions.Reason) (Lower.Stage env α (RegionsRetained retained)) :=
  match h : Lower.Regions.offender retained s.module.raw with
  | some e => throw e
  | none => return s.next s.module (Lower.Regions.retained_of_offender h)

end

end Strata.Dyn
