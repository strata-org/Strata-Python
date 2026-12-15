/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
public import StrataDyn.Lower.Frames
public import StrataDyn.Lower.Fragment.Build
public import StrataDyn.Build.Straight
public import StrataDyn.Core.Policy
public import StrataDyn.Core.Vocab
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The fragment table a policy gives

`Lower.Table.ofPolicy src tgt` is what a language's table starts from, when `tgt` is the
environment `#dyn_core_env` generates from `src` under the target's policy (`Core.Target`,
`StrataDyn/Core/Env.lean`): a language then overrides `insn` and `term` for its own operations
and keeps the rest.

* `type` maps a source type to its image: a type the target declares, such as the base's
  `Except`, `Ref` or `Fn`, keeps its name with its arguments mapped; a source primitive goes
  where the policy says; a source datatype goes to its image.  The result is checked in the
  target.
* `insn` and `term` give the same-shaped target operation (`Fragment.sameOp`) of a base
  operation, the one vocabulary source and target share, under its own name, and of a source
  datatype's constructor or case instruction, under its image's name, with the type arguments
  mapped.  A case leaves by its arms in the order of its datatype's constructors, which
  construction reads by name, so a case is refused (`Fragment.Error.caseLayout`) unless the image
  declares the source's constructors in that order, each with as many fields.  A source
  operation the target happens to declare under the same name is not the target's: it is not
  covered, as any other.
* `callState` is `core.callState`, and `atCall` is `core.atCall` at the type asked for.
* `frames` is what the policy asks of the lowered module (`Lower.policyFrames`): each exit of a
  body checked for what it keeps.
* Any other source operation is not covered (`Fragment.Error.uncovered`): a language gives the
  fragments of the operations it translates.

`Lower.unmodelled` is the body of a **gap**, the arm of a dispatch a language's fragment does not
model: `core.assertUnmodelled(false)`, `core.assumeLowering(false)` and `unreachable`.  The
assumption stops the path after the assertion that already failed, so that the `unreachable` is no
second failure: it rests on nothing but the lowering.  A gap is what its assumption is: an
assumption on the lowering's word of a value that may be a literal `false`: the literal, in its
block or another, or a parameter of a block that some jump to it passes such a value, along a path
from the literal, around a loop too.  The policy's table says that a function it lowered
approximates if it holds one, wherever in it, whatever the flags of the fragments it was built from
(`Table.approximates`, `Lower.holdsGap`), so the stage that contains it never feeds execution; a
language's table that starts from it keeps that.  The search may find a gap where no run passes the
`false`, which only marks more approximate.  And a gap stops every path of Core's that reaches it,
where the source's run goes on, so a check whose proof depends on a gap whose own check fails may
hold in Core and fail in the source: each check of the statements table records the gaps its proof
may depend on, each by its own check, an assertion of kind unmodelled (`unmodelled`'s,
`modelledOnly`'s; `Convert.Statement.gapsBefore`).  An assumption that restates a check of another
kind, as `core.assumeLowering(false)` after `core.assertFault(false)`, is that check's, where the
source's run stops too.  A gap's check of kind unmodelled in a clause would be the clause's, so
the conversion refuses one in a `requires` clause or a checked `ensures` clause; one in a free
`ensures` clause only weakens what the clause assumes.  A trigger means nothing, to Core, whose
quantifier holds of its body alone, or to Dyn's engine, which runs no quantifier: it is a hint of
the instances a prover tries.  So the conversion states neither what a trigger needs nor what it
assumes, and a gap in one stops no path.

`Lower.assertion` and `Lower.assumption` emit an assertion of a kind and an assumption under a
justification, and `Lower.modelledOnly` the condition where a fragment's lowering is exact, checked
as a gap: the pairs the loop-head pass reads (`StrataDyn/Lower/Invariants.lean`).
-/

namespace Strata.Dyn.Lower

-- `let%`.
open Strata.Dyn.Emit

section
variable {tgt : Env Unit} [base ≼ tgt] [Core.Vocab.env ≼ tgt] {α : Type}

/-- The assertion of `cond` under `kind`, named after `stem`. -/
public def assertion (kind : Core.AssertKind) (cond : Val tgt Base.Bool) (stem : String := "u") :
    BuildM tgt α (Val tgt Base.Unit) :=
  Build.named stem <| match kind with
    | .property => Core.Vocab.assertProperty cond
    | .fault => Core.Vocab.assertFault cond
    | .unmodelled => Core.Vocab.assertUnmodelled cond

/-- The assumption of `cond` justified by `why`, named after `stem`. -/
public def assumption (why : Core.Justification) (cond : Val tgt Base.Bool) (stem : String := "u") :
    BuildM tgt α (Val tgt Base.Unit) :=
  Build.named stem <| match why with
    | .fact => Core.Vocab.assumeFact cond
    | .lowering => Core.Vocab.assumeLowering cond
    | .specification => Core.Vocab.assumeSpecification cond
    | .downcast => Core.Vocab.assumeDowncast cond

/-- A value of the type `t` the oracle chooses, named after `stem`: `core.chooseInt` for
`base.Int`, `core.chooseBool` for `base.Bool`, which a run draws from its tape, and
`core.choose[t]` otherwise. -/
public def choice (stem : Name) (t : TypeExpr tgt) : BuildM tgt α (Val tgt t) := do
  if h : t = Base.Int then return h ▸ (← Core.Vocab.chooseInt (result := stem))
  else if h : t = Base.Bool then return h ▸ (← Core.Vocab.chooseBool (result := stem))
  else Core.Vocab.choose (a := t) (result := stem)

/-- What the lowering models only where `cond` holds: `core.assertUnmodelled(cond)`, then
`core.assumeLowering(cond)`, both named after `stem`, so that what follows is checked of the
runs it models alone, and an operation whose domain is `cond` is not reported again. -/
public def modelledOnly (cond : Val tgt Base.Bool) (stem : String) : BuildM tgt α Unit := do
  discard <| assertion .unmodelled cond stem
  discard <| assumption .lowering cond stem

/-- The body of a gap, in the open block: `core.assertUnmodelled(false)`, then
`core.assumeLowering(false)`, from which no run goes on, and `unreachable`.  A
language's fragment ends with it the arm of a dispatch it does not model. -/
public def unmodelled : BuildM tgt α Unit := do
  let no ← Emit.bool (.str .base "unmodelled") false
  discard <| assertion .unmodelled no
  discard <| assumption .lowering no (stem := "v")
  Base.unreachable

/-- The values of the function `fn` that may be a literal `false`: each literal `false` of it, in
any block at any depth, and, the least set closed so, each parameter of a block of one of its
bodies (its own blocks, or a region's, at any depth, its contract's too) that some jump of the
body passes one of these, a loop's back edge too.  Control stays within a body, whose labels are
distinct (`Func.WF`), so its jumps to a label are the jumps to the one block of that label. -/
private def falsesOf {β : Type} (fn : Func tgt β) : Std.HashSet ValId := Id.run do
  let all := fn.allBlocks
  let mut falses : Std.HashSet ValId := all.foldl (init := {}) fun s b =>
    b.instrs.foldl (init := s) fun s i => match i with
      | .const _ d (.bool false) => s.insert d.id
      | _ => s
  let nested := all.flatMap fun b =>
    b.instrs.toList.flatMap (·.regions.toList) ++ b.term.regions.toList
  let bodies := fn.blocks.toList :: (fn.contract.regions ++ nested).map (·.blocks.toList)
  for blocks in bodies do
    -- The arguments each jump of the body passes, by the label it jumps to.
    let into : Std.HashMap Label (Array (Array ValId)) := blocks.foldl (init := {}) fun m b =>
      (b.term.succs ++ b.instrs.flatMap (·.succs)).foldl (init := m) fun m k =>
        m.insert k.label ((m.getD k.label #[]).push k.args)
    let params := blocks.flatMap fun b => b.params.toList.zipIdx.map fun (p, j) => (b.label, j, p.id)
    -- Each round adds what the last made may be false; a round that adds nothing is the last.
    for _ in [:params.length] do
      let next := params.foldl (init := falses) fun s (l, j, p) =>
        let args := into.getD l #[]
        if args.any (fun a => a[j]?.any s.contains) then s.insert p else s
      if next.size == falses.size then break
      falses := next
  return falses

/-- Whether the function `fn` holds a gap (`unmodelled`): an assumption on the lowering's word, in
any block at any depth, of a value that may be a literal `false` (`falsesOf`). -/
public def holdsGap {β : Type} (fn : Func tgt β) : Bool :=
  let falses := falsesOf fn
  fn.allBlocks.any fun b => b.instrs.any fun i =>
    match operands? Core.Vocab.assumeLowering.name i with
    | some #[v] => falses.contains v
    | _ => false

end

/-- The datatype members of `env`, by name. -/
private def datatypesOf (env : Env Unit) : Array Name :=
  env.entries.flatMap fun
    | .data g => g.members.map (·.decl.name)
    | _ => #[]

/-- The constructors of `env`'s datatypes, each with its datatype. -/
private def ctorsOf (env : Env Unit) : Array (Name × Name) :=
  env.entries.flatMap fun
    | .data g => g.members.flatMap fun m => m.ctors.map fun c => (c.name, m.decl.name)
    | _ => #[]

/-- The constructors of the datatype `name` of `env`, in order, each with its number of fields. -/
private def layoutOf (env : Env Unit) (name : Name) : Option (Array (Name × Nat)) :=
  env.entries.findSome? fun
    | .data g =>
      (g.members.find? (·.decl.name == name)).map (·.ctors.map fun c => (c.name, c.args.size))
    | _ => none

/-- The table `src → tgt` under the target's policy: types by the policy, and the same-shaped
target operation for the base's operations and the source datatypes' constructors and cases;
every other operation is not covered; a function that holds a gap approximates (`holdsGap`). -/
public def Table.ofPolicy (src tgt : Env Unit) [base ≼ src] [base ≼ tgt] [Core.Vocab.env ≼ tgt]
    [Core.Target tgt] : Table src tgt :=
  let policy := Core.Target.policy tgt
  let datatypes := datatypesOf src
  let ctors := ctorsOf src
  -- A case leaves by its arms in its datatype's order of constructors, and construction reads a
  -- constructor by name: a source datatype's case has a fragment only where its image declares
  -- the source's constructors, by the names construction gives them, in that order.
  let ordered : Std.HashSet Name := .ofArray <| datatypes.filter fun d =>
    layoutOf tgt (policy.imageName d) == (layoutOf src d).map
      (·.map fun (c, n) => (policy.targetName (Core.Policy.lastComponent c), n))
  let rec mapRaw : TypeExpr.Raw → Except Fragment.Error TypeExpr.Raw
    | .var i => pure (.var i)
    | .list es => .list <$> es.mapM mapRaw
    | .app h args => do
      let args' ← args.mapM mapRaw
      -- The generator's rule (`Core.Policy.headOf`): shared by the vocabulary, a datatype's
      -- image, or a primitive's representation.
      let some h' := policy.headOf (fun n => (Core.Vocab.env.typeOf? n).isSome) datatypes.contains h
        | throw (.noImage h)
      if let some (.datatype _) := policy.representation? h then
        unless args.isEmpty do throw (.imageArity h)
      return .app h' args'
  let typeArg (a : TypeArg src) : Except Fragment.Error (TypeArg tgt) := do
    let raw ← mapRaw a.toRaw
    match TypeArg.check? tgt #[] raw with
    | some a' => return a'
    | none => throw .imageIllFormed
  let type (t : TypeExpr src) : Except Fragment.Error (TypeExpr tgt) := do
    let raw ← mapRaw t.toRaw
    match TypeArg.check? tgt #[] raw with
    | some ⟨.type, t'⟩ => return t'
    | some ⟨.list, _⟩ | none => throw .imageIllFormed
  -- The target operation of the same shape as the source one, if the two share it, the base's
  -- own, whatever else the target declares under the name; else none.
  let fragment {isig : InsnSig src} (name : Name) (typeArgs : TypeArgs src isig.scope)
      (argc : Nat) : Except Fragment.Error (Fragment.Shaped tgt) := do
    let targs ← typeArgs.args.mapM typeArg
    if (base.get? name).isSome then Fragment.sameOp name targs argc
    else if ctors.any (·.1 == name) then
      Fragment.sameOp (policy.targetName (Core.Policy.lastComponent name)) targs argc
    else match datatypes.find? (·.caseName == name) with
      | some d =>
        unless ordered.contains d do throw (.caseLayout d)
        Fragment.sameOp (policy.imageName d).caseName targs argc
      | none => throw (.uncovered name)
  { type
    atCall := fun t => Fragment.sameOp Core.Vocab.atCall.name #[.ty t] 1
    callState := Fragment.sameOp Core.Vocab.callState.name #[] 0
    approximates := holdsGap
    frames := policyFrames
    insn := fun _ i =>
      match i with
      | .const .. => throw .constant
      | .apply _ _ r typeArgs args _ _ => fragment r.name typeArgs args.size
    term := fun t =>
      match t with
      | .apply _ r typeArgs args _ _ => fragment r.name typeArgs args.size }

end Strata.Dyn.Lower
