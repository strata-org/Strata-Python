/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab
public import StrataDyn.Lower.Facts
public import StrataDyn.Shape
public import StrataDyn.Uses
public import StrataDyn.Traverse
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Regions that read as one expression

A region a fragment table lowers itself (`Lower.Table.region`), a quantifier's predicate or a
summarised comprehension's element, becomes in Core one expression, read inside a binder.  Each
is lifted out of its owner without capturing an SSA value of the surrounding function
(`Region.lift`). The lifted body can still read fields and globals at the binder. Lowered as a
function, it must have the shape of an expression (`pureExpression`): plain control, and no
statement, no choice and no call.  Its normal value is what it returns wrapped in `base.ok`
(`normalReturn`).

These are tests of a lowered function's text: that the expression Convert reads denotes what
the function computes on its normal runs is the conversion's reading, not a theorem here.  Each is
one pass over the function's blocks, `normalBlocks` a fixpoint of at most as many rounds as
blocks, and `dropUnusedIn` as many rounds as it drops instructions.
-/

namespace Strata.Dyn.Lower

public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- The region `r` as a function `name` of the parameters `params`, which replace those of its
entry, returning `retType`, over the function's names `names`; or none if it has no entry or
uses a value it does not define, a capture of the function around it. This closes the SSA values
only: the unchanged instructions can still read or change ambient state. The lifted body means
what the region does when read in the same state. -/
def _root_.Strata.Dyn.Region.lift (name : Name) (params : Array (ValDecl env))
    (retType : TypeExpr env) (names : Array Name) (r : Region env α) : Option (Func env α) := do
  let entry ← r.blocks[0]?
  let fn : Func env α := { name, params, retType, names, info := entry.info
                           blocks := r.blocks.set! 0 { entry with params } }
  let defined : Std.HashSet ValId := .ofList (fn.defs.map (·.id))
  guard (fn.usedValues.toArray.all defined.contains)
  return fn

/-- Whether `fn` reads as one expression in the blocks `keep` selects: plain control, and in
each such block every instruction a literal or a first-order application without successors or
regions that computes a value (`computesValue`: at most reads, neither chooses nor makes a
cell), no call, and no assumption but a downcast, which an expression reads as known, a fact that restates the
assertion before it (`restates`), or a bare fact (`bareFact`), which it reads as its condition:
the definitions of `StrataDyn/Lower/Facts.lean`, which the conversion reads. Declared reads of
fields and globals, including a read at call entry between `core.callState` and `core.atCall`,
are expression-shaped; this test does not establish where those markers may occur. -/
def pureExpressionOn (keep : Label → Bool) (fn : Func env α) : Bool :=
  fn.blocks.all fun b => b.term.plain?.isSome && (!keep b.label || b.instrs.zipIdx.all
    fun (i, k) => match i with
    | .const _ _ (.func _) | .const _ _ (.ghost _) => false
    | .const .. => true
    | .apply _ _ r _ _ _ rs =>
      computesValue i && rs.isEmpty && r.name != (Base.callCode.ref (e := env)).name &&
        (match Core.Justification.of? r.name with
          | none | some .downcast => true
          | some _ => restates b k || bareFact b k))

/-- Whether `fn` reads as one expression (`pureExpressionOn`, in every block). An expression can
read fields or globals, so its result may be reused in another state only if the relevant reads
agree, including whether they see the current state or the state at call entry. -/
def pureExpression (fn : Func env α) : Bool := pureExpressionOn (fun _ => true) fn

/-- The blocks of `fn` from which a run may return normally: return a value that is not one
`base.error` makes, or reach such a block.  A return of any other shape counts as normal, so
that what checks the normal runs never skips one. Requires a body with no instruction
successors, as `lower` produces and case lowering preserves: all edges are terminator edges. -/
def normalBlocks (fn : Func env α) : Std.HashSet Label := Id.run do
  let error := (Base.Except.error.ref (e := env)).name
  let errors : Std.HashSet ValId := fn.blocks.foldl (init := {}) fun acc b =>
    b.instrs.foldl (init := acc) fun acc i =>
      if i.applies (· == error) then acc.insert i.result.id else acc
  let returnsNormally (b : Block env α) : Bool := match b.term.plain? with
    | some term => term.targets.any fun t => t.label == Label.exit &&
        !(t.args.size == 1 && t.args.all errors.contains)
    | none => true
  let mut normal : Std.HashSet Label :=
    .ofList ((fn.blocks.filter returnsNormally).map (·.label)).toList
  -- Each round adds the blocks with an edge into the set, so as many rounds as blocks suffice.
  for _ in [:fn.blocks.size] do
    let more := (fn.blocks.filter fun b =>
      !normal.contains b.label && b.term.succs.any (normal.contains ·.label)).map (·.label)
    if more.isEmpty then break
    normal := more.foldl (·.insert ·) normal
  return normal

/-- `fn` without the literals and the applications without successors or regions of the
operations `droppable` names whose result nothing uses, in its body at any depth, until none is
left. -/
def dropUnusedIn (droppable : Name → Bool) (fn : Func env α) : Func env α :=
  go ((Block.withNestedList fn.blocks.toList).foldl (· + ·.instrs.size) 1) fn
where
  go : Nat → Func env α → Func env α
    | 0, fn => fn
    | fuel + 1, fn =>
      let used := fn.usedValues
      let dropped (i : Instruction env α) : Bool := !used.contains i.result.id && match i with
        | .const .. => true
        | .apply _ _ r _ _ succs rs => succs.isEmpty && rs.isEmpty && droppable r.name
      if (Block.withNestedList fn.blocks.toList).any (·.instrs.any dropped) then
        let blocks := Id.run <| Block.traverseBlocksList
          (fun b => pure [{ b with instrs := b.instrs.filter (!dropped ·) }]) fn.blocks.toList
        go fuel { fn with blocks := blocks.toArray }
      else fn

/-- `fn`, each of whose returns is of a value `base.ok` wraps in its block, returning that
value as `valueType`; the `base.ok` dropped where nothing else uses it. None if a return is
not a jump of such a value, including a return through a branch arm. As for `normalBlocks`,
the body must have no instruction successors, so only terminators can return. -/
def normalReturn (fn : Func env α) (valueType : TypeExpr env) : Option (Func env α) := do
  let ok := (Base.Except.ok.ref (e := env)).name
  let blocks ← fn.blocks.mapM fun b => do
    match b.term.plain? with
    | some (.jump ⟨exit, #[returned]⟩) =>
      if exit != Label.exit then return b
      let made ← b.instrs.find? (·.result.id == returned)
      guard (made.applies (· == ok))
      let #[value] := made.args | none
      return { b with term := .jump b.term.info ⟨Label.exit, #[value]⟩ }
    | _ =>
      guard (!b.term.succs.any (·.label == Label.exit))
      return b
  return dropUnusedIn (· == ok) { fn with blocks, retType := valueType }

end

end Strata.Dyn.Lower
