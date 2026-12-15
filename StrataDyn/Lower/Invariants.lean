/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
public import StrataDyn.Lower.Facts
public import StrataDyn.Shape
public import StrataDyn.Uses
public import StrataDyn.Rewrite
public import StrataDyn.Util.Suffixes
public import StrataDyn.Core.Vocab
public import StrataDyn.LoopsFast
public import StrataDyn.DomFast
public import Std.Data.HashMap
public import Std.Data.HashSet
import StrataDyn.Env.WF
import StrataDyn.WFCheck
import StrataDyn.Util.Worklist
import all StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# Loop invariants: the facts and gaps a loop head starts with

A fact is `core.assertFault(c)` then `core.assumeFact(c)` (`Lower.assertion`, `Lower.assumption`).  At the head of a loop
that assertion is of an invariant: it holds by induction, which a verifier that reads the head
once does not check.  So is the check of a gap of the lowering, `core.assertUnmodelled(c)` then
`core.assumeLowering(c)` (`Lower.modelledOnly`): that what follows is modelled.  Each such pair
is an *item* of the head, a fact's or a gap's (`Core.Supplier`).  `Stage.invariants` makes each
item a loop invariant (`base.loopInvariant`), after the head's own and in order, the pair gone:
its region computes the item's condition apart from the block, which it may not read, from a
copy of the leading computations the condition reads, at any remove, and, for a gap, of every
leading computation since the gap before it, so that what faults before the gap is reached
still fails first, as a fault; its annotation says who states it (`Core.Supplied`); and each
leading computation nothing reads any longer goes.  Every other annotation is the source's.  The
threading of the heap makes its heap invariant the same way (`StrataDyn/Lower/Thread.lean`).  The
conversion to Core reads each as an invariant of the head's block, over the state the head is
entered in, which a verifier that cuts the loop checks on every edge into the head and assumes
there (`StrataDyn/Lower/Convert.lean`).  Dyn's engine skips a loop invariant, so where an item was
false a run of the result goes on where the module's faulted: a stage with an item made a loop
invariant is monitored (`Stage.monitored`), its runs the source's only under a monitor of its
loop invariants, such as Core's run.

**Loops.**  A loop's head is the target of a back edge, a transfer from a point its start
dominates (`Body.backEdges`, mainline's, as the conversion reads them, so the three agree on
what a head is); the edge leaves from a *latch*, and the other blocks that jump to the head are
its *entries*.  `loops` gives each head with its entries and its blocks: the natural loops of
its back edges (`Body.loopBlocks`), the head and the blocks that reach a latch without passing
it, each of which the head dominates.  They are the blocks whose writes a verifier's cut at the
head havocs (`CFGLoopElim`), and the threading of the heap summarises what a loop may write over
them.

**The items of a head** (`leadingItems`).  Its *leading instructions* are, after its loop
invariants, its longest prefix of literals, of applications that compute a value (no effect but
reads, no successors, only logical regions; neither a choice, a cell, a call, a mark of the
state at a call nor a statement), and of items whose two results nothing uses; its items are the
items among them.  Anything else ends the prefix: an assertion or
an assumption that is not one such item, a choice, a write, a call, a `core.callState` or
`core.atCall`, whose bracket a copy into a region would split.  So an item among them has a
condition over the head's parameters and the values that dominate the head, and an item after
anything else stays as it is.  A gap before a fact is one item and not the end of the prefix, so
the fact after it is an item too.  The function's entry is never a head, since it is also
entered where the function starts, which no block could state.  The pass finds the statements a fact's pair and `Lower.modelledOnly` wrote and reads no
condition, so no item decides anything; a fact that is not checked first is not an item.

**Loops a lowering cut.**  A lowering drops what a gap cuts off (`lower`), which may be every
block a loop head's back edges leave from: the head is no loop head any more, and its loop
invariants, the source's, say what holds where it is entered, once.  `Stage.unlooped`, before
the items are read, makes each such invariant the check it still is, where the block is entered:
its region spliced in, and an assertion of the property it returns, under the invariant's
annotation and result, so that the program holds it as the source's claim, checked.  A run on
Dyn's engine checks it where the source's skipped it, so the stage is monitored too.  A region
that would mean other than its invariant does, run in the body, is refused: one that assumes,
chooses, calls, writes, allocates, reads the state at a call, havocs it, or binds freely, at any
depth (`Invariants.Reason.notSpecInLostHead`).
-/

namespace Strata.Dyn.Lower

public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- A loop of a body: its head, a back edge's target; the blocks that jump to it but those its
back edges leave from, its latches, its entries; and its blocks, the head and those that reach a
latch without passing the head: the natural loops of its back edges (`Body.loopBlocks`), each
block of which the head dominates, and whose writes the verifier's cut at the head havocs
(`CFGLoopElim`). -/
structure Loop (env : Env Unit) (α : Type) where
  head : Label
  entries : Array Label
  blocks : Array (Block env α)

/-- The loops of `blocks`, one per head, in the order of the heads' blocks (the section
above).  On blocks numbered once, so that each step is an array access; the search for a loop's
blocks stops at its head, so that it visits the loop's blocks and their predecessors only. -/
def loops (blocks : Array (Block env α)) : Array (Loop env α) := Id.run do
  let n := blocks.size
  let labels := blocks.map (·.label)
  if (Body.domTree? blocks.toList).isNone then return #[]
  let backSet : Std.HashSet (Label × Label) :=
    (Body.backEdges blocks.toList).foldl (init := {}) fun s (u, l) => s.insert (u.label, l)
  let index : Std.HashMap Label Nat := (Array.range n).foldl (fun m i => m.insert labels[i]! i) {}
  -- The edges of the tree's own reading, from instructions and terminators.
  let succs : Array (Array Nat) := blocks.map fun b =>
    (b.instrs.flatMap (·.succs) ++ b.term.succs).filterMap (index[·.label]?)
  let preds : Array (Array Nat) := (Array.range n).foldl (init := Array.replicate n #[])
    fun ps i => succs[i]!.foldl (init := ps) fun ps j =>
      if ps[j]!.back? == some i then ps else ps.modify j (·.push i)
  let mut out := #[]
  for h in [:n] do
    let (latches, entries) := preds[h]!.partition fun p => backSet.contains (labels[p]!, labels[h]!)
    if latches.isEmpty then continue
    -- Back from the latches, never through the head, which the search starts as seen.
    let reaches := (Util.Worklist.dfs (.ofArray preds) (fun _ ps => ps) (fun _ _ => ()) {h} ()
      latches).1
    out := out.push { head := labels[h]!
                      entries := entries.map (labels[·]!)
                      blocks := (reaches.toArray.qsort (· < ·)).filterMap (blocks[·]?) }
  return out

/-- How many loop invariants `b` starts with: all it has, in a well-formed module
(`Block.invariantsLead`). -/
def _root_.Strata.Dyn.Block.invariantCount (b : Block env α) : Nat :=
  (b.instrs.toList.takeWhile (·.isLoopInvariant)).length

/-- `b` with `is` after its loop invariants and before its other instructions. -/
def _root_.Strata.Dyn.Block.insertAfterInvariants (b : Block env α) (is : Array (Instruction env α)) : Block env α :=
  { b with instrs := b.instrs.extract 0 b.invariantCount ++ is ++ b.instrs.extract b.invariantCount }

variable [Core.Vocab.env ≼ env]

/-- Whether `i` computes a value that a head's items may be over: a literal, or an application
without successors that at most reads the state, whose regions are logical, and that neither
chooses (`chooses`), makes a cell, calls, marks the state at a call nor states anything.  Within
its regions the same, but that an assertion of kind `fault` states the domain of what it guards:
an obligation of another kind, a quantified property say, is checked where it stands, and no
item may be promoted across it. -/
private def computes (i : Instruction env α) : Bool :=
  let computing (nested : Bool) (j : Instruction env α) : Bool :=
    match j with
    | .const .. => true
    | .apply _ _ r _ _ _ _ =>
      computesValue j && (j.regions.isEmpty || j.applies Core.logicalOwner) &&
        -- A free binder, which a checked region refuses, is no computation an item may copy.
        !Core.freeBinder r.name &&
        (Core.AssertKind.of? r.name).all (nested && · == .fault) &&
        -- Nor is a mark of the state at a call: the conversion reads what lies between the two
        -- in that state, so a copy of one without the other splits the bracket.
        r.name != Core.Vocab.callState.name && r.name != Core.Vocab.atCall.name &&
        -- A check of what a body keeps reads the state at the call too.
        r.name != Core.Vocab.kept.name && r.name != Core.Vocab.keptFrozen.name &&
        (Core.Justification.of? r.name).isNone
  computing false i &&
    (Region.blocksList i.regions.toList).all (·.instrs.all (computing true))

/-- The suppliers whose items a head states as a pair, an assertion of the supplier's kind and
the assumption of the same condition under a justification: a fact (`Lower.assumption .fact`), assumed as
one, and a gap (`Lower.modelledOnly`), assumed by the lowering.  The lowering's own invariants
are threading's from the start (`StrataDyn/Lower/Thread.lean`). -/
private def paired : List (Core.Supplier × Core.Justification) := [(.fact, .fact), (.gap, .lowering)]

/-- An item of a head: the position of its assertion among the head's instructions, its
assumption the next, and its supplier. -/
private abbrev ItemSite := Nat × Core.Supplier

/-- The items the head `b` starts with after its loop invariants, in order (the section above),
and where its leading instructions end.  An item whose assertion or assumption has a result
`used` holds ends the prefix. -/
private def leadingItems (used : Std.HashSet ValId) (b : Block env α) :
    Array ItemSite × Nat :=
  go #[] b.invariantCount
where
  /-- From the instruction `k` of `b` on, after the items `sites`. -/
  go (sites : Array ItemSite) (k : Nat) : Array ItemSite × Nat :=
    let cond (name : Name) (i : Instruction env α) := operands? name i >>= (·[0]?)
    let item (i j : Instruction env α) : Option Core.Supplier :=
      (paired.find? fun (s, why) =>
        let c := cond s.kind.insn i
        c.isSome && c == cond why.insn j).map (·.1)
    if h : k < b.instrs.size then
      let i := b.instrs[k]
      if computes i then go sites (k + 1)
      else match b.instrs[k + 1]? with
        | none => (sites, k)
        | some j => match item i j with
          | none => (sites, k)
          | some s =>
            if used.contains i.result.id || used.contains j.result.id then (sites, k)
            else go (sites.push (k, s)) (k + 2)
    else (sites, k)
  termination_by b.instrs.size - k

/-- The values and the labels the instruction `i` defines, at any depth of its regions. -/
private def definitions (i : Instruction env α) : Array ValId × Array Label :=
  let nested := Block.withNestedList (i.regions.toList.flatMap (·.blocks.toList))
  (#[i.result.id] ++ (nested.flatMap fun b =>
      b.params.toList.map (·.id) ++ b.instrs.toList.map (·.result.id)).toArray,
    (nested.map (·.label)).toArray)

/-- Fresh names for a function: of its values (`ValueNames`) and of its blocks. -/
private structure Fresh where
  values : ValueNames
  labels : Suffixes

/-- A fresh value named after `stem`. -/
private def Fresh.value (stem : Name) : StateM Fresh ValId :=
  modifyGet fun f => let (w, values) := f.values.fresh stem; (w, { f with values })

/-- A fresh label named after `stem`. -/
private def Fresh.label (stem : Name) : StateM Fresh Label :=
  modifyGet fun f => let (n, labels) := f.labels.fresh stem; (⟨n⟩, { f with labels })

/-- The instructions `is` copied, every value and label they define, at any depth, fresh, and
what each of their values is in the copy. -/
private def copy (is : Array (Instruction env (Core.Supplied α))) (names : Array Name) :
    StateM Fresh (Array (Instruction env (Core.Supplied α)) × (ValId → ValId)) := do
  let mut σ : Std.HashMap ValId ValId := {}
  let mut relabel : Std.HashMap Label Label := {}
  for i in is do
    let (vs, ls) := definitions i
    for v in vs do
      let stem := ((names[v.id]?).getD (.str .base "v")).splitNum.1
      σ := σ.insert v (← Fresh.value stem)
    for l in ls do
      relabel := relabel.insert l (← Fresh.label l.name.splitNum.1)
  let val (v : ValId) : ValId := σ.getD v v
  return (is.map (·.rename val fun l => relabel.getD l l), val)

/-- The leading instructions of a block, those before `stop`, as a graph of what each reads, with
where each value they define is defined: built once per block, for each of its items' slices. -/
private structure Leading (env : Env Unit) (α : Type) where
  graph : Util.Worklist.Graph Nat (Instruction env α)
  defined : Std.HashMap ValId Nat

private def Leading.of (b : Block env α) (stop : Nat) : Leading env α :=
  { graph := .ofArray (b.instrs.extract 0 stop)
    defined := (Array.range stop).foldl (init := {}) fun m k =>
      (b.instrs[k]?).elim m fun i => m.insert i.result.id k }

/-- The positions of the leading instructions (`lead`) that compute the values `roots`, and those
they read, at any remove, in the block's order: the computation of what they read. -/
private def slice (lead : Leading env α) (roots : Array ValId) : Array Nat :=
  let definers (vs : Array ValId) : Array Nat := vs.filterMap (lead.defined[·]?)
  let needed := (Util.Worklist.dfs lead.graph (fun _ i => definers i.uses)
    (fun _ _ => ()) {} () (definers roots)).1
  (needed.toList.mergeSort (fun a b => decide (a ≤ b))).toArray

/-- `b`, a head of `fn` whose items are at `sites` and whose leading instructions end at `stop`,
with each item a loop invariant after the head's own (the module header): its region the item's
condition computed apart from the block, of a fact the leading computations it reads, at any
remove, of a gap those and every leading computation since the gap before it, in order, so that
what faults before the gap is reached is checked first.  The pairs go, and so does each leading
computation that only the items read, at any remove, and that a region computes, since a copy in
a region now computes it for them.  One nothing read at all stays, with what it reads, so that its domain is still
checked where it stands.  `counts` gives how many times `fn` uses each value. -/
private def mark (fn : Func env (Core.Supplied α)) (counts : Std.HashMap ValId Nat)
    (sites : Array ItemSite) (stop : Nat) (b : Block env (Core.Supplied α)) :
    StateM Fresh (Block env (Core.Supplied α)) := do
  let lead := b.invariantCount
  let paired : Std.HashSet Nat := sites.foldl (fun s (k, _) => (s.insert k).insert (k + 1)) {}
  let mut invariants := #[]
  let mut copied : Std.HashSet Nat := {}
  let mut since := lead
  let leading := Leading.of b stop
  for (k, supplier) in sites do
    let some i := b.instrs[k]? | continue
    let some c := i.args[0]? | continue
    let pending := if supplier == .gap then
        ((List.range' since (k - since)).toArray.filter (!paired.contains ·)).filterMap fun j =>
          (b.instrs[j]?).map (·.result.id)
      else #[]
    let positions := slice leading (#[c] ++ pending)
    copied := positions.foldl (·.insert ·) copied
    let (copies, val) ← copy (positions.filterMap (b.instrs[·]?)) fn.names
    let entry : Block env (Core.Supplied α) :=
      { label := ← Fresh.label (.str .base "inv")
        params := #[], instrs := copies, term := .ret b.info (val c), info := b.info }
    invariants := invariants.push
      (.apply { i.info with supplier } i.result (Base.loopInvariant.ref (e := env)) ⟨#[], rfl⟩ #[] #[]
        #[⟨#[entry]⟩])
    if supplier == .gap then since := k + 2
  -- What uses each value but the leading instructions; then, from the last of those back, each
  -- that anything kept uses, nothing uses, or no region computes, is kept.
  let leading := (b.instrs.extract lead stop).toList
  let outside := leading.foldl (init := counts) fun counts i =>
    i.uses.foldl (fun counts v => counts.insert v (counts.getD v 0 - 1)) counts
  let mut needed : Std.HashSet ValId := {}
  let mut dropped : Std.HashSet Nat := {}
  for k in ((List.range stop).filter (· ≥ lead)).reverse do
    if paired.contains k then continue
    let some i := b.instrs[k]? | continue
    let v := i.result.id
    if counts.getD v 0 == 0 || outside.getD v 0 > 0 || needed.contains v || !copied.contains k then
      needed := i.uses.foldl (·.insert ·) needed
    else dropped := dropped.insert k
  let kept := (b.instrs.zipIdx.toList.filter fun (_, j) =>
    j ≥ lead && !paired.contains j && !dropped.contains j).map (·.1)
  return { b with instrs := b.instrs.extract 0 lead ++ invariants ++ kept.toArray }

/-- `fn` with each item at the heads of its loops a loop invariant (`mark`), and whether it had
any. -/
private def markFunc (fn : Func env (Core.Supplied α)) : Func env (Core.Supplied α) × Bool := Id.run do
  let used := fn.usedValues
  let counts := fn.useCounts
  let heads : Std.HashSet Label := .ofList ((Body.backEdges fn.blocks.toList).map (·.2))
  let mut fresh : Fresh := { values := .of fn.names, labels := .of (fn.allBlocks.map (·.label.name)).toArray }
  let mut blocks := fn.blocks
  let mut promoted := false
  for h : k in [1:fn.blocks.size] do
    let b := fn.blocks[k]
    unless heads.contains b.label do continue
    let (sites, stop) := leadingItems used b
    if sites.isEmpty then continue
    let (b', fresh') := (mark fn counts sites stop b).run fresh
    fresh := fresh'
    blocks := blocks.set! k b'
    promoted := true
  return ({ fn with blocks, names := fresh.values.names }, promoted)

/-- Why `Stage.invariants` or `Stage.unlooped` refuses a module: what it writes is not well formed
or has an instruction with successors, which its invariants do not; or a loop invariant it would
check where its block is entered assumes. -/
inductive Invariants.Reason where
  | illFormed (functions : Array Name)
  | successors
  /-- The loop invariant at `head`, whose back edges the lowering cut off, applies `op` in its
  region, which a head's visit reads as a specification and the body runs (`specRunnable`):
  written into the body as the check it still is (`Stage.unlooped`), a call, an allocation or a
  write would go through, a choice take one value, an assumption cut off every path after it
  where it is false, and a free binder hold where its body is not defined. -/
  | notSpecInLostHead (head : Label) (op : Name)
deriving BEq

/-- `r` as a sentence. -/
def Invariants.Reason.text : Invariants.Reason → String
  | .illFormed fs => s!"the result is not well formed: {", ".intercalate (fs.toList.map (·.escaped))}"
  | .successors => "an instruction of the result has successors"
  | .notSpecInLostHead head op => s!"the loop invariant at {head.name.escaped}, its loop cut off by the \
      lowering, applies {op.escaped}, which a head reads as a specification and the body would run"

instance : ToString Invariants.Reason := ⟨Invariants.Reason.text⟩

/-- The module `m` that a pass makes of `s`'s, with the pass's functions `funcs`, each with
whether the pass changed what a run of it checks, rechecked, as the next stage: monitored if the
pass changed any (`Stage.monitored`). -/
private def recheck {β : Type} (s : Stage env α NoSuccessors) (m : Module.Raw env β)
    (funcs : Array (Func env β × Bool)) :
    Except (Located Invariants.Reason) (Stage env β NoSuccessors) := do
  let refuse (reason : Invariants.Reason) : Located Invariants.Reason := { function := m.name, reason }
  match ({ m with funcs := funcs.map (·.1) } : Module.Raw env β).check with
  | .error names => throw (refuse (.illFormed names))
  | .ok m' =>
    if h : NoSuccessors m'.raw then return s.next m' h (monitoring := funcs.any (·.2))
    else throw (refuse .successors)

/-- `s` with each item at the heads of its loops a loop invariant (the module header), every
annotation the source's but those of the invariants it makes (`Core.Supplied`), rechecked;
monitored if it made any (`Stage.monitored`), since Dyn's engine skips a loop invariant where
it checked the item. -/
def Stage.invariants (s : Stage env α NoSuccessors) :
    Except (Located Invariants.Reason) (Stage env (Core.Supplied α) NoSuccessors) :=
  let m := s.module.raw.map Core.Supplied.source
  recheck s m (m.funcs.map markFunc)

/-- `b`, whose loop invariants no back edge reaches any more, with each of them the check it
still is where `b` is entered (the module header): the open block jumps to its region's entry,
the region's returns go to a new block that asserts what they return, a property, under the
invariant's annotation and result, and that block opens the next invariant's check, the last
going on with `b`'s other instructions and its terminator. -/
private def unloopBlock (b : Block env α) : StateM Fresh (Array (Block env α)) := do
  let lead := b.invariantCount
  let mut done : Array (Block env α) := #[]
  let mut opened : Label × Array (ValDecl env) × Array (Instruction env α) := (b.label, b.params, #[])
  for i in b.instrs.extract 0 lead do
    -- An invariant without a region to enter stays as it is, for the recheck or the conversion
    -- to refuse.
    let (.apply info d _ _ _ _ regions, some entry) := (i, i.regions[0]? >>= (·.blocks[0]?))
      | opened := (opened.1, opened.2.1, opened.2.2.push i)
    let some region := regions[0]? | continue
    let check ← Fresh.label (.str .base "check")
    let holds ← Fresh.value (.str .base "holds")
    let (label, params, instrs) := opened
    done := done.push { label, params, instrs, term := .jump b.info ⟨entry.label, #[]⟩, info := b.info }
    -- A return of the region's own blocks, not of a region nested in them, goes to the check.
    let returnTo (t : Target.Raw) : Target.Raw := if t.label == Label.exit then ⟨check, t.args⟩ else t
    done := done ++ region.blocks.map fun rb =>
      let .apply ti r ts args succs rs := rb.term
      { rb with term := .apply ti r ts args (succs.map returnTo) rs }
    opened := (check, #[⟨holds, Base.Bool⟩],
      #[.apply info d (Core.Vocab.assertProperty.ref (e := env)) ⟨#[], rfl⟩ #[holds] #[] #[]])
  let (label, params, instrs) := opened
  return done.push { label, params, instrs := instrs ++ b.instrs.extract lead, term := b.term
                     info := b.info }

/-- The operations whose meaning depends on where they run, beside the state: a havoc of it, its
reading at the function's call, and a check of what a body keeps, which reads it there too. -/
private def untamed : Array Name :=
  #[Core.Vocab.havocState.name, (Base.old.ref (e := env)).name, Core.Vocab.callState.name,
    Core.Vocab.atCall.name, Core.Vocab.kept.name, Core.Vocab.keptFrozen.name]

/-- Whether `i` means the same read as a specification, as a head's visit reads its invariant's
region, as run in a body: it computes a value (`computesValue`: no write, call, choice or
allocation), it neither reads the state at a call nor havocs it, it assumes nothing, and it is no
free binder, which holds where its body is defined: in a body a free binder's domain is its
antecedent, and a loop invariant, which the conversion reads as checked, may hold none
(`freeInChecked`). -/
private def specRunnable (i : Instruction env α) : Bool :=
  computesValue i && match i with
  | .const .. => true
  | .apply _ _ r .. =>
    !(untamed (env := env)).contains r.name && (Core.Justification.of? r.name).isNone &&
      !Core.freeBinder r.name

/-- The first instruction an invariant of `b` applies in its region, at any depth, that is not
`specRunnable`, with where: a region nested in it runs in the body as at the top, and an
assumption in a binder's stops the body's run where a head's reading goes on. -/
private def unrunnableIn (b : Block env α) : Option (Point × Name) :=
  (b.instrs.extract 0 b.invariantCount).toList.findSome? fun i =>
    (Region.blocksList (i.regions.toList)).findSome? fun rb => rb.instrs.zipIdx.findSome? fun
      | (j@(.apply _ _ r ..), k) => if specRunnable j then none else some (⟨rb.label, k⟩, r.name)
      | (.const .., _) => none

/-- `fn` with the loop invariants of each block but its entry that was a loop head before the
lowering (`wereHeads`) and is none now, the lowering having dropped every block its back edges
left from, the checks they still are (`unloopBlock`); and whether it had any.  Refused where
such an invariant's region is not all `specRunnable` (`notSpecInLostHead`). -/
private def unloopFunc (wereHeads : Label → Bool) (fn : Func env α) :
    Except (Located Invariants.Reason) (Func env α × Bool) := do
  let heads : Std.HashSet Label := .ofList ((Body.backEdges fn.blocks.toList).map (·.2))
  let lost (b : Block env α) : Bool :=
    b.invariantCount > 0 && wereHeads b.label && !heads.contains b.label
  unless (fn.blocks.extract 1).any lost do return (fn, false)
  for b in fn.blocks.extract 1 do
    if lost b then
      if let some (point, op) := unrunnableIn b then
        throw { function := fn.name, point := some point, reason := .notSpecInLostHead b.label op }
  let mut fresh : Fresh := { values := .of fn.names, labels := .of (fn.allBlocks.map (·.label.name)).toArray }
  let mut blocks := #[]
  for h : k in [:fn.blocks.size] do
    let b := fn.blocks[k]
    if k > 0 && lost b then
      let (bs, fresh') := (unloopBlock b).run fresh
      fresh := fresh'
      blocks := blocks ++ bs
    else blocks := blocks.push b
  return ({ fn with blocks, names := fresh.values.names }, true)

/-- `s`, lowered from a module whose loop heads are `wereHeads`, by function, with each loop
invariant of a block the lowering left without back edges the check it still is (the module
header), rechecked; monitored if it has any (`Stage.monitored`), since Dyn's engine checks what
it skipped.  Refused where such an invariant's region runs other than a specification reads it
(`Invariants.Reason.notSpecInLostHead`). -/
def Stage.unlooped (wereHeads : Name → Label → Bool) (s : Stage env α NoSuccessors) :
    Except (Located Invariants.Reason) (Stage env α NoSuccessors) := do
  recheck s s.module.raw (← s.module.raw.funcs.mapM fun fn => unloopFunc (wereHeads fn.name) fn)

/-- A function `unloopFunc` reports unchanged is the one it was given. -/
private theorem unloopFunc_unchanged {wereHeads : Label → Bool} {fn g : Func env α}
    (h : unloopFunc wereHeads fn = .ok (g, false)) : g = fn := by
  unfold unloopFunc at h
  dsimp only at h
  split at h
  · -- A function with a lost head comes back changed, or the pass refuses it.
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simp [pure, Except.pure] at h
  · exact (Prod.mk.inj (Except.ok.inj h)).1.symm

/-- `Stage.unlooped`, computed: when the pass changes none of the module's functions, the stage's
own module, well formed already, is not decided again. -/
def Stage.unloopedFast (wereHeads : Name → Label → Bool) (s : Stage env α NoSuccessors) :
    Except (Located Invariants.Reason) (Stage env α NoSuccessors) := do
  let funcs ← s.module.raw.funcs.mapM fun fn => unloopFunc (wereHeads fn.name) fn
  if funcs.all (!·.2) then return s.next s.module s.shape else recheck s s.module.raw funcs

/-- Compiled code runs `Stage.unloopedFast`: the module it does not decide again is the stage's
own. -/
@[csimp] theorem Stage.unlooped_eq_unloopedFast : @Stage.unlooped = @Stage.unloopedFast := by
  funext env _ α _ wereHeads s
  unfold Stage.unlooped Stage.unloopedFast
  cases hm : s.module.raw.funcs.mapM (fun fn => unloopFunc (wereHeads fn.name) fn) with
  | error e => rfl
  | ok funcs =>
    show recheck s s.module.raw funcs =
      if (funcs.all fun x => !x.snd) = true then pure (s.next s.module s.shape)
      else recheck s s.module.raw funcs
    split
    · next hall =>
      have key : ∀ (l : List (Func env α)) (l' : List (Func env α × Bool)),
          l.mapM (fun fn => unloopFunc (wereHeads fn.name) fn) = .ok l' →
          l'.all (!·.2) = true → l'.map (·.1) = l := by
        intro l
        induction l with
        | nil => intro l' h _; cases h; rfl
        | cons fn fns ih =>
          intro l' h hall
          simp only [List.mapM_cons, bind, Except.bind] at h
          split at h
          · cases h
          · next p hp =>
            split at h
            · cases h
            · next ps hps =>
              cases h
              obtain ⟨g, b⟩ := p
              simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
              obtain ⟨rfl, hrest⟩ := hall
              simp [unloopFunc_unchanged hp, ih ps hps hrest]
      rw [Array.mapM_eq_mapM_toList] at hm
      cases hl : s.module.raw.funcs.toList.mapM (fun fn => unloopFunc (wereHeads fn.name) fn) with
      | error e => rw [hl] at hm; cases hm
      | ok l' =>
        rw [hl] at hm
        cases hm
        have hsame : ({ s.module.raw with funcs := l'.toArray.map (·.1) } : Module.Raw env α) =
            s.module.raw := by
          rw [List.map_toArray, key _ _ hl (by simpa using hall)]
        have hany : (l'.toArray.any fun x => x.snd) = false := by
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨x, hx, h2⟩ := Array.any_eq_true'.mp h
          have := Array.all_eq_true'.mp hall x hx
          simp [h2] at this
        unfold recheck
        dsimp only at hsame ⊢
        rw [hsame, Module.Raw.check_of_wf s.module.wf]
        dsimp only
        split
        · rw [hany]
        · exact absurd s.shape ‹_›
    · rfl

end

end Strata.Dyn.Lower
