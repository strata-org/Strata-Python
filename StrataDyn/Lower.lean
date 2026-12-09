/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Fragment
public import StrataDyn.Lower.Stage
public import StrataDyn.WF
public import StrataDyn.Shape
public import StrataDyn.Util.Suffixes
public import StrataDyn.DomCompute
public import Std.Data.HashMap
import Std.Data.HashSet
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Lowering a module by a fragment table

`lower tbl m` turns a module over a source environment into one over a target environment by
replacing every operation with its fragment (`StrataDyn/Lower/Fragment.lean`), a flatMap over
instructions: the table `tbl` assigns each operation and terminator of the source a fragment over
the target, and `lower` substitutes the fragments and reconnects control.

For `%r = f(args) ^s₁(q₁…) … ^sₙ(qₙ…)` at position `k` of a block, the fragment of `f` takes
`n + 1` exits: exit `0` delivers the result and exit `i` the payload of successor `sᵢ`.  Its
entry's parameters are bound to `args`, each at its operand's type, its other values and its
blocks get fresh names, and:

* if the fragment is one block ending in `jump ^exit0(%v)`, its instructions are appended in
  place and `%v` replaces `%r`;
* otherwise the block ends with the fragment's entry, the rest of the block after `k` becomes a
  block `lower.j(%r)` that exit `0` jumps to, and exit `i` goes to `sᵢ` with the source edge's
  arguments first and the payload after: `jump ^sᵢ(qᵢ…, payload…)`.

A terminator's fragment takes one exit per successor.  Constants are copied with their types
mapped.  Blocks the entry no longer reaches are dropped (`Body.dropUnreached`, as the builder
does): exactly the continuation a gap fragment cuts, and in general whatever a fragment never
exits to, since `Func.WF` asks that every block be reachable.  The stage records the calls of the
blocks dropped, source or a fragment's (`Stage.removed`): a gap stops Core's path where the
source's goes on to them.

Afterwards no instruction of the output has successors (`NoSuccessors`), so every edge argument
is a value; a side-exiting operation ends its block by its fragment, with no separate splitting
pass.  This is proved, not decided: the table gives `Shaped` fragments, whose instructions have
no successors, the state of the pass carries the invariant through every block it writes, and
`lower` reads it off the result.  A table whose fragment is not shaped fails where
the fragment is made (`Fragment.shaped?`), not here.

The output is rechecked (`Module.Raw.check`) and returned as the next `Lower.Stage`
(`StrataDyn/Lower/Stage.lean`): approximate if an approximating fragment went into it, or into
the stage it came from, or if its table says a function it lowered approximates
(`Table.approximates`), as the policy's does of one that holds a gap
(`StrataDyn/Core/Table.lean`).  What `lower` refuses it refuses with a `Lower.Reason` at a
function and, where there is one, a point: a table's own failure carries the table's text.

A region owner of a body or a clause, but `base.old` and a loop invariant, is refused here; the
regions pass refuses one in a body before this pass (`StrataDyn/Lower/Regions.lean`).

**Loop invariants.**  The region of a `base.loopInvariant` is lowered as a clause's is, by the
same table, and the instruction stays, in the target, where it was: first in its block.  Its
region sees what is in scope at the block's start, which the outer body's renaming of values
reaches too.  A `base.old` inside it is refused (`Reason.oldInInvariant`): the state at the
function's call is not one the conversion to Core reads in a body.

**Contracts.**  A region of a contract, a `requires` or `ensures` clause or a region of a frame,
is a body of its own, which sees the function's parameters: it is lowered as the function's
body is, by the same table and with the function's names, and stays the contract's region.  An
extern function has no body, and is its signature and its lowered contract.  `NoSuccessors` is
established of the functions' bodies; what the contract's regions must be for the conversion to
Core is decided at its boundary (`ContractsPlain`, `StrataDyn/Lower/Shape.lean`).  Ghosts are
not lowered: a module with any is rejected.

**`base.old`** is the one region owner `lower` takes, since only an `ensures` clause applies
it and the regions pass leaves contracts alone.  `%r = base.old ^err(…) { region }` is inlined:
the open block gets the table's mark that the state at the call is read from there
(`Table.callState`: `core.callState` for a Core-shaped target) and jumps to the region's
entry, the region's blocks are lowered in place, each return of theirs goes to a new block
that receives the region's `Except`, wraps it in the table's end of that reading
(`Table.atCall`: `core.atCall`), and ends in the `Except`'s case, `ok` to the rest of the
clause with `%r` and `error` to `err`.  What the region's blocks compute, and what they need
to be defined, is then read in the state at the call by whoever reads the clause, and nothing
else of the clause uses a value of theirs (`Func.WF`).
-/

namespace Strata.Dyn

public section

/-- No instruction of any block of any function of the module has successors: the control form
`lower` establishes and the later passes need, under which every edge argument is a value. -/
@[expose] def NoSuccessors {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) :
    Prop :=
  ∀ fn ∈ m.funcs, ∀ b ∈ fn.blocks, b.NoSuccessors

instance {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) :
    Decidable (NoSuccessors m) :=
  inferInstanceAs (Decidable (∀ fn ∈ m.funcs, ∀ b ∈ fn.blocks, b.NoSuccessors))

/-- What `lower` needs of a source environment `src` and a target `tgt`: the image of each
type, and the fragment of each applied operation and terminator.  `insn` is given an `apply`,
never a `const`, and answers with a fragment of one more exit than the instruction has
successors; `term` answers with one exit per successor.  Both see the instruction as applied, its
name, type arguments and operand count, and may fail, for a reason of the closed sum
`Fragment.Error`.  A fragment is `Shaped`: no instruction of it has successors, and it is
closed. -/
structure Lower.Table (src tgt : Env Unit) where
  type : TypeExpr src → Except Fragment.Error (TypeExpr tgt)
  insn : {α : Type} → Instruction src α → Except Fragment.Error (Fragment.Shaped tgt)
  term : {α : Type} → Terminator src α → Except Fragment.Error (Fragment.Shaped tgt)
  /-- The straight-line fragment of one operand of the target type given and one exit, which
  delivers the operand as the state at the call gives it: what the result of an inlined
  `base.old` region is wrapped in. -/
  atCall : TypeExpr tgt → Except Fragment.Error (Fragment.Shaped tgt) := fun _ =>
    .error .noStateAtCall
  /-- The straight-line fragment without operands, of one exit delivering `base.Unit`, after
  which the state at the call is read, up to the fragment of `atCall`: what an inlined
  `base.old` region starts with. -/
  callState : Except Fragment.Error (Fragment.Shaped tgt) := .error .noStateAtCall
  /-- Whether a function the table lowered approximates its source, whatever the flags of the
  fragments that went into it (`Fragment.approximate`): what the table knows of its target, such
  as a Core-shaped one's gaps (`Table.ofPolicy`), wherever in the function they are. -/
  approximates : {α : Type} → Func tgt α → Bool := fun _ => false

namespace Lower

/-- Why `lower` refuses a module. -/
inductive Reason where
  /-- The table fails on the operation `op` (`Table.insn`, `Table.term`, or, for `base.old`,
  `Table.callState` and `Table.atCall`), for the table's reason. -/
  | fragment (op : Name) (error : Fragment.Error)
  /-- The table has no image of a type, for the table's reason (`Table.type`). -/
  | type (error : Fragment.Error)
  /-- The fragment of `op` takes `fragment` operands, and the operation `operation`. -/
  | operands (op : Name) (fragment operation : Nat)
  /-- The fragment of `op` takes its operand `index` at the type `formal`, and the operation
  gives one of the type `operand`, its signature's, mapped.  Placing binds a formal to its operand
  by name, which erases the formal's type, so a formal of another type that nothing reads would
  pass the check of the output. -/
  | operandType (op : Name) (index : Nat) (formal operand : TypeExpr.Raw)
  /-- The fragment of `op` has `fragment` exits, and the operation `successors` successors and
  one more for its result, a terminator none. -/
  | exits (op : Name) (fragment successors : Nat)
  /-- The fragment of `op` has no entry block. -/
  | noEntry (op : Name)
  /-- The straight-line fragment of `op` delivers a value of type `delivered` for one of type
  `expected`: the operation's result, mapped, or for `base.old` what its inlining reads.
  Inlining drops the jump to the exit, whose well-formedness would have checked it. -/
  | resultType (op : Name) (delivered expected : TypeExpr.Raw)
  /-- The operation `op` owns regions, which only `base.old` and a loop invariant may at this
  point. -/
  | regions (op : Name)
  /-- A loop invariant applies `base.old`, the state at the function's call, which the conversion
  to Core does not read in a body. -/
  | oldInInvariant
  /-- A loop invariant's region, lowered, applies `op`, which writes, as a partial operation's
  fragment does to make what it raises; a loop invariant changes no state. -/
  | invariantWrites (op : Name)
  /-- A clause's region applies the source operation `op`, whose fragment writes; a clause changes
  no state.  Checked where the fragment is placed, before the lowering drops the blocks a body does
  not reach. -/
  | clauseWrites (op : Name)
  /-- A `base.old` without two types, one successor and one region with an entry block, which a
  checked module has none of (`Func.WF`: an operation supplies the successors and regions its
  signature declares, and a region's entry block exists). -/
  | oldShape
  /-- The table's mark or reading of the state at the call is not straight-line code
  (`Fragment.straight?`): one block that ends in a plain jump to its exit with one value, an entry
  parameter or a result of the block's own instructions. -/
  | atCallForm
  /-- The module has ghosts. -/
  | ghosts
  /-- The lowered functions are not well formed: a table's fragment is wrong. -/
  | illFormed (functions : Array Name)
deriving BEq

/-- `t`, for a message. -/
private def typeText (t : TypeExpr.Raw) : String :=
  t.fold (s!"#{·}")
    (fun n as => if as.isEmpty then n.escaped else s!"{n.escaped}({", ".intercalate as.toList})")
    (fun es => s!"[{", ".intercalate es.toList}]")

/-- `r` as a sentence. -/
def Reason.text : Reason → String
  | .fragment op e => s!"the table has no fragment of {op.escaped}: {e}"
  | .type e => s!"the table has no image of a type: {e}"
  | .operands op f o => s!"the fragment of {op.escaped} takes {f} operands, the operation {o}"
  | .operandType op k f o => s!"the fragment of {op.escaped} takes its operand {k} at type \
      {typeText f}, the operation one of type {typeText o}"
  | .exits op f n => s!"the fragment of {op.escaped} has {f} exits for {n} successors"
  | .noEntry op => s!"the fragment of {op.escaped} has no entry block"
  | .resultType op d e =>
    s!"the fragment of {op.escaped} delivers a value of type {typeText d} for one of type {typeText e}"
  | .regions op => s!"{op.escaped} owns regions, which are not lowered"
  | .oldInInvariant => "a loop invariant applies base.old, the state at the function's call"
  | .invariantWrites op => s!"a loop invariant's region, lowered, applies {op.escaped}, which writes"
  | .clauseWrites op => s!"a clause's region applies {op.escaped}, whose lowering writes"
  | .oldShape => "base.old takes two types, one successor and one region with an entry block"
  | .atCallForm => "the table's mark or reading of the state at the call is not one block that \
      jumps to its exit with one value it takes or defines"
  | .ghosts => "ghosts are not lowered"
  | .illFormed fs => s!"the result is not well formed: {", ".intercalate (fs.toList.map (·.escaped))}"

instance : ToString Reason := ⟨Reason.text⟩

/-- Numbered names above every existing `stem.k`. -/
def nextIndex (stem : Name) (names : Array Name) : Nat :=
  names.foldl (init := 0) fun next n =>
    match n with
    | .num parent k => if parent == stem then max next (k + 1) else next
    | _ => next

/-- The operands of `i` if it applies the operation `name`. -/
def operands? {env : Env Unit} {α : Type} (name : Name) :
    Instruction env α → Option (Array ValId)
  | .apply _ _ r _ args _ _ => if r.name == name then some args else none
  | .const .. => none

variable {src tgt : Env Unit} [base ≼ src] [base ≼ tgt] {α : Type}

/-- Names and labels not yet used in the function, and the output so far: the finished blocks,
the open block, the values that replace source results of straight-line fragments, and whether
an approximating fragment was spliced.  No instruction written so far has successors, which is
the invariant the result inherits. -/
private structure State (tgt : Env Unit) (α : Type) where
  values : ValueNames
  nextLabel : Nat
  blocks : Array (Block tgt α) := #[]
  label : Label := ⟨.base⟩
  params : Array (ValDecl tgt) := #[]
  instrs : Array (Instruction tgt α) := #[]
  info : α
  /-- `subst[i]` is what replaces source value `i` in every use. -/
  subst : Array ValId
  approximate : Bool := false
  /-- The functions the blocks dropped so far held a code constant of. -/
  removed : Array Name := #[]
  blocks_shaped : ∀ b ∈ blocks, b.NoSuccessors := by simp
  instrs_shaped : ∀ i ∈ instrs, i.succs.size = 0 := by simp

/-- What the pass reads: where it is; inside the region of a `base.old` being inlined, the
block its returns go to; and whether it is inside a loop invariant's region. -/
private structure Context where
  site : Site
  exit : Option Label := none
  inInvariant : Bool := false
  /-- Whether it is inside a clause's region. -/
  inClause : Bool := false

private abbrev M (tgt : Env Unit) (α : Type) :=
  ReaderT Context (StateT (State tgt α) (Except (Located Reason)))

private def fail {β : Type} (reason : Reason) : M tgt α β := do
  let site := (← read).site
  throw { site with reason }

/-- What the table gives, or its failure as `reason` says. -/
private def liftExcept {β : Type} (reason : Fragment.Error → Reason) (e : Except Fragment.Error β) :
    M tgt α β :=
  match e with
  | .ok v => pure v
  | .error e => fail (reason e)

private def located {β : Type} (label : Label) (count : Nat) (act : M tgt α β) : M tgt α β :=
  withReader (fun c => { c with site.point := some ⟨label, count⟩ }) act

private def labelStem : Name := .str .base "lower"

private def freshLabel : M tgt α Label :=
  modifyGet fun s => (⟨.num labelStem s.nextLabel⟩, { s with nextLabel := s.nextLabel + 1 })

/-- A fresh value named `stem.k`, its suffix above every one of the stem in use. -/
private def freshVal (stem : Name) : M tgt α ValId :=
  modifyGet fun s =>
    let (v, values) := s.values.fresh stem
    (v, { s with values })

/-- Record that `f` goes in: the output approximates if `f` does.  Every fragment goes in by
`splice` or `inline`, which record it, the marks of the state at the call too. -/
private def note (f : Fragment.Shaped tgt) : M tgt α Unit :=
  modify fun s => { s with approximate := s.approximate || f.val.approximate }

/-- Append `i`, which has no successors, to the open block. -/
private def emit (i : Instruction tgt α) (h : i.succs.size = 0) : M tgt α Unit :=
  modify fun s => { s with
    instrs := s.instrs.push i
    instrs_shaped := fun j hj => (Array.mem_push.mp hj).elim (s.instrs_shaped j) (· ▸ h) }

private def start (label : Label) (params : Array (ValDecl tgt)) (info : α) : M tgt α Unit :=
  modify fun s => { s with label, params, instrs := #[], info, instrs_shaped := by simp }

private def finish (term : Terminator tgt α) : M tgt α Unit :=
  modify fun s => { s with
    blocks := s.blocks.push ⟨s.label, s.params, s.instrs, term, s.info⟩
    blocks_shaped := fun b hb => (Array.mem_push.mp hb).elim (s.blocks_shaped b)
      fun e => e ▸ s.instrs_shaped }

/-- The labels of the blocks of a body `bs` its entry, the first, reaches (`Body.dropUnreached`),
and the functions the others hold a code constant of, at any depth: the calls that go with them. -/
private def reachedOf (bs : Array (Block tgt α)) : Std.HashSet Label × Array Name :=
  let reached : Std.HashSet Label := .ofList ((Body.dropUnreached bs.toList).map (·.label))
  let dropped := bs.toList.filter fun b => !reached.contains b.label
  (reached, ((Block.withNestedList dropped).flatMap Block.callees).toArray)

private def mapType (tbl : Table src tgt) (t : TypeExpr src) : M tgt α (TypeExpr tgt) :=
  liftExcept .type (tbl.type t)

private def mapDecl (tbl : Table src tgt) (d : ValDecl src) : M tgt α (ValDecl tgt) :=
  return ⟨d.id, ← mapType tbl d.type⟩

/-- The types of `argc` operands of a source operation of the signature `isig` at `typeArgs`,
mapped: what each formal of its fragment takes.  None when the operands do not fit the signature,
which in a checked module they do. -/
private def operandTypes (tbl : Table src tgt) {isig : InsnSig src}
    (typeArgs : TypeArgs src isig.scope) (argc : Nat) : M tgt α (Array (TypeExpr tgt)) :=
  ((isig.operandTypes? typeArgs argc).getD #[]).mapM (mapType tbl)

/-- Where fragment `f`, applied to `args` of the types `types`, lands: its parameters bound to
`args`, each of its type, its other values fresh, its blocks fresh, and exit `i` sent to
`exits[i]`. -/
private def placement (op : Name) (f : Fragment tgt Unit) (args : Array ValId)
    (types : Array (TypeExpr tgt)) (exits : Array Target.Raw)
    (result : Option (ValId × ValId) := none) : M tgt α Fragment.Placement := do
  let params := f.params
  unless params.size == args.size do fail (.operands op params.size args.size)
  for ((p, t), k) in (params.zip types).zipIdx do
    unless p.type == t do fail (.operandType op k p.type.toRaw t.toRaw)
  let mut vals : Array ValId := #[]
  for h : i in [:f.names.size] do
    match params.findIdx? (·.id.id == i), result with
    | some j, _ => vals := vals.push args[j]!
    | none, some (r, v) =>
      if v.id == i then vals := vals.push r else vals := vals.push (← freshVal f.names[i])
    | none, none => vals := vals.push (← freshVal f.names[i])
  let mut labels : Array (Label × Label) := #[]
  for b in Block.withNestedList f.blocks.toList do
    if some b.label == (f.blocks[0]?.map (·.label)) then continue
    labels := labels.push (b.label, ← freshLabel)
  let exitOf := f.exits.zip exits
  return Fragment.Placement.ofBindings (fun v => vals[v.id]?.getD v) labels exitOf

/-- An element of a slice is an element. -/
private theorem mem_of_mem_extract {β : Type} {as : Array β} {a : β} {i j : Nat}
    (h : a ∈ as.extract i j) : a ∈ as := by
  obtain ⟨k, -, rfl⟩ := Array.mem_extract_iff_getElem.mp h
  exact Array.getElem_mem _

omit [base ≼ tgt] in
/-- The instructions of a placed block of a shaped fragment have no successors. -/
private theorem size_succs_of_placed {f : Fragment.Shaped tgt} {p : Fragment.Placement} {info : α}
    {b : Block tgt α} (hb : b ∈ f.val.place p info) {i : Instruction tgt α} (hi : i ∈ b.instrs) :
    i.succs.size = 0 :=
  f.noSuccessors_place p info b hb i hi

/-- Splice `f`, placed by `p`: its entry's instructions end the open block with the entry's
terminator, and its other blocks follow. -/
private def splice (op : Name) (f : Fragment.Shaped tgt) (p : Fragment.Placement) (info : α) :
    M tgt α Unit := do
  note f
  let placed := f.val.place p info
  match h0 : placed[0]? with
  | none => fail (.noEntry op)
  | some entry =>
    have hentry : entry ∈ placed := Array.mem_of_getElem? h0
    for h : i in entry.instrs do emit i (size_succs_of_placed hentry h)
    finish entry.term
    modify fun s => { s with
      blocks := s.blocks ++ placed.extract 1
      blocks_shaped := fun b hb => (Array.mem_append.mp hb).elim (s.blocks_shaped b) fun hb =>
        f.noSuccessors_place p info b (mem_of_mem_extract hb) }

/-- The instructions of the entry of the straight-line fragment `f` applied to `args` of the
types `types`, appended to the open block, standing for a value of type `type`: the value
`delivered` the fragment delivers (`Fragment.straight?`), placed, which is returned, the name
`result` for one the fragment defines and the operand for one it forwards.  Refused when
`delivered` is not of `type`, which the jump that inlining drops would have checked.  The one rule
of every inlining: an operation's fragment and the marks of the state at the call. -/
private def inline (op : Name) (f : Fragment.Shaped tgt) (args : Array ValId)
    (types : Array (TypeExpr tgt)) (result : ValId) (delivered : ValDecl tgt) (type : TypeExpr tgt)
    (info : α) : M tgt α ValId := do
  unless delivered.type == type do fail (.resultType op delivered.type.toRaw type.toRaw)
  note f
  let p ← placement op f.val args types #[] (result := some (result, delivered.id))
  let placed := f.val.place p info
  match h0 : placed[0]? with
  | none => pure ()
  | some entry =>
    for h : j in entry.instrs do emit j (size_succs_of_placed (Array.mem_of_getElem? h0) h)
  return p.val delivered.id

/-- Refuse, inside a clause's region, the fragment `f` of the source operation `op` if it writes: a
clause changes no state.  Checked where `f` is placed, before the lowering drops the blocks a body
does not reach, which the check of the output would not see. -/
private def keepsState (op : Name) (f : Fragment.Shaped tgt) : M tgt α Unit := do
  let writes := (Block.withNestedList f.val.blocks.toList).any (·.instrs.any (·.effect == .writes))
  if (← read).inClause && writes then fail (.clauseWrites op)

private def terminator (tbl : Table src tgt) (t : Terminator src α) : M tgt α Unit := do
  let .apply info r typeArgs args succs regions := t
  unless regions.isEmpty do fail (.regions r.name)
  let f ← liftExcept (.fragment r.name) (tbl.term t)
  keepsState r.name f
  unless f.val.exits.size == succs.size do fail (.exits r.name f.val.exits.size succs.size)
  -- A return inside the region of a `base.old` being inlined goes to the region's join.
  let exit := (← read).exit
  let succs := succs.map fun k =>
    match exit with
    | some join => if k.label = Label.exit then ⟨join, k.args⟩ else k
    | none => k
  let p ← placement r.name f.val args (← operandTypes tbl typeArgs args.size) succs
  splice r.name f p info

mutual

private def instruction (tbl : Table src tgt) (i : Instruction src α) : M tgt α Unit := do
  match i with
  | .const info d c => emit (.const info (← mapDecl tbl d) c) rfl
  | .apply info d r typeArgs args succs regions =>
    if !regions.isEmpty then
      if r.name == (Base.old.ref (e := src)).name then
        if (← read).inInvariant then fail .oldInInvariant
        return ← old tbl info d typeArgs.args succs regions
      if i.isLoopInvariant then return ← invariant tbl info d regions
      fail (.regions r.name)
    let f ← liftExcept (.fragment r.name) (tbl.insn i)
    keepsState r.name f
    unless f.val.exits.size == succs.size + 1 do
      fail (.exits r.name f.val.exits.size succs.size)
    let types ← operandTypes tbl typeArgs args.size
    match f.val.straight? with
    | some v =>
      -- An operand the fragment forwards replaces the result in its uses.
      let w ← inline r.name f args types d.id v (← mapType tbl d.type) info
      unless w == d.id do modify fun s => { s with subst := s.subst.set! d.id.id w }
    | none =>
      let rest ← freshLabel
      let p ← placement r.name f.val args types (#[⟨rest, #[]⟩] ++ succs)
      splice r.name f p info
      start rest #[← mapDecl tbl d] info

termination_by sizeOf i
decreasing_by all_goals simp_wf; omega

/-- `%d = base.loopInvariant { region }`, its region lowered as a clause's is, a body of its own
that sees what is in scope at the start of its block, written apart from the open block. -/
private def invariant (tbl : Table src tgt) (info : α) (d : ValDecl src)
    (regions : Array (Region src α)) : M tgt α Unit := do
  let ⟨[region]⟩ := regions | fail (.regions (Base.loopInvariant.ref (e := src)).name)
  let outer ← get
  set { outer with blocks := #[], blocks_shaped := by simp }
  withReader (fun c => { c with exit := none, inInvariant := true }) do
    for b in region.blocks do block tbl b
  let inner ← get
  set { inner with blocks := outer.blocks, blocks_shaped := outer.blocks_shaped
                   label := outer.label, params := outer.params, info := outer.info
                   instrs := outer.instrs, instrs_shaped := outer.instrs_shaped }
  let (reached, removed) := reachedOf inner.blocks
  modify fun s => { s with removed := s.removed ++ removed }
  let lowered : Region tgt α := ⟨inner.blocks.filter fun b => reached.contains b.label⟩
  let writes : Option (Instruction tgt α) := (Block.withNestedList lowered.blocks.toList).findSome?
    fun b => b.instrs.find? (·.effect == .writes)
  if let some (.apply _ _ r ..) := writes then fail (.invariantWrites r.name)
  emit (.apply info (← mapDecl tbl d) (Base.loopInvariant.ref (e := tgt)) ⟨#[], rfl⟩ #[] #[]
    #[lowered]) rfl
termination_by sizeOf regions
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  obtain ⟨blocks⟩ := region; simp only at this; simp_wf; omega

/-- `%d = base.old[e, a] ^err(…) { region }`, inlined (the module's section on `base.old`). -/
private def old (tbl : Table src tgt) (info : α) (d : ValDecl src)
    (typeArgs : Array (TypeArg src)) (succs : Array Target.Raw) (regions : Array (Region src α)) :
    M tgt α Unit := do
  let (⟨[⟨.type, e⟩, ⟨.type, a⟩]⟩, ⟨[err]⟩) := (typeArgs, succs) | fail .oldShape
  let ⟨[region]⟩ := regions | fail .oldShape
  let some entry := region.blocks[0]? | fail .oldShape
  let oldName := (Base.old.ref (e := src)).name
  let (e, a) := (← mapType tbl e, ← mapType tbl a)
  let join ← freshLabel
  let rest ← freshLabel
  let stem : Name := .str .base "old"
  let mark ← liftExcept (.fragment oldName) tbl.callState
  let some unit := mark.val.straight? | fail .atCallForm
  discard <| inline oldName mark #[] #[] (← freshVal stem) unit Base.Unit info
  finish (.jump info ⟨entry.label, #[]⟩)
  withReader (fun c => { c with exit := some join }) do
    for b in region.blocks do block tbl b
  let returned ← freshVal stem
  start join #[⟨returned, Base.Except e a⟩] info
  let f ← liftExcept (.fragment oldName) (tbl.atCall (Base.Except e a))
  let some v := f.val.straight? | fail .atCallForm
  let atCall ← inline oldName f #[returned] #[Base.Except e a] (← freshVal stem) v (Base.Except e a)
    info
  finish (.apply info Base.Except.case.ref ⟨#[.ty e, .ty a], rfl⟩ #[atCall] #[⟨rest, #[]⟩, err] #[])
  start rest #[← mapDecl tbl d] info
termination_by sizeOf regions
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹_›
  obtain ⟨blocks⟩ := region; simp only at this; simp_wf; omega

private def block (tbl : Table src tgt) (b : Block src α) : M tgt α Unit := do
  located b.label 0 do start b.label (← b.params.mapM (mapDecl tbl)) b.info
  for h : k in [:b.instrs.size] do
    located b.label k (instruction tbl b.instrs[k])
  located b.label b.instrs.size (terminator tbl b.term)
termination_by sizeOf b
decreasing_by
  obtain ⟨label, params, instrs, term, info⟩ := b
  have := Array.sizeOf_getElem instrs k h.upper
  simp_wf
  omega

end

omit [base ≼ tgt] in
/-- Mapping uses keeps the number of an instruction's successors. -/
private theorem size_succs_mapUses (sub : ValId → ValId) (i : Instruction tgt α) :
    (i.mapUses sub).succs.size = i.succs.size := by
  cases i with
  | const => rfl
  | apply _ _ _ _ _ _ regions => cases regions; simp [Instruction.mapUses, Instruction.succs]

omit [base ≼ tgt] in
/-- An instruction of a list with its uses mapped is one of the list's, with its uses mapped. -/
private theorem mem_mapUsesList (sub : ValId → ValId) {j : Instruction tgt α} :
    ∀ {is : List (Instruction tgt α)}, j ∈ Instruction.mapUsesList sub is →
      ∃ i ∈ is, j = i.mapUses sub
  | [], hj => by simp [Instruction.mapUsesList] at hj
  | i :: is, hj => by
    simp only [Instruction.mapUsesList, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ⟨i, List.mem_cons_self, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_mapUsesList sub hj
      exact ⟨k, List.mem_cons_of_mem i hk, rfl⟩

omit [base ≼ tgt] in
/-- An instruction of a block with its uses mapped is one of the block's, with its uses mapped. -/
private theorem mem_instrs_mapUses (sub : ValId → ValId) {b : Block tgt α} {j : Instruction tgt α}
    (hj : j ∈ (b.mapUses sub).instrs) : ∃ i ∈ b.instrs, j = i.mapUses sub := by
  obtain ⟨label, params, ⟨instrs⟩, term, info⟩ := b
  simp only [Block.mapUses, Array.mem_def] at hj ⊢
  exact mem_mapUsesList sub hj

omit [base ≼ tgt] in
/-- Mapping uses keeps a block without instruction successors so. -/
private theorem noSuccessors_mapUses (sub : ValId → ValId) {b : Block tgt α} (h : b.NoSuccessors) :
    (b.mapUses sub).NoSuccessors := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_instrs_mapUses sub hj
  rw [size_succs_mapUses]
  exact h i hi

/-- The blocks of one body of a function, lowered in the state `s`, which the function's bodies
share so that the names and labels they add do not clash: the blocks the body's entry reaches,
none with instruction successors, and the state after them. -/
private def body (tbl : Table src tgt) (context : Context) (blocks : Array (Block src α))
    (s : State tgt α) :
    Except (Located Reason)
      ({ bs : Array (Block tgt α) // ∀ b ∈ bs, b.NoSuccessors } × State tgt α) := do
  let ((), s) ← ((blocks.forM (block tbl)).run context).run
    { s with blocks := #[], blocks_shaped := by simp }
  -- A value a straight-line fragment delivers may itself be one that replaces another, in any
  -- order of the blocks: follow the replacements to the end, at most as many as there are.
  let rec sub : Nat → ValId → ValId
    | 0, v => v
    | fuel + 1, v => match s.subst[v.id]? with
      | some w => if w == v then v else sub fuel w
      | none => v
  let sub := sub s.subst.size
  -- The blocks the entry reaches, by label, so that the kept blocks are among the written ones.
  let (reached, removed) := reachedOf s.blocks
  let kept := s.blocks.filter fun b => reached.contains b.label
  return (⟨kept.map (·.mapUses sub), fun b hb => by
    obtain ⟨c, hc, rfl⟩ := Array.mem_map.mp hb
    exact noSuccessors_mapUses sub (s.blocks_shaped c (Array.mem_of_mem_filter hc))⟩,
    { s with removed := s.removed ++ removed })

/-- `fn` lowered, its body and the regions of its contract, each a body of its own: every block
of the result's body has no instruction successors; whether an approximating fragment was
spliced; and the functions the blocks dropped held a code constant of.  An extern function has
no body and keeps its contract. -/
private def func (tbl : Table src tgt) (fn : Func src α) :
    Except (Located Reason)
      ({ fn : Func tgt α // ∀ b ∈ fn.blocks, b.NoSuccessors } × Bool × Array Name) := do
  let context : Context := { site := { function := fn.name } }
  let signature : M tgt α (Array (ValDecl tgt) × TypeExpr tgt) := do
    return (← fn.params.mapM (mapDecl tbl), ← mapType tbl fn.retType)
  let state : State tgt α := {
    values := .of fn.names
    nextLabel := nextIndex labelStem (fn.allBlocks.toArray.map (·.label.name))
    info := fn.info
    subst := Array.ofFn (n := fn.names.size) fun i => ⟨i.val⟩ }
  let ((params, retType), s) ← (signature.run context).run state
  let (blocks, s) ← body tbl context fn.blocks s
  let region (r : Region src α) : StateT (State tgt α) (Except (Located Reason)) (Region tgt α) :=
    fun s => do
    let (blocks, s) ← body tbl { context with inClause := true } r.blocks s
    return (⟨blocks.val⟩, s)
  let (contract, s) ← (fn.contract.traverseRegions region).run s
  return (⟨{ name := fn.name, params, retType, extern := fn.extern, blocks := blocks.val, contract
             names := s.values.names, info := fn.info }, blocks.property⟩,
    s.approximate, s.removed)

/-- The module of the lowered functions `funcs`, before it is rechecked. -/
private def assemble (m : Module.Raw src α)
    (funcs : Array { fn : Func tgt α // ∀ b ∈ fn.blocks, b.NoSuccessors }) : Module.Raw tgt α :=
  { name := m.name, funcs := funcs.map (·.val), info := m.info }

/-- What `assemble` builds has no instruction successors. -/
private theorem noSuccessors_assemble (m : Module.Raw src α)
    (funcs : Array { fn : Func tgt α // ∀ b ∈ fn.blocks, b.NoSuccessors }) :
    NoSuccessors (assemble m funcs) := by
  intro fn hfn
  obtain ⟨g, -, rfl⟩ := Array.mem_map.mp hfn
  exact g.property

end Lower

/-- The module of the stage `s` lowered by `tbl`, rechecked, as the next stage, with
`NoSuccessors` established, approximate if an approximating fragment went in or the table says
a function it lowered approximates, with the calls of the blocks it dropped; or why not. -/
def lower {src tgt : Env Unit} [base ≼ src] [base ≼ tgt] {α : Type}
    {P : Module.Raw src α → Prop} (tbl : Lower.Table src tgt) (s : Lower.Stage src α P) :
    Except (Lower.Located Lower.Reason) (Lower.Stage tgt α NoSuccessors) := do
  let m := s.module.raw
  let refuse (reason : Lower.Reason) : Lower.Located Lower.Reason := { function := m.name, reason }
  unless m.ghosts.isEmpty do throw (refuse .ghosts)
  let lowered ← m.funcs.mapM (Lower.func tbl)
  let funcs := lowered.map (·.1)
  match h : Module.Raw.check (Lower.assemble m funcs) with
  | .ok m' =>
    return s.next m' (Module.Raw.raw_of_check h ▸ Lower.noSuccessors_assemble m funcs)
      (approximating := lowered.any (·.2.1) || funcs.any (tbl.approximates ·.val))
      (removed := lowered.filterMap fun (fn, _, gs) =>
        if gs.isEmpty then none else some (fn.val.name, gs.toList))
  | .error names => throw (refuse (.illFormed names))

end

end Strata.Dyn
