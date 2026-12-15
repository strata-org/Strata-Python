/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import StrataDyn.Rewrite
public import StrataDyn.Traverse
public import StrataDyn.Build
public import StrataDyn.Build.Straight
public import StrataDyn.Uses
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Fragments

A fragment says what one operation of a source environment is in a target environment: an open
graph over the target, entered with the operation's operands and left by one of several named
exits, each delivering its payload.  `lower` (`StrataDyn/Lower.lean`) replaces each operation by
its fragment, wiring the exits to the operation's continuation and successors.

A fragment is local: its values are `0, …, names.size - 1`, its labels its own, and its exits are
labels no block carries.  `place` renames all of them for the function the fragment lands in.
A fragment is written in the builder (`StrataDyn/Build.lean`) and read off its state
(`emitted`); `StrataDyn/Lower/Fragment/Build.lean` has `Fragment.build`, which writes one with
the typed emitters, and `Fragment.sameOp`, the fragment of an operation the target declares under
the same signature shape: the operation applied, then a transfer to each exit.

A fragment is Core-shaped when no instruction of its blocks has successors (`NoSuccessors`,
decidable): its exits are then its terminators', which is what lets `lower` establish the same of
its output.  It is closed when it captures nothing of the function it lands in and leaves only by
its exits (`closed`): a mistaken table may say what an operation means, but not take control of
its caller.  `build` and `sameOp` return a `Shaped` fragment, one carrying both proofs, and fail
on a fragment that is not, so the check sits where fragments are made.

A fragment is *approximate* when it says what the operation may do rather than what it does: the
gap, which leaves an arm of a dispatch unmodelled (`StrataDyn/Core/Table.lean`).  `lower` marks its output
approximate if any went in (`Lower.Stage.next`), since a module with one is for verification
only.
-/

namespace Strata.Dyn

public section

/-- No instruction of the block has successors: its exits are its terminator's. -/
@[expose] def Block.NoSuccessors {env : Env Unit} {α : Type} (b : Block env α) : Prop :=
  ∀ i ∈ b.instrs, i.succs.size = 0

instance {env : Env Unit} {α : Type} (b : Block env α) : Decidable b.NoSuccessors :=
  inferInstanceAs (Decidable (∀ i ∈ b.instrs, i.succs.size = 0))

/-- No instruction of the block has regions: what the regions pass establishes
(`StrataDyn/Lower/Regions.lean`) and `lower` requires. -/
@[expose] def Block.NoRegions {env : Env Unit} {α : Type} (b : Block env α) : Prop :=
  ∀ i ∈ b.instrs, i.regions.size = 0

instance {env : Env Unit} {α : Type} (b : Block env α) : Decidable b.NoRegions :=
  inferInstanceAs (Decidable (∀ i ∈ b.instrs, i.regions.size = 0))

/-- An open graph over `env`.  `blocks[0]` is the entry, whose parameters are the fragment's
operands; a transfer to one of `exits`, labels no block carries, leaves the fragment with the
transfer's arguments as that exit's payload.  Values are `0, …, names.size - 1`, `names[i]` the
stem value `i` is named after; labels are local too.  No transfer names the entry. A fragment may carry logical expression
regions, which later shape contracts validate. -/
structure Fragment (env : Env Unit) (α : Type) where
  blocks : Array (Block env α)
  exits  : Array Label
  names  : Array Name
  /-- Whether the fragment approximates its operation, as a gap does, rather than
  translating it: a module it goes into must never feed execution. -/
  approximate : Bool := false

namespace Fragment

variable {env : Env Unit} {α : Type}

/-- Where a fragment lands: `val` renames its values, `label` its blocks, and `exit` sends a
transfer to an exit to where its payload goes, the exit's arguments first, the payload after. -/
structure Placement where
  val   : ValId → ValId
  label : Label → Label
  exit  : Label → Option Target.Raw

/-- A placement from value bindings, label renamings and exit destinations. -/
def Placement.ofBindings (values : ValId → ValId) (labels : Array (Label × Label))
    (exits : Array (Label × Target.Raw)) : Placement where
  val := values
  label l := ((labels.find? (·.1 == l)).map (·.2)).getD l
  exit l := (exits.find? (·.1 == l)).map (·.2)

/-- `k` placed: to an exit's destination with the payload appended, or to the renamed block. -/
def Placement.target (p : Placement) (k : Target.Raw) : Target.Raw :=
  match p.exit k.label with
  | some e => ⟨e.label, e.args ++ k.args.map p.val⟩
  | none => ⟨p.label k.label, k.args.map p.val⟩

/-- `d` renamed. -/
def Placement.decl (p : Placement) (d : ValDecl env) : ValDecl env := ⟨p.val d.id, d.type⟩

/-- Rename one block after its nested regions have already been visited. -/
private def renameBlock {β : Type} (p : Placement) (b : Block env β) : Block env β :=
  let instrs := b.instrs.map fun
    | .const info d c => .const info (p.decl d) c
    | .apply info d r ts args ks rs =>
      .apply info (p.decl d) r ts (args.map p.val) (ks.map p.target) rs
  let .apply info r ts args ks rs := b.term
  { b with
    label := p.label b.label
    params := b.params.map p.decl
    instrs := instrs
    term := .apply info r ts (args.map p.val) (ks.map p.target) rs }

/-- Region-local returns stay local; captures, definitions and labels share the placement. -/
private def placeRegions {β : Type} (p : Placement) (ann : β → α) (rs : Array (Region env β)) :
    Array (Region env α) :=
  let localPlacement := { p with exit := fun _ => none }
  rs.map fun r =>
    let r := Id.run (r.traverseBlocks fun b => pure [renameBlock localPlacement b])
    r.map ann

/-- `i` placed, its annotation and its regions' read by `ann`, including its logical binder
regions.  A fragment built at `Unit` is annotated with the instruction it stands for
(`fun _ => info`); one annotated `Option α` keeps, where it says, the source instruction an
output instruction comes from (`(·.getD info)`). -/
def placeInstruction {β : Type} (p : Placement) (ann : β → α) : Instruction env β → Instruction env α
  | .const info d c => .const (ann info) (p.decl d) c
  | .apply info d r typeArgs args succs regions =>
    .apply (ann info) (p.decl d) r typeArgs (args.map p.val) (succs.map p.target)
      (placeRegions p ann regions)

/-- `t` placed, its annotations read by `ann`. -/
def placeTerminator {β : Type} (p : Placement) (ann : β → α) : Terminator env β → Terminator env α
  | .apply info r typeArgs args succs regions =>
    .apply (ann info) r typeArgs (args.map p.val) (succs.map p.target)
      (placeRegions p ann regions)

/-- `b` placed, its annotations read by `ann`. -/
def placeBlock {β : Type} (p : Placement) (ann : β → α) (b : Block env β) : Block env α where
  label  := p.label b.label
  params := b.params.map p.decl
  instrs := b.instrs.map (placeInstruction p ann)
  term   := placeTerminator p ann b.term
  info   := ann b.info

/-- The fragment's blocks placed by `p`, the entry first, their annotations read by `ann`. -/
def place {β : Type} (f : Fragment env β) (p : Placement) (ann : β → α) : Array (Block env α) :=
  f.blocks.map (placeBlock p ann)

/-! ## Core-shaped fragments -/

/-- No instruction of any block of the fragment has successors: the fragment is in Core's
control form, and leaves only by its terminators. -/
@[expose] def NoSuccessors (f : Fragment env α) : Prop := ∀ b ∈ f.blocks, b.NoSuccessors

instance (f : Fragment env α) : Decidable f.NoSuccessors :=
  inferInstanceAs (Decidable (∀ b ∈ f.blocks, b.NoSuccessors))

/-- Why a table gives no fragment of an operation or no image of a type, or a fragment is not
one the passes take: a closed sum, so that a refusal is data, compared
structurally, from the table to the chain's located error (`Lower.Reason.fragment`, `type`). -/
inductive Error where
  /-- An instruction of the fragment has successors (`NoSuccessors`). -/
  | successors
  /-- The graph is not closed (`Graph.closed`). -/
  | notClosed
  /-- The builder was misused, in its own words: a block left open, an instruction emitted with
  no block open. -/
  | builder (misuses : Array String)
  /-- `name` is not an operation of the target. -/
  | notOperation (name : Name)
  /-- The type arguments do not fit the operation `name`. -/
  | typeArgs (name : Name)
  /-- The operation `name` does not take `count` operands. -/
  | operandCount (name : Name) (count : Nat)
  /-- The operation `name` returns a value and has successors, so no fragment of Core's shape
  applies it. -/
  | resultAndSuccessors (name : Name)
  /-- The target cannot emit the operation `name` a fragment applies, at the type arguments
  given (`Build.emitter`). -/
  | emitter (name : Name)
  /-- The source type head `head` has no image under the target's policy. -/
  | noImage (head : Name)
  /-- The source primitive `head` takes arguments, which the datatype that represents it does
  not. -/
  | imageArity (head : Name)
  /-- The image of a type is not a type of the target. -/
  | imageIllFormed
  /-- The image of the source datatype `datatype` does not declare the source's constructors in
  the source's order, each with as many fields: a case leaves by its arms in that order, and
  construction reads a constructor by name. -/
  | caseLayout (datatype : Name)
  /-- A constant, which has no fragment: it is a literal at its uses. -/
  | constant
  /-- The table does not say how the state at the call is read, so `base.old` is not lowered. -/
  | noStateAtCall
  /-- The table does not cover the operation `op`: a language's table that translates part of
  its source. -/
  | uncovered (op : Name)
deriving BEq

/-- `e` as a sentence. -/
def Error.text : Error → String
  | .successors => "an instruction of the fragment has successors"
  | .notClosed => "the graph is not closed: it defines a value or a label twice, uses a value it \
      does not define, names a label that is neither its own block nor its exit, or returns from \
      the function it lands in"
  | .builder misuses => "; ".intercalate misuses.toList
  | .notOperation name => s!"{name.escaped} is not an operation of the target"
  | .typeArgs name => s!"the type arguments of {name.escaped} do not fit"
  | .operandCount name count => s!"{name.escaped} does not take {count} operands"
  | .resultAndSuccessors name =>
    s!"{name.escaped} returns a value and has successors, so it is not Core-shaped"
  | .emitter name => s!"the target cannot emit {name.escaped} at these type arguments"
  | .noImage head => s!"{head.escaped} has no image under the policy"
  | .imageArity head => s!"{head.escaped} takes arguments, which its representation does not"
  | .imageIllFormed => "the image of a type is not a type of the target"
  | .caseLayout d => s!"the image of {d.escaped} does not declare its constructors in the source's \
      order, each with as many fields"
  | .constant => "a constant has no fragment"
  | .noStateAtCall =>
    "the table does not say how the state at the call is read, so `base.old` is not lowered"
  | .uncovered op => s!"{op.escaped} is not covered"

instance : ToString Error := ⟨Error.text⟩

/-- The emitter of the operation `name` of `env` at `typeArgs` (`Build.emitter`), or why not. -/
def emitter (env : Env Unit) (name : Name) (typeArgs : Array TypeExpr.Raw) :
    Except Error (Name → Array ValId → BuildM env Unit ValId) :=
  (Build.emitter env name typeArgs).mapError fun _ => .emitter name

/-- What closure reads of an open graph (`Graph.closed`): the labels of its own blocks, the
entry's first, and those their transfers name; each region of it, at any depth, as its blocks'
labels and those their transfers name; its exits; the values it defines and those it uses; and
how many values it has. -/
structure Graph where
  blocks : Array Label
  targets : Array Label
  regions : Array (Array Label × Array Label)
  exits : Array Label
  defs : Array ValId
  uses : Array ValId
  size : Nat

/-- Whether the open graph `g` is closed, so that placing it captures nothing of the function it
lands in and it leaves only by its exits: its labels, its regions' and its exits are distinct and
none is `Label.exit`, and the values it defines are distinct; a transfer of its own blocks names one
of them other than the entry, which is spliced into the block the operation was in, or an exit, and
never returns from the function; a transfer inside a region names a block of that region or returns
from it (`Label.exit`); and every value it uses it defines, each below its number of values, which
is what placing renames. -/
def Graph.closed (g : Graph) : Bool :=
  let labels := g.blocks ++ g.regions.flatMap (·.1) ++ g.exits
  let set (ls : Array Label) : Std.HashSet Label := ls.foldl (·.insert ·) {}
  let distinct := (set labels).size == labels.size
  let leaving := set (g.blocks.extract 1 ++ g.exits)
  let defs : Std.HashSet ValId := g.defs.foldl (·.insert ·) {}
  distinct && defs.size == g.defs.size && !labels.contains Label.exit &&
    g.targets.all leaving.contains &&
    g.regions.all (fun (own, targets) =>
      let own := set own
      targets.all fun l => l == Label.exit || own.contains l) &&
    g.uses.all defs.contains && g.defs.all (·.id < g.size)

/-- The labels a block's transfers name, its instructions' and its terminator's. -/
def Block.targets (b : Block env α) : Array Label :=
  (b.instrs.flatMap (·.succs) ++ b.term.succs).map (·.label)

/-- Each of the regions `rs`, and each region of their blocks, `fuel` deep: its blocks' labels
and those their transfers name (`Graph.regions`). -/
def scopes : Nat → Array (Region env α) → Array (Array Label × Array Label)
  | 0, _ => #[]
  | fuel + 1, rs => rs.flatMap fun r =>
    #[(r.blocks.map (·.label), r.blocks.flatMap Block.targets)] ++
      scopes fuel (r.blocks.flatMap fun b => b.instrs.flatMap (·.regions) ++ b.term.regions)

/-- What closure reads of the fragment (`Graph`). -/
def graph (f : Fragment env α) : Graph :=
  let nested := f.blocks.toList.flatMap fun b =>
    Instruction.nestedBlocksList b.instrs.toList ++ Terminator.nestedBlocks b.term
  let all := f.blocks.toList ++ nested
  -- Regions nest no deeper than they have blocks.
  { blocks := f.blocks.map (·.label)
    targets := f.blocks.flatMap Block.targets
    regions := scopes (nested.length + 1)
      (f.blocks.flatMap fun b => b.instrs.flatMap (·.regions) ++ b.term.regions)
    exits := f.exits
    defs := all.toArray.flatMap fun b => b.params.map (·.id) ++ b.instrs.map (·.result.id)
    uses := all.toArray.flatMap (·.uses)
    size := f.names.size }

/-- Whether the fragment is closed (`Graph.closed`). -/
def closed (f : Fragment env α) : Bool := f.graph.closed

/-- A fragment annotated `β` with no instruction successors that is closed, with the proofs. -/
abbrev ShapedAt (env : Env Unit) (β : Type) :=
  { f : Fragment env β // f.NoSuccessors ∧ f.closed = true }

/-- A fragment with no instruction successors that is closed, with the proofs: what a table
gives `lower`. -/
abbrev Shaped (env : Env Unit) := ShapedAt env Unit

/-- `f` as a `ShapedAt` fragment, or a failure if an instruction of it has successors or it is
not closed. -/
def shaped? {β : Type} (f : Fragment env β) : Except Error (ShapedAt env β) :=
  if h : f.NoSuccessors then
    if hc : f.closed then .ok ⟨f, h, hc⟩ else .error .notClosed
  else .error .successors

/-- `f`, marked approximate: it says what its operation may do rather than what it does. -/
def ShapedAt.approximating {β : Type} (f : ShapedAt env β) : ShapedAt env β :=
  ⟨{ f.val with approximate := true }, f.property.1, f.property.2⟩

/-- Placing keeps the number of an instruction's successors. -/
private theorem size_succs_placeInstruction {β : Type} (p : Placement) (ann : β → α)
    (i : Instruction env β) : (placeInstruction p ann i).succs.size = i.succs.size := by
  cases i <;> simp [placeInstruction, Instruction.succs]

/-- Placing a block with no instruction successors gives one. -/
private theorem noSuccessors_placeBlock {β : Type} (p : Placement) (ann : β → α) {b : Block env β}
    (h : b.NoSuccessors) : (placeBlock p ann b).NoSuccessors := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Array.mem_map.mp hi
  rw [size_succs_placeInstruction]
  exact h j hj

/-- The placed blocks of a shaped fragment have no instruction successors. -/
theorem ShapedAt.noSuccessors_place {β : Type} (f : ShapedAt env β) (p : Placement)
    (ann : β → α) : ∀ b ∈ f.val.place p ann, b.NoSuccessors := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Array.mem_map.mp hb
  exact noSuccessors_placeBlock p ann (f.property.1 c hc)

/-- The entry's parameters: the operands the fragment takes. -/
def params (f : Fragment env α) : Array (ValDecl env) :=
  (f.blocks[0]?.map (·.params)).getD #[]

/-- Whether `t` is a jump to `exit` passing exactly one value, and carrying no region: the shape
of a straight-line fragment's normal exit, whose payload is a value the fragment already
defined. -/
def jumpsTo? [base ≼ env] (exit : Label) (t : Terminator env α) : Option ValId :=
  match t with
  | .apply _ r _ args succs ⟨regions⟩ =>
    if r.name == (Base.jump.ref (e := env)).name && args.isEmpty && regions.isEmpty then
      match succs.toList with
      | [⟨l, payload⟩] => if l == exit then
          match payload.toList with
          | [v] => some v
          | _ => none
        else none
      | _ => none
    else none

/-- The value a one-block fragment delivers at `exits[0]` by a plain jump, with its type, if it
is one and the value is in scope at the jump, an entry parameter or a result of the block's own
instructions rather than a value a region of it defines: then its instructions can be appended
to the block the operation was in, with that value for the operation's result, and no block is
split.  Inlining drops the jump, so a value out of scope there, or a jump that carries a region,
which inlining would drop unchecked (`jumpsTo?`), is spliced instead, where the result's
well-formedness refuses it, and the inliner checks the type the jump would have. -/
def straight? [base ≼ env] (f : Fragment env α) : Option (ValDecl env) := do
  let b ← f.blocks[0]?
  guard (f.blocks.size == 1)
  let v ← jumpsTo? (← f.exits[0]?) b.term
  b.params.find? (·.id == v) <|> (b.instrs.find? (·.result.id == v)).map (·.result)

/-! ## Reading an open graph off the builder

An open graph is emitted in the builder a front end emits a function in
(`StrataDyn/Build.lean`), at the annotation `Unit`, or at the one an owner's lowering keeps
(`Fragment.buildAt`).  What differs from a function is how the
builder's state is read when the code has run: `Build.run` drops unreachable blocks, numbers
names and labels and checks `Func.WF`; an open graph is read as the builder left it, the blocks
in the order they were finished and each value's stem, since its exits are labels no block
carries and `place` names everything again where it lands.  The builder's misuses, an
instruction emitted with no block open or a block left open, fail the reading.
`StrataDyn/Lower/Fragment/Build.lean` builds fragments on this; straight-line code for a caller to
splice is `Build.straight` (`StrataDyn/Build/Straight.lean`). -/

variable {β : Type}

/-- What an action emitted in the builder, run from the empty state: what it returned,
the blocks it finished, in that order, and the stem of each value, by id. -/
structure Emitted (env : Env Unit) (α β : Type) where
  value : β
  blocks : Array (Block env α)
  names : Array Name

/-- What `act` emits as `what`, annotated `info` where it says nothing else, or the builder's
misuses, a block left open among them. -/
def emitted {α : Type} (info : α) (what : String) (act : BuildM env α β) :
    Except Error (Emitted env α β) :=
  let (value, s) := (act <* Build.checkClosed what).run (Build.State.init info)
  if s.errors.isEmpty then .ok { value, blocks := s.body.blocks, names := s.stems.map (·.1) }
  else .error (.builder s.misuses)

end Fragment

end

end Strata.Dyn
