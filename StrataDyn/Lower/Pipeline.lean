/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Regions
public import StrataDyn.Lower
public import StrataDyn.Lower.Invariants
public import StrataDyn.Lower.Thread
public import StrataDyn.Core.Table
public import StrataDyn.Cases
public import StrataDyn.Demote
public import StrataDyn.Core.Policy
public import StrataDyn.Core.Vocab
public import StrataDyn.Core.Accessors
public import StrataDyn.Lower.Convert
public import StrataDyn.Lower.Audit
import StrataDyn.Env.WF
import all StrataDyn.Lower.Convert

set_option autoImplicit false

/-!
# The chain of passes from a source module to the stage the conversion to Core takes

`Pipeline.run` chains the passes over `Except`, each making its stage from the last
(`Lower.Stage`): `regions`, which admits a loop invariant's region and no other
(`StrataDyn/Lower/Regions.lean`), `lower` by a fragment table into a `#dyn_core_env` target
(`StrataDyn/Lower.lean`), the loop heads' items as loop invariants
(`StrataDyn/Lower/Invariants.lean`), case lowering (`StrataDyn/Cases.lean`), demotion
(`StrataDyn/Demote.lean`) and the threading of the heap (`StrataDyn/Lower/Thread.lean`).  It
keeps every stage it produced, so a test can run each against the source and a consumer can
read any; the last is what the conversion takes (`Threading.boundary`), with the functions of
the facts threading made, which it is to define (`Threading.facts`).

**Who states a loop invariant.**  From the loop-head pass on, each annotation says who states
the invariant it annotates (`Core.Supplied`): the source, but for the invariants the loop-head
pass and threading make, the analysis's facts, the lowering's gaps and its heap invariant.
`Pipeline.toCore` is the one public way to the conversion that reads them
(`Lower.toCoreSupplied`): it makes every stage itself from the source's module, numbers each of
the source's loop invariants before any pass (`Sited`), and checks that the program holds each
the lowering kept as the source's (`sourceKept`), so no pass between drops, assumes or relabels
one: an invariant by its catalog entry and its row, and a kept invariant whose block the lowering
left without back edges, the check it still is where the block is entered (`Stage.unlooped`), by
its assertion's row, and never in the catalog.  The lowering drops what a gap cuts off, which no
run reaches.  It also checks the pair it returns, that the statements table describes the
program (`Lower.Audit.check`) and that each entry of the catalog agrees with the program's head
and the table, by label and expression (`Lower.Audit.checkCatalog`), which a bare conversion does
not.

Case lowering and demotion are mainline's, at the shapes in which a loop invariant and a logical
binder of the target (`Core.keepsRegions`, a quantifier a fragment states in a body) keep their
regions (`casesUnder`, `demoteUnder`), wrapped as stages here (`Stage.cases`, `Stage.demote`);
the regions pass keeps a loop invariant's regions and those of the owners the table lowers itself
(`Pipeline.retained`, `Lower.Table.retains`): the target's policy (`Core.Target`) says what they apply, the testers and
guarded selectors of a Core-shaped environment (`Core.Accessors.caseOps`) and the default of each
type that has one, its placeholder (`Core.placeholders`): a literal or a constructor, so that no
default can fault where the source returned; demotion rejects a function with a block parameter
of a type without one.  Forging is decided before demotion, which adds a reference type's
placeholder, and the demoted stage carries the result (`Padded`).  Each stage is approximate if an approximating fragment went into it or a stage before
(`Stage.next`), and must then never feed execution; from the loop-head pass on, it is monitored
if that pass made an item a loop invariant, which Dyn's engine skips, and feeds only a run that
checks its loop invariants.  The lowered stage before that pass is kept for exact runs.  A refusal is located, and its reason is
the refusing pass's, carried whole (`Pipeline.Reason`).
-/

namespace Strata.Dyn

public section

/-- What case lowering applies to a datatype's value in a Core-shaped environment: the tester of
each constructor and the guarded selector of each field the environment declares of it
(`Core.Accessors`, which keeps two datatypes' constructors of one last name apart); none where it
declares none, which case lowering refuses. -/
def Core.Accessors.caseOps (ix : Core.Accessors) : CaseOps :=
  let testers : Std.HashMap Name Name := ix.testers.fold (fun m t c => m.insert c.name t) {}
  let selectors : Std.HashMap (Name × String) Name := ix.selectors.fold (init := {}) fun m s f =>
    match f.ctor.fields[f.index]? with
    | some field => m.insert (f.ctor.name, field) s
    | none => m
  { tester := (testers[·]?), selector := fun ctor field => selectors[(ctor, field)]? }

namespace Lower

/-- Why the chain refuses a module: the reason of the pass that refuses it. -/
inductive Pipeline.Reason where
  | regions (reason : Regions.Reason)
  | lower (reason : Lower.Reason)
  | invariants (reason : Invariants.Reason)
  /-- The lowered module is not in the shape case lowering takes (`CasesInputUnder`): an
  instruction of a body has successors, or regions but a loop invariant's or a logical binder's,
  or a terminator is neither the base's control nor a case. -/
  | casesInput
  | cases (error : Cases.Error)
  /-- Each function demotion rejects, with why. -/
  | demote (failures : Array (Name × Demote.Error))
  | thread (reason : Thread.Reason)
deriving BEq

/-- Why case lowering refuses an accessor, in words. -/
private def casesText : Cases.Reason → String
  | .noTester ctor => s!"no tester for {ctor.escaped}"
  | .noSelector ctor field => s!"no selector for the field {field} of {ctor.escaped}"
  | .notInstruction name => s!"{name.escaped} is not an instruction"
  | .typeArgs name => s!"{name.escaped} does not take the datatype's type parameters"
  | .accessorType name =>
    s!"{name.escaped} is not a pure operation from the scrutinee to the expected result type"

/-- Why demotion rejects a function, in words. -/
private def demoteText : Demote.Error → String
  | .noDefault param block =>
    s!"the type of %{param.escaped}, a parameter of ^{block.name.escaped}, has no default: no \
      literal Core can write, and no constructor of placeholders at most \
      {Core.placeholderDepth} deep"
  | .notPrivate => "a reference of the function is not a private cell"
  | .illFormed => "the demoted function is not well formed"

/-- `r` as a sentence. -/
def Pipeline.Reason.text : Pipeline.Reason → String
  | .regions r => s!"regions: {r}"
  | .lower r => s!"lower: {r}"
  | .invariants r => s!"invariants: {r}"
  | .casesInput => "cases: an instruction of a body has successors, or regions but a loop \
      invariant's or a logical binder's, or a terminator is neither the base's control nor a case"
  | .cases (.accessor _ block reason) => s!"cases: ^{block.name.escaped}: {casesText reason}"
  | .cases (.illFormed names) =>
    s!"cases: not well formed: {", ".intercalate (names.toList.map (·.escaped))}"
  | .cases .internal => "cases: the lowered module is not in the shape case lowering returns"
  | .demote failures => "demote: " ++ "; ".intercalate (failures.toList.map fun (f, e) =>
      s!"{f.escaped}: {demoteText e}")
  | .thread r => s!"thread: {r}"

instance : ToString Pipeline.Reason := ⟨Pipeline.Reason.text⟩

/-- A refusal of the chain, where it arises. -/
abbrev Pipeline.Error := Located Pipeline.Reason

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env] {α : Type}

/-- `s` with its cases lowered under the target's policy and its branch arguments moved to
jumps (`Strata.Dyn.casesUnder`), as the next stage, in the shape `CasedUnder`: a loop invariant
and a logical binder of the target (`Core.keepsRegions`) keep their regions, whose control is
lowered as a clause's.  Whatever shape `s` has, the one case lowering assumes
(`CasesInputUnder`) is decided here. -/
def Stage.cases {P : Module.Raw env α → Prop} (s : Stage env α P) :
    Except Pipeline.Error (Stage env α (CasedUnder Core.keepsRegions)) := do
  let m := s.module.raw
  let refuse (function : Name) (reason : Pipeline.Reason) : Pipeline.Error := { function, reason }
  if h : CasesInputUnder Core.keepsRegions m then
    match casesUnder Core.keepsRegions
        (Core.Accessors.ofPolicy env (Core.Target.policy env)).caseOps s.module h with
    | .ok m' => return s.next m'.val m'.property
    | .error e@(.accessor owner block _) =>
      throw { function := owner, point := some ⟨block, 0⟩, reason := .cases e }
    | .error e => throw (refuse m.name (.cases e))
  else throw (refuse m.name .casesInput)

/-- `s` with its block parameters demoted to private cells that first hold the target's
placeholders (`Core.placeholders`, `Strata.Dyn.demoteUnder`), as the next stage, in the shape
`Padded`: whether `s` makes a reference from an address is decided first, and refused
(`Thread.Reason.forgedReference`), since a placeholder of a reference type is one.  A loop
invariant stays first in its block and reads a demoted parameter from its cell. -/
def Stage.demote (s : Stage env α (CasedUnder Core.keepsRegions)) :
    Except Pipeline.Error (Stage env α Padded) :=
  match hf : forged s.module.raw with
  | some e => .error (e.map .thread)
  | none =>
    match hd : demoteUnder Core.keepsRegions Core.placeholders s.module (demotable_cased s.shape) with
    | .ok m =>
      .ok (s.next m.val ⟨m.property, .inr ⟨s.module, _, m, by simp [Unforged, hf], hd, rfl⟩⟩)
    | .error failures =>
      .error { function := ((failures[0]?).map (·.1)).getD s.module.raw.name
               reason := .demote failures }

/-- An annotation of the chain: the source's, and, on a loop invariant of the source, which one
it is in the module given to the chain, the end of which finds each. -/
structure Sited (α : Type) where
  info : α
  site : Option Nat := none
  /-- Whether the instruction is a check `lower` put at a body's exit (`Lower.checkExits`), which
  threading writes out under the same annotation. -/
  exitCheck : Bool := false

/-- What an annotation prints, its attributes, is its `info`'s. -/
instance {α : Type} [HasAttrs α] : HasAttrs (Sited α) := ⟨(HasAttrs.attrs ·.info)⟩

section Sites

variable {e : Env Unit} [base ≼ e] {α : Type}

/-- `b` with each loop invariant of its own given the next site. -/
private def siteBlock (b : Block e (Sited α)) : StateM Nat (List (Block e (Sited α))) := do
  let instrs ← b.instrs.mapM fun i => match i with
    | .apply info d r typeArgs args succs regions =>
      if i.isLoopInvariant then do
        let site ← modifyGet fun k => (k, k + 1)
        return .apply { info with site } d r typeArgs args succs regions
      else return i
    | i => return i
  return [{ b with instrs }]

/-- `m` with each loop invariant of a body, at any depth, its site, numbered in order. -/
private def sited (m : Module.Raw e α) : Module.Raw e (Sited α) :=
  let m := m.map ({ info := · })
  let funcs : StateM Nat (Array (Func e (Sited α))) := m.funcs.mapM fun fn => do
    return { fn with blocks := ⟨← Block.traverseBlocksList siteBlock fn.blocks.toList⟩ }
  { m with funcs := (funcs.run' 0) }

end Sites

/-- The owners whose regions the regions pass keeps in a body: a loop invariant, specification,
and the `base.old` that only one may apply there (`Func.WF`), which the lowering refuses as its
own (`Lower.Reason.oldInInvariant`); and the owners `tbl` lowers itself (`Lower.Table.retains`). -/
def Pipeline.retained {src tgt : Env Unit} (tbl : Table src tgt) (name : Name) : Bool :=
  name == bn "loopInvariant" || name == bn "old" || tbl.retains name

/-- The stages one run of the chain produced: the source module, whose only regions are its loop
invariants' and those of the owners the table lowers itself; the lowered module, with no
instruction successors, each loop invariant of a block it left without back edges the check it
still is (`Stage.unlooped`), which runs as the source does unless an approximating fragment went
in or such a check; the same with its loop heads' items as loop invariants, each annotation saying
who states the invariant it annotates, monitored if it has any (`Stage.monitored`); the module
with its cases lowered, in plain control with bare branches; the module with its block parameters
demoted to private cells; and the module threaded, the conversion's input, with the functions of
its facts. -/
structure Pipeline.Stages (src tgt : Env Unit) [base ≼ src] [base ≼ tgt] [Core.Vocab.env ≼ tgt]
    [Core.Target tgt] (α : Type) where
  /-- The owners whose regions the regions pass keeps (`Pipeline.retained`). -/
  retained : Name → Bool
  regions : Stage src (Sited α) (RegionsRetained retained)
  lowered : Stage tgt (Sited α) NoSuccessors
  promoted : Stage tgt (Core.Supplied (Sited α)) NoSuccessors
  cased : Stage tgt (Core.Supplied (Sited α)) (CasedUnder Core.keepsRegions)
  demoted : Stage tgt (Core.Supplied (Sited α)) Padded
  threaded : Threading tgt (Core.Supplied (Sited α))

/-- Whether the block `l` of the function `f` of `m` is a loop head of it, the target of a back
edge (`Body.backEdges`). -/
private def loopHeads {e : Env Unit} [base ≼ e] {β : Type} (m : Module.Raw e β) :
    Name → Label → Bool :=
  let heads : Std.HashMap Name (Std.HashSet Label) := m.funcs.foldl (init := {}) fun hs fn =>
    hs.insert fn.name (.ofList ((Body.backEdges fn.blocks.toList).map (·.2)))
  fun f l => (heads[f]?).any (·.contains l)

/-- The checked module `m`, whose only regions are its loop invariants' and those of the owners
`tbl` lowers itself, lowered by `tbl`, its loop heads' items made loop invariants, its cases lowered, its block
parameters demoted and its heap threaded, each function of `entries` an entry that assumes the
representation invariant of what it is given; each stage rechecked; or the first refusal. -/
def Pipeline.run {src tgt : Env Unit} [base ≼ src] [base ≼ tgt] [Core.Vocab.env ≼ tgt]
    [Core.Target tgt] {α : Type} (tbl : Table src tgt)
    (m : Module src α) (entries : Name → Bool := fun _ => false) :
    Except Pipeline.Error (Pipeline.Stages src tgt α) := do
  let raw := sited m.raw
  -- Annotations do not change whether a module is well formed.
  let sitedModule ← raw.check.mapError fun names => { function := m.raw.name, reason := .regions (.illFormed names) }
  let regions ← (Strata.Dyn.regions (Stage.of sitedModule) (Pipeline.retained tbl)).mapError
    (·.map .regions)
  let lowered ← (lower tbl regions (mark := ({ · with exitCheck := true }))).mapError (·.map .lower)
  let lowered ← (lowered.unlooped (loopHeads regions.module.raw)).mapError (·.map .invariants)
  let promoted ← lowered.invariants.mapError (·.map .invariants)
  let cased ← promoted.cases
  let demoted ← cased.demote
  let threaded ← (demoted.thread entries).mapError (·.map .thread)
  return { retained := Pipeline.retained tbl, regions, lowered, promoted, cased, demoted,
           threaded }

/-- What the program lacks of a copy of a source's loop invariant: an invariant's catalog entry
as the source's (`entry`); the row of the table that places the copy at its site, as the source's
invariant or as a command (`row`); or a role of that row that asserts a property (`role`). -/
inductive Pipeline.Lacking where
  | entry | row | role

/-- Why the chain to a Core program refuses a module: the chain's reason, the conversion's, that
the statements table of the program it returns does not describe the program (`Lower.Audit.check`)
or that its catalog does not name what the program and the table do (`Lower.Audit.checkCatalog`),
or that the program does not hold the source's loop invariants as the lowered module does
(`sourceKept`): a copy the lowering kept, the invariant `label` of `procedure`, an invariant of its
block or the check it still is where its block is entered (`check`), is not held as the source's,
the program lacking what `lacking` says, a pass dropping or relabelling it; or the catalog or a row
holds as the source's one that is no such copy. -/
inductive Pipeline.ToCoreError where
  | chain (error : Pipeline.Error)
  | convert (error : Convert.Error)
  | table (mismatch : Audit.Mismatch)
  | sourceDropped (procedure label : String) (check : Bool) (lacking : Pipeline.Lacking)
  | sourceUnexpected (procedure label : String)

instance : ToString Pipeline.ToCoreError where
  toString
    | .chain e => toString e
    | .convert e => s!"convert: {e}"
    | .table m => s!"table: {m}"
    | .sourceDropped p l _ .entry =>
      s!"{p}: the source's loop invariant {l} is not in the program's catalog as the source's"
    | .sourceDropped p l false .row =>
      s!"{p}: no row of the statements table places the source's loop invariant {l} at its site as the source's"
    | .sourceDropped p l true .row =>
      s!"{p}: no row of the statements table places the check of the source's loop invariant {l} at its site"
    | .sourceDropped p l _ .role =>
      s!"{p}: the row of the source's loop invariant {l} at its site does not assert a property"
    | .sourceUnexpected p l => s!"{p}: the catalog holds {l} as the source's, which the source does not state"

/-- A copy of a source's loop invariant that a module of the chain holds: its procedure, its label
in the program to come (`Convert.resultLabel`, its result's), its site (`Sited`), and whether it is
an invariant of its block, which the program's catalog holds, rather than the check it still is
where a block that lost its back edges is entered (`Stage.unlooped`), an assertion of the
program. -/
private structure SourceCopy where
  procedure : String
  label : String
  site : Nat
  invariant : Bool

/-- Each loop invariant of the source in `m`, a module of the chain that keeps the source's
invariants it holds in its functions' blocks, or the checks they still are (`SourceCopy`). -/
private def sourceCopies {e : Env Unit} [base ≼ e] {α : Type} (m : Module.Raw e (Sited α)) :
    Array SourceCopy :=
  m.funcs.flatMap fun fn => fn.blocks.flatMap fun b => b.instrs.filterMap fun i =>
    i.info.site.map fun site =>
      { procedure := Convert.procedureName fn.name
        label := (Convert.resultLabel fn i.result.id (.asserts .property)).getD ""
        site, invariant := i.isLoopInvariant }

/-- Whether the program `c` holds the source's loop invariants as the lowered module does, or the
first way it does not (`Pipeline.ToCoreError`).  Its claims of the source are its catalog's
invariants the source states (`Converted.invariants`), each with the row that places it, and the
assertions with a site, which only a copy's carry: the head's leading assertion of an invariant,
or the property a block that lost its back edges asserts (`Stage.unlooped`).  Each copy the
lowered module keeps (`kept`), by procedure, label and site (a label is unique within a
procedure), is held as what it is: an invariant by its catalog entry and its row as the source's,
asserting a property; a check by its assertion's row; else what is first lacking is said
(`Pipeline.Lacking`).  And each claim is of a copy: no catalog
entry or row of the source's but an invariant's, and no assertion with a site but a copy's, at
its site.  Every site the
source numbers (`Sited`) is in a top-level block of a body, since a body keeps only regions that
hold no loop invariant (`Pipeline.retained`, `Func.LoopInvariantsWF`); the lowered module holds
what the regions stage does but what a gap cut off, which no run reaches.  The one check where
the chain meets the conversion, so that no pass between drops, assumes or relabels a claim of the
source's, and no table states one the source does not. -/
private def sourceKept {α : Type} (kept : Array SourceCopy) (c : Converted (Sited α)) :
    Except Pipeline.ToCoreError Unit := do
  let claims := c.statements.filter fun st => match st.place with
    | .invariant .source => true
    | .command => st.role == .asserts .property && st.origin.site.isSome
    | _ => false
  if let some st := claims.find? (·.origin.site.isNone) then
    throw (.sourceUnexpected st.procedure st.label)
  let catalog := c.invariants.filter (·.supplier == .source)
  let cataloged : Std.HashSet (String × String) :=
    .ofArray (catalog.map fun i => (i.procedure, i.label))
  for k in kept do
    let dropped := Pipeline.ToCoreError.sourceDropped k.procedure k.label (!k.invariant)
    unless !k.invariant || cataloged.contains (k.procedure, k.label) do throw (dropped .entry)
    let place : Convert.Place := if k.invariant then .invariant .source else .command
    let rows := c.statements.filter fun st => st.place == place && st.procedure == k.procedure &&
      st.label == k.label && st.origin.site == some k.site
    if rows.isEmpty then throw (dropped .row)
    unless rows.any (·.role == .asserts .property) do throw (dropped .role)
  let invariants : Std.HashSet (String × String) :=
    .ofArray ((kept.filter (·.invariant)).map fun k => (k.procedure, k.label))
  if let some i := catalog.find? fun i => !invariants.contains (i.procedure, i.label) then
    throw (.sourceUnexpected i.procedure i.label)
  let sites : Std.HashSet (String × String × Nat × Bool) :=
    .ofArray (kept.map fun k => (k.procedure, k.label, k.site, k.invariant))
  if let some st := claims.find? fun st => match st.origin.site, st.place with
      | some k, .invariant _ => !sites.contains (st.procedure, st.label, k, true)
      | some k, _ => !sites.contains (st.procedure, st.label, k, true) &&
        !sites.contains (st.procedure, st.label, k, false)
      | none, _ => true then
    throw (.sourceUnexpected st.procedure st.label)

/-- The threaded stage of `t` as a Core program (`Lower.toCoreSupplied`), each loop invariant
stated by whom its annotation says, the functions of the facts threading made offered as
definable.  This module's own: only `Pipeline.toCore`, which made `t` itself, reaches it. -/
private def Threading.toCore {tgt : Env Unit} [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    {α : Type} (t : Threading tgt (Core.Supplied α)) (onlyUsedTypes : Bool := false) :
    Except Convert.Error (Converted α) :=
  Lower.toCoreSupplied t.boundary onlyUsedTypes (definable := t.facts.contains)

/-- The table `rows` of a program with each check's record of the gaps its proof may depend on
(`Convert.Statement.gapsBefore`), each by its own check, a row that asserts under the kind
unmodelled, over the calls `edges` lists, each a caller with functions it calls: a check of a
procedure records those of the procedure and of each procedure it calls, directly or not
(`closeOver`); a precondition, which each caller asserts at its call, those of each caller's; and
a gap's own check the others.  By procedure, not by path, so it may record more than a path
passes. -/
private def recordGaps {β : Type} (edges : Array (Name × List Name))
    (rows : Array (Convert.Statement β)) : Array (Convert.Statement β) :=
  let union (xs ys : Array String) : Array String :=
    ys.foldl (fun xs y => if xs.contains y then xs else xs.push y) xs
  let own : Std.HashMap String (Array String) := rows.foldl (init := {}) fun s st =>
    if st.role matches .asserts .unmodelled then
      s.insert st.procedure ((s.getD st.procedure #[]).push st.label)
    else s
  let closed : Std.HashMap String (Array String) :=
    (closeOver edges (edges.foldl (init := {}) fun s (f, _) =>
      s.insert f (own.getD (Convert.procedureName f) #[]))).fold (init := {})
      fun s f gaps => s.insert (Convert.procedureName f) gaps
  let atCalls : Std.HashMap String (Array String) := edges.foldl (init := {}) fun s (f, gs) =>
    let gaps := closed.getD (Convert.procedureName f) #[]
    gs.foldl (init := s) fun s g =>
      let p := Convert.procedureName g
      s.insert p (union (s.getD p #[]) gaps)
  rows.map fun st =>
    if st.role matches .asserts _ then
      let gaps := if st.place == .precondition then atCalls.getD st.procedure #[]
        else closed.getD st.procedure #[]
      { st with gapsBefore := gaps.filter (· != st.label) }
    else st

/-- `m` through the chain (`Pipeline.run`) and into a Core program (`Threading.toCore`),
with the stages, the statements table of the program returned checked against it
(`Lower.Audit.check`) and its catalog against both (`Lower.Audit.checkCatalog`), each
statement's origin with its site and whether it is an exit's check (`Sited`); or the first
refusal, that the table does not describe the program, that the catalog does not name what they
do, and that the program does not hold one of the source's loop invariants included
(`sourceKept`).  Each check records in the table returned the gaps its proof may depend on,
over the calls of the source, of the module converted, and of the code a pass removed
(`Stage.removed`; `recordGaps`).  Never specialised where it is called, since its callers do not
see the conversion it calls. -/
@[nospecialize] def Pipeline.toCoreSited {src tgt : Env Unit} [base ≼ src] [base ≼ tgt]
    [Core.Vocab.env ≼ tgt] [Core.Target tgt] {α : Type} (tbl : Table src tgt)
    (m : Module src α) (entries : Name → Bool := fun _ => false) (onlyUsedTypes : Bool := false) :
    Except Pipeline.ToCoreError (Pipeline.Stages src tgt α × Converted (Sited α)) := do
  let stages ← (Pipeline.run tbl m entries).mapError .chain
  let converted ← (stages.threaded.toCore onlyUsedTypes).mapError .convert
  (Audit.check converted.program converted.statements).mapError .table
  (Audit.checkCatalog converted.program converted.statements converted.invariants).mapError .table
  sourceKept (sourceCopies stages.lowered.module.raw) converted
  -- A call a pass removed, as of a block only a gap reached, still counts: the gap is on its
  -- caller's path to it in the source.
  return (stages, { converted with
    statements := recordGaps (callEdges m.raw ++ callEdges stages.threaded.stage.module.raw ++
      stages.threaded.stage.removed) converted.statements })

/-- `Pipeline.toCoreSited`, each statement's origin the source's annotation alone. -/
def Pipeline.toCore {src tgt : Env Unit} [base ≼ src] [base ≼ tgt] [Core.Vocab.env ≼ tgt]
    [Core.Target tgt] {α : Type} (tbl : Table src tgt)
    (m : Module src α) (entries : Name → Bool := fun _ => false) (onlyUsedTypes : Bool := false) :
    Except Pipeline.ToCoreError (Pipeline.Stages src tgt α × Converted α) := do
  let (stages, converted) ← Pipeline.toCoreSited tbl m entries onlyUsedTypes
  return (stages, converted.mapOrigin (·.info))

end Lower

end

end Strata.Dyn
