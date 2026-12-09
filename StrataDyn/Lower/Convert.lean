/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Check
public import StrataDyn.Lower.Pivot.Program
public import StrataDyn.Core.Admit
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Conversion of the demoted stage into a Core program

`Lower.emitWith` folds a module at the boundary of the Dyn side (`Boundary`: `Demoted`, and
every type of its environment declared by the type adapter, `StrataDyn/Core/Types.lean`) into a
`Core.Program` of CFG procedures, one to one, through the graph pivot (`Pivot.program`,
`StrataDyn/Lower/Pivot.lean`); `Lower.toCoreWith` type checks that program with Core's own checker
and returns what the checker returns:

* The program starts with the adapter's declarations (`CoreTypes.compile` under
  `representation`), after the opaque `closureType` that stands for `base.Fn`: every one of
  them, or, when asked (`onlyUsedTypes`), only those the procedures use (`usedDeclarations`).
* One procedure per function, its name `procedureName`: the function's parameters as inputs,
  one output `outputName` of the return type, and a CFG body with one block per block of the
  function, labelled by `blockLabel`, its procedure's name first, so no two procedures share
  a label, nor the checks Core's loop cut names after one.  A function without blocks, an extern function, is a
  procedure without a body.
* A function the caller offers as definable, and that qualifies, is not a procedure but a Core
  function with a definition, without preconditions, and a call of it an application after the
  assertions of its domain (`Convert/Definable.lean`).
* The function's contract as the procedure's `spec` (`Convert/Reading.lean`, "Contracts"): each
  `requires` clause a precondition and each `ensures` clause a postcondition, `free` if the
  clause is, each one Core expression made of two, where the clause is defined and its value,
  over the state where the clause reads it.  Its `writes` frame is stated after each call before the
  conversion, by the threading of the heap.
* One command, or a short sequence, per instruction, the result named by `valueName`, unless
  its one use reads it in place (the fold's operand map, `InPlace`):
  Core's operators for `core.*` arithmetic, Boolean and string operations (`core.div` and
  `core.mod` keep the vocabulary's total meaning, `0` and the dividend at a zero divisor, by a
  conditional around Core's partial `Int.Div`/`Int.Mod`); a constructor as the adapter's
  constructor function; a tester (named by `Core.Policy.testerName`) as the adapter's tester; a
  guarded selector as `assert` of the tester, of kind `fault`, then Core's unsafe destructor,
  which has no precondition of its own;
  an assertion of a kind (`Core.AssertKind`) as `assert` and an assumption under a
  justification (`Core.Justification`) as `assume`, each labelled as below ("Labels");
  `core.chooseInt`, `chooseBool`, `choose` and `core.initial` as a havoc of the result, a
  local declared without a value; a datatype's initial value (`Core.Policy.initialName`) as the
  constructor its rule returns; a cell's `refNew` as the
  `init` of a local of the cell's content type with the initial value, `refGet` and `refSet` as
  reads and assignments of that local; `const @f` with `base.callCode` as a `call` of the
  procedure `f` with the result as its `out` argument, followed, for an `f` without a body, by
  the marker of a model's call (`Role.marks`).  A literal `const` is inlined at its
  uses.  Core requires every local to be declared once, by an `init` not on a cycle and
  dominating its uses: a value defined in the entry block is declared where it is defined, and
  a value defined elsewhere is *declared ahead*, at the top of the entry block without a value,
  and assigned where it is defined.  It needs no value: its definition dominates its uses
  (`Func.WF`), so on every path it is assigned before it is read, and a value that a
  placeholder gave it would be one more fact of every verification condition.  A `base.Unit`
  result of a command (`assert`, `assume`, `refSet`) is declared only when it is used.
* `jump` as `goto` (Core's deterministic CFG has `goto` as the diagonal `condGoto`), `branch`
  as `condGoto`, `unreachable` as `assert false` of kind `fault` then `finish`, and `ret v` as `out := v`,
  then an `assert` of each checked `ensures` clause, the postcondition's own expression (`exitLabel`),
  then `finish`: Core's semantics raises no event where a body finishes, so the postcondition is so an
  event of the body's run at each exit, and stays in the `spec` for callers.
* A loop invariant (`base.loopInvariant`, which leads its block) of a loop's head is an
  invariant of the head's block, one `@[loopInvariant = (e)]` item each, in order, and the same
  item as a leading assertion of the block, its region read as a checked clause over the state the
  head is entered in (`headItems`).  A source's invariant is checked under no antecedent; a
  generated one holds where the gaps before it do, and a gap that needs a domain is two, that
  domain first; an assumption in the region is a guard, part of that domain, so a visit where
  one fails violates the invariant.  So at a visit of the head the items of an invariant all hold
  exactly where the invariant does not fail there.  Who states one is its annotation's
  (`Core.Supplied`, `Lower.toCoreSupplied`), passed to the conversion's one entry
  (`Lower.toCoreWith`) under the chain's seal on the stage (`Lower.Sealed`); `Lower.toCore` reads
  each as the source's.  A
  verifier that cuts the loop checks each where the loop is entered and at the end of every
  iteration and assumes it at the head.
* A function without a body is an abstract procedure (`Body.abstract`), known only through its
  contract, and every other a procedure with a CFG body that is opaque: its callers, too, know it
  only through its contract, as the encoding of a call means, and a counterexample through that
  contract is one.  Only the run executes the body of a callee (`Exec.instrumented`).
* The state variables of the policy, each a parameter of the procedures whose
  functions use it (`Convert/Names.lean`, "The state").

Names: `valueName`, `labelName` and `procedureName` are `Name.escaped`, injective
(`valueName_inj`, `labelName_inj`, `procedureName_inj`); `outputName` is not the image of any
name (`outputName_ne_valueName`), so the output never shadows a value; and a state variable's
local is its name after a prefix no value's name and not the output has
(`stateVarLocal_inj`, `stateVarLocal_ne_valueName`, `stateVarLocal_ne_outputName`).

Labels: Core's commands have a free label and no place for a kind or a justification, so the
label carries it, after its procedure's name and `!` (`inProcedure`): the kind's or the
justification's word, then the *site* (`assertLabel`, `assumeLabel`), as in `.toy.f!fault.fact#0`,
`.toy.f!property.checked#0` or `.toy.f!fact.u#3`; the examples below omit the procedure's part.
No escaped name has a bare `!`, so labels are unique across the program
(`inProcedure_inj`).  The
site of an instruction's statement is its result's `valueName`, which is empty or starts with
`.` or `#`; that of a block's `unreachable` is `^` and the block's `labelName`
(`terminatorSite`), as in `fault^.dead.b#4`; a clause's starts with `@`.  A clause of a contract has the word of what it is
where it is not established: `property` for a `requires` clause of a function without a
body, `fault` for one of a function with a body, its premise, and `specification` for a
`free ensures` clause, which is assumed (a checked `ensures` clause is a `property`); its
site is `@requires` or `@ensures` and its position (`clauseSite`), and its message, if it has
one, follows, as in `property@ensures.0: the result is a quarter`.  A `requires` label names its
procedure between two `$` before its site, as in `property$.toy.half$@requires.0: n is even`,
since a call raises the callee's label in the caller's run; no escaped name has a bare `$`.  The
assertion of a checked `ensures` clause at an exit has the clause's site, then the exit's, as in
`property@ensures.0^.up#0`; a loop head's item, its invariant instruction's.  A word is letters
only, so it ends where the site starts, and the sorts of site differ in their first character: the
label within its procedure determines the word and the site.  Each is a public map of the site (`pointLabel`,
`requiresLabel`, `exitLabel`; `Convert/Names.lean`, "Labels, as maps of the source site"): a
procedure's own sites
have distinct labels, and so do the clauses its calls raise, but every call of one clause raises
that clause's one label, distinguished, if at all, by the call's metadata.  The obligations the contract semantics can end in that have no
Core form need no label: a frame failing (no function with a body has a `writes` frame,
`framedBody`, and an extern's is read only in its one form), a cell outside its allocation (every
cell is the function's private local, `PrivateCells`), a call of no function of the module (every
callee is a code constant of the module, since a code pointer is no value, `handleValue`).  The statements table finds the
assertions of a kind.

`Lower.toCoreWith` is the entry, `Lower.toCore` and `Lower.toCoreSupplied` its instances: it
decides the boundary, then converts (`Lower.emitWith`, which emits, under the same seal), then
checks.  What it refuses it
refuses with a reason (`Reason`), located at a function and, where there is one, a point of it
(`Error`): beyond the boundary (which takes a `writes` frame only in the one form it reads,
`Lower.framed`), an operation with no Core form, a code pointer or a cell used as a value, a
parameter, a result or a state variable, or any value a function holds (a choice, an initial
value, a local of its body or of a region, but a code constant called and a cell made), of a type
that holds a cell or a code pointer (`holdsHandleIn`), a quantifier's body that calls a function
(the contract semantics reads it as a region, which makes no call), a branch arm that leaves the function, a `float` literal, a string
literal SMT-LIB's strings cannot hold, wherever it is (`Convert.unheldString?`), a module with
ghosts, a cycle of calls unless the stage declares that the module's functions count their depth
(`Convert.recursion?`, `Lower.Stage.countingDepth`), a loop invariant in a block that is the
entry or no loop's head, or one whose
region needs a condition of another kind than a fault's to be defined; and of a contract, a clause that applies what is not
an expression, the state at the call asked outside an `ensures` clause or read at the call's
result, which that state does not have, a `requires` clause Core would assume where the
lowering does not model it (`Convert/Reading.lean`, "Contracts").
`Reason.internal` is what a module at the boundary, checked against its environment, is meant
never to have, such as an edge into the entry block, which would lie on a cycle, where Core
forbids `init`.  The result is type checked by Core's own checker,
`Core.Program.typeCheck`, from Core's context, the program declaring its types itself, and
returned exactly as Core's checker returned it.  The policy is the target's (`Core.Target`),
never an argument.

**Statements.**  Beside the program, the conversion returns every statement it put in, where it
emits each (`Converted.statements`, `Statement`): each assertion and assumption, a command, a
clause of a specification or a loop head's invariant, with its procedure, its label, what it
does (`Role`: asserts under a kind, assumes under a justification) and the annotation of what it
came from; and each downcast a
function with a definition takes as known on the rest of its path, and the receipt of each that a
clause, a quantifier's body or an invariant guards (`Role.receipt`), neither a command
(`Place.pathCondition`).
`Place` says where the program asserts each and where it assumes it, so what it trusts is read
off the table (`Statement`), never off a label's text.  The table's commands and clauses are the
program's, label for label.

**State variables** (`Lower.StateUse`, what the threading of the heap leaves of it
and the globals) are Core locals too, but a procedure takes only those it uses: one its
function reads, itself or through its calls, is an input, and one it writes is `inout`; a call
passes the callee's.  A read is the local and a write an assignment.  The maps and sequences
they hold are Core's: `core.mapSelect`, `mapUpdate` and a constant map are `select`, `update`
and `mapConst`, and the sequence operations are `Sequence.empty`, `length`, Strata's total
`select!` and `update!`, and `build`, the index of a read or a write asserted in range under the
kind fault.
Nothing here knows of an object type, a field or the allocation counter.

Not here: a theorem relating a Dyn module's runs to its Core program's; the tests run both
sides on the same inputs and compare.
-/

namespace Strata.Dyn

public section

namespace Convert

open Lambda

/-- **The first string literal of `m`, at any depth, that Core holds no value of**, and where it
is: SMT-LIB's strings hold no code point at or above U+30000.  The conversion refuses it there,
used or not, since the contract semantics gives such a literal no value. -/
@[expose] def unheldString? {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) :
    Option Lower.Site :=
  m.funcs.toList.findSome? fun fn => fn.allBlocks.findSome? fun b =>
    b.instrs.toList.zipIdx.findSome? fun
      | (.const _ _ (.str s), k) =>
        if (SmtStr.ofString? s).isSome then none
        else some { function := fn.name, point := some ⟨b.label, k⟩ }
      | _ => none

/-- The functions `fn` calls: the code constant each of its `base.callCode`s applies, at any
depth.  A code constant held but not called is no call.  The conversion refuses it elsewhere
in a contract's, a loop invariant's or a binder's region (`codeInContract`, `codeInBinder`) and in
a body where it is read as a value (`codeAsValue`); in a body it converts where it is not read. -/
def calls {env : Env Unit} [base ≼ env] {α : Type} (fn : Func env α) : List Name :=
  let codes := codeConstants fn.allBlocks
  fn.allBlocks.flatMap fun b => b.instrs.toList.filterMap fun
    | .apply _ _ r _ args _ _ =>
      if r.name == Base.callCode.name then args[0]? >>= codes.get? else none
    | _ => none

/-- The calls of `m`'s functions as a graph: function `i` of `m` has an edge to each function
it calls, by its number. -/
def callGraph {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) :
    Array (Array Nat) :=
  let pos : Std.HashMap Name Nat := m.funcs.zipIdx.foldl (init := {}) fun p (fn, i) =>
    if p.contains fn.name then p else p.insert fn.name i
  m.funcs.map fun fn => ((calls fn).filterMap pos.get?).toArray

/-- Why `m`'s functions may recurse, given what a search of its call graph `g` found, if they
may: a cycle, at its first function, its functions each called by the one before and the first
by the last; or no cycle, at the module, where the search's order fails its check
(`Body.isReverseTopological`), since only an order that passes shows that there is none. -/
def recursionGiven? {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α)
    (g : Array (Array Nat)) : Body.CycleSearch → Option (Name × Reason)
  | .cycle c => match c.toList.filterMap fun i => m.funcs[i]?.map (·.name) with
    | fs@(f :: _) => some (f, .callCycle fs)
    | [] => some (m.name, .callOrder)
  | .order o => if Body.isReverseTopological g o then none else some (m.name, .callOrder)

/-- **Why `m`'s functions may recurse**, if they may: what a depth-first search of its call
graph from every function finds (`Body.findCycle`), checked (`recursionGiven?`). -/
def recursion? {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) :
    Option (Name × Reason) :=
  let g := callGraph m
  recursionGiven? m g (Body.findCycle g)

end Convert

/-- Whose word a stage's loop invariants are taken at: the source's, for any stage (`source`,
`Lower.toCore`), or each annotation's supplier, for a stage the chain made (`chain`,
`Lower.toCoreSupplied`), a case only a module that imports this one whole can name.  It is on the
stage, not on an annotation, because an annotation can be copied onto another invariant
(`Core.Supplied`'s constructor stops a caller minting one, not moving one).  A guard by name: a
caller that sets out to build the private case (`by constructor`) can. -/
inductive Lower.Sealed {env : Env Unit} [base ≼ env] :
    {α : Type} → Lower.Stage env α (DemotedUnder Core.keepsRegions) → (α → Core.Supplier) → Prop
  | source {α : Type} (s : Lower.Stage env α (DemotedUnder Core.keepsRegions)) :
      Sealed s fun _ => .source
  | private chain {α : Type} (s : Lower.Stage env (Core.Supplied α) (DemotedUnder Core.keepsRegions)) :
      Sealed s (·.supplier)

/-- **The stage `s` at the boundary** (`Convert.Boundary`), the target admitted (`Core.Ref.admit`),
or why it is not: a module with ghosts, a cycle of calls in a module the stage does not declare
to count their depth (`Stage.countingDepth`),
a string literal SMT-LIB's strings cannot hold, a contract or a frame the conversion does not read,
a type the adapter does not declare. -/
private def Lower.boundary {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    {α : Type} (s : Lower.Stage env α (DemotedUnder Core.keepsRegions)) :
    Except Convert.Error (Lower.Stage env α Convert.Boundary) := do
  let m := s.module.raw
  let error (function : Name) (reason : Convert.Reason) : Convert.Error := { function, reason }
  if let .error r := Core.Ref.admit env (Core.Target.policy env) then
    throw (error m.name (.target r))
  unless m.ghosts.isEmpty do throw (error m.name .ghosts)
  unless s.countsDepth do
    if let some (f, r) := Convert.recursion? m then throw (error f r)
  if let some site := Convert.unheldString? m then throw { toSite := site, reason := .stringLiteral }
  if hc : ContractsPlain m then
    if hf : Lower.FramesRead m then
      match h : CoreTypes.checkEnv env Convert.representation Convert.coreContext with
      | .ok _ =>
        pure (s.next s.module ⟨s.shape, hc, hf, by rw [Convert.Encodable, h]; rfl⟩
          (keepsDepth := true))
      | .error e => throw (error m.name (.adapter e))
    else throw (error (((m.funcs.find? fun fn => !decide (Lower.FrameRead fn)).map (·.name)).getD m.name) .contractShape)
  else match m.funcs.find? (!decide ·.ContractPlain) with
    | some fn => throw (error fn.name (if fn.FramedExtern then .contractShape else .framedBody))
    | none => throw (error m.name .contractShape)

/-- **The program the conversion emits** for the stage `s`, with its tables: the boundary decided,
then the module through the graph pivot (`Pivot.program`), each loop invariant stated by whom
`supplier` says of its annotation, a supplier other than the source's taken only with the chain's
seal (`sealed`, `Lower.Sealed`), which the conversion does not read.  The conversion's result is
this program, which Core's checker must return unchanged (`Lower.toCoreWith`, `Convert.check`). -/
def Lower.emitWith {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    {α : Type} (s : Lower.Stage env α (DemotedUnder Core.keepsRegions)) (onlyUsedTypes : Bool)
    (definable : Name → Bool) (origin : α → Imperative.MetaData Core.Expression)
    (supplier : α → Core.Supplier) (_sealed : Lower.Sealed s supplier) :
    Except Convert.Error (Converted α) := do
  Pivot.program { stage := ← Lower.boundary s, onlyUsedTypes, definable, origin, supplier }

/-- The stage `s` as a Core program, each loop invariant stated by whom `supplier` says of its
annotation: the conversion's one entry, which `Lower.toCore` and `Lower.toCoreSupplied` are
instances of, so that what is said of it is said of what runs: the program it emits
(`Lower.emitWith`), type checked by Core's own checker and returned exactly as the checker returned
it.  Who states an invariant decides how it is checked (`Core.Supplier`), so a supplier other than
the source's is taken only with the chain's seal (`sealed`, `Lower.Sealed`). -/
def Lower.toCoreWith {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    {α : Type} (s : Lower.Stage env α (DemotedUnder Core.keepsRegions)) (onlyUsedTypes : Bool)
    (definable : Name → Bool) (origin : α → Imperative.MetaData Core.Expression)
    (supplier : α → Core.Supplier) (sealed : Lower.Sealed s supplier) :
    Except Convert.Error (Converted α) := do
  Convert.check s.module.raw.name (← Lower.emitWith s onlyUsedTypes definable origin supplier sealed)

/-- The stage `s` as a Core program: its boundary decided (`Convert.Boundary`, the logical
binders of the vocabulary and the loop invariants keeping their regions), then converted and
type checked by Core's own checker; or why not.  The policy is the one the environment was
generated under (`Core.Target`): it names the testers, the selectors and the state variables.
With `onlyUsedTypes` the program declares only the types its procedures use, not every type of
the environment.  The functions of the module whose names `definable` holds of are Core
functions with definitions and not procedures if they qualify (`Convert.unfoldable`).  `origin`
gives what a part of a procedure becomes its metadata, from the part's annotation: a command and
a transfer, the instruction's or the terminator's; a local declared ahead of the entry block,
that of the instruction that defines it; a clause, its region's entry block's; an invariant of a
loop head's block, in the catalog of invariants (`Converted.invariants`), its
`base.loopInvariant`'s.  Every loop invariant is the source's, a property: a module that did not
come through the chain states no other (`Lower.toCoreSupplied`). -/
def Lower.toCore {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    {α : Type} (s : Lower.Stage env α (DemotedUnder Core.keepsRegions))
    (onlyUsedTypes : Bool := false) (definable : Name → Bool := fun _ => false)
    (origin : α → Imperative.MetaData Core.Expression := fun _ => .empty) :
    Except Convert.Error (Converted α) :=
  Lower.toCoreWith s onlyUsedTypes definable origin (fun _ => .source) (.source s)

/-- `Lower.toCore` of a stage of the chain, whose annotations say who states each loop invariant
(`Core.Supplied`), the statements' origins the annotations' own: `Lower.toCoreWith` at each
annotation's supplier, under the chain's seal.  It is this module's own: only the end of the
chain, which makes every stage itself from the source's module, reaches it (`import all`). -/
private def Lower.toCoreSupplied {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    {α : Type} (s : Lower.Stage env (Core.Supplied α) (DemotedUnder Core.keepsRegions))
    (onlyUsedTypes : Bool := false) (definable : Name → Bool := fun _ => false)
    (origin : α → Imperative.MetaData Core.Expression := fun _ => .empty) :
    Except Convert.Error (Converted α) :=
  (Converted.mapOrigin (·.info)) <$>
    Lower.toCoreWith s onlyUsedTypes definable (origin ·.info) (·.supplier) (.chain s)

end

end Strata.Dyn
