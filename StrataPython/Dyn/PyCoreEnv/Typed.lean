/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.Rows
public import StrataDyn.WF
public import Std.Data.HashSet
public import StrataDyn.ContractRegion
public import Strata.DL.Util.SmtStr
import StrataDyn.Traverse
import StrataPython.Dyn.CompShape
import Std.Data.HashMap
import Lean.Util.SCC

set_option autoImplicit false

/-!
# Typed modules

A module over `PyCoreEnv` is *typed* when:

* each operation its bodies and clauses apply, at any depth of their regions, has a row that
  admits it there (`Admit`), or is `Base`'s: a `Py` operation without a row is outside the typed
  vocabulary, and most of them dispatch on their operands' classes; so a predicate that speaks
  of one state is applied only where that state exists, `pyc.isFresh`, of the state a call
  returns in, only in an `ensures` clause and not in its `base.old`, and `pyc.isInitialClass`,
  of the heap a function starts from, only in a `requires` clause, and an operation for
  contracts only, such as the list quantifier `pyc.listAll`, in no body;
* every `base.callCode` in a body calls a code constant, a function of the module, not a value,
  and a code constant is only ever such a callee: never another operand, a block's argument or a
  returned value;
* every string literal is one that Core's strings, SMT-LIB's, hold a value of (`heldString`):
  none has a code point at or above U+30000;
* each operand that an operation's row says names a class (`ClassArgs`: those of `pyc.typeIs`,
  `pyc.excMatch`, `pyc.newError`, `pyc.isInitialClass`) is a string constant naming a class the
  operation takes;
* every `py.popExcept` makes handled again a value that `py.pushExcInfo` or `py.pushPending`
  returned, every `py.pushExcInfo`, `py.completionRaise` and `base.error` takes an exception (one
  that `pyc.newError` made, or a parameter to which every edge passes one: an error edge's, an
  outcome's error, a raise completion's exception, or a jump's argument that is one), every
  `py.pushPending` a completion that a completion operation made, and every `base.Except` that a
  function or a region returns an outcome that `base.ok`, `base.error` or a call made; so the
  handled slot holds an exception or `None`, given that an extern function raises only
  exceptions;
* each function's comprehensions keep `CompShape`'s rules, read over the typed comprehensions
  (`compRole`): `pyc.listComp` and `pyc.dictComp` are comprehensions, `pyc.compFor` a later
  `for` clause and `pyc.compStore` an addition, beside `Py`'s own; so each element that reaches
  a comprehension's chain is added once.

A frame or a ghost may apply any of `Py`'s operations, as the specification language of a model,
but no predicate of one state.  So a consumer that matches on `Operation` still meets `Base`'s
operations, which have no row, and in frames and ghosts `Py`'s.

A typed module also says which of its functions are *helpers* (`PyCoreEnv.lean`): each a
function of the module with a body and no contract, not even an empty frame, since no entry
checks a helper's contract and its callers would assume it; reached by calls from a function
that is no helper, since a helper is library code, checked only where it is used; and on no
cycle of calls among helpers, so that inlining helpers ends.  The check has no notion of an
entry, so two premises on the module's entries are its producer's: no entry is among its helpers,
and a run starts only at an admitted entry, whose arguments have the entry's parameter types and
whose contract holds (`Admitted`, `StrataDyn/ContractSem/Allowed.lean` in the StrataDyn package).

`Checked.check` decides both, names every site, every function whose comprehensions break their
shape and every helper it refuses, and is the only way to make a `Checked` module: the
specialiser returns one, and the lowering to Core takes one.  It looks each operation up once, by
its name, finds each outermost `base.old` once, walks each comprehension's chain once and the
calls once, follows outcomes, completions and exceptions through each function's block
parameters once each (`flowValues`), and tests what it found in hash sets, so its cost is linear
in the module, beside sorting the helper names that name no function and looking an accumulator
up among those of the comprehensions around it.

It reads the blocks of each function and ghost as lists, each block with its place
(`funcBlocks`, `ghostBlocks`), so that what it decides of the sites is also a statement,
`TypedModule`, which a `Checked` module carries for proofs (`Checked.typed`): every operation
admitted where it is applied, every call of a body to a code constant, every class operand a
string naming a class its operation takes.  So every row a body applies admits it anywhere
(`TypedModule.body_admit`), and no body applies `pyc.isFresh` (`TypedModule.body_ne_isFresh`).
-/

namespace StrataPython.Dyn.PyCoreEnv

open Strata.Dyn

public section

/-- Why a typed module may not have a site. -/
inductive Refusal where
  /-- It applies `op`, which has no row and is not `Base`'s: no body or clause of a typed module
  applies it. -/
  | noRow (op : Name)
  /-- It applies `op` outside `scope`, where its row admits it only. -/
  | notAdmitted (op : Name) (scope : Scope)
  /-- It is a `base.callCode` whose callee is not a code constant. -/
  | indirectCall
  /-- It applies `op` to a class that is not a string constant. -/
  | classNotLiteral (op : Name)
  /-- It applies `op` to the class `cls`, which it does not take (`ClassArgs.classes`): a name
  that is none, or a class outside the operation's domain. -/
  | unsupportedClass (op : Name) (cls : String)
  /-- It is a `py.popExcept` whose operand is no value that `py.pushExcInfo` or `py.pushPending`
  returned: only those hold the exception handled before, or `None`. -/
  | popNotPushed
  /-- It applies `op`, `py.pushExcInfo`, `py.completionRaise` or `base.error`, to a value that may
  be no exception (`caughtValues`): a parameter that some edge passes another value. -/
  | notCaught (op : Name)
  /-- It is a `py.pushPending` of a value that no completion operation made (`completionValues`):
  only those carry an exception `py.completionRaise` checked. -/
  | pendingNotMade
  /-- From a body or a region whose result may be a `base.Except` (`outcomeLabels`), it returns a
  value that no `base.ok`, `base.error` or call made (`outcomeValues`): an outcome parameter, or a
  successor's own value.  Only those outcomes have an exception as their error, which a caller's
  handler may receive. -/
  | returnNotMade
  /-- It is a string literal that Core's strings, SMT-LIB's, hold no value of (`heldString`): one
  with a code point at or above U+30000. -/
  | unheldString
  /-- It uses a code constant other than as the callee of a `base.callCode`: as another operand,
  passed to a block or returned.  A code constant is only ever called. -/
  | codeNotCallee
deriving DecidableEq, Repr

/-- A site a typed module may not have: the function or ghost, the point of the instruction or
terminator, and why. -/
structure Site where
  func : Name
  point : Point
  why : Refusal
deriving DecidableEq

/-- Why a function may not be a helper. -/
inductive HelperRefusal where
  /-- No function of the module has its name. -/
  | notFunction
  /-- It is extern: it has no body. -/
  | extern
  /-- It has a contract, an empty frame included, which nothing would check. -/
  | contract
  /-- No function that is no helper reaches it by calls. -/
  | unreached
  /-- It reaches itself by calls among helpers. -/
  | recursive
deriving DecidableEq, Repr

/-- What `Checked.check` refuses: a site, a function whose comprehensions break `CompShape`'s
rules, with the first rule its check names, or a function as a helper. -/
inductive Refused where
  | site (s : Site)
  | shape (func : Name) (msg : String)
  | helper (name : Name) (why : HelperRefusal)
deriving DecidableEq

/-- What it refuses, as a diagnostic says it. -/
def Refused.text : Refused → String
  | .site s =>
    let what := match s.why with
      | .noRow op => s!"{t op} has no row: no typed body or clause applies it"
      | .notAdmitted op scope => s!"{t op} is admitted only {scope.text}"
      | .indirectCall => "base.callCode of a value that is not a code constant"
      | .classNotLiteral op => s!"{t op} names a class that is not a string constant"
      | .unsupportedClass op cls => s!"{t op} names the class \"{cls}\", which it does not take"
      | .popNotPushed => "py.popExcept of a value that neither py.pushExcInfo nor py.pushPending returned"
      | .notCaught op => s!"{t op} of a value that may be no exception"
      | .pendingNotMade => "py.pushPending of a value that no completion operation made"
      | .returnNotMade =>
        "returns what may be an outcome that no base.ok, base.error or call made"
      | .unheldString => "a string literal that Core's strings hold no value of"
      | .codeNotCallee => "a code constant used other than as the callee of a base.callCode"
    s!"{s.func.escaped}: {s.point.label.name.escaped}, at {s.point.count}: {what}"
  | .shape _ msg => s!"a comprehension's shape: {msg}"
  | .helper n why =>
    let what := match why with
      | .notFunction => "names no function of the module"
      | .extern => "is extern"
      | .contract => "has a contract"
      | .unreached => "is reached by calls from no function that is no helper"
      | .recursive => "reaches itself by calls among helpers"
    s!"{n.escaped}: a helper that {what}"
where t := Build.nameText

variable {α : Type}

/-- An application of an operation in a block: its point, the operation, and its operands. -/
structure Applied where
  point : Point
  op : Name
  args : Array ValId

/-- The applications of the block `b`: its instructions', in order, then its terminator's. -/
@[expose] def applications (b : Block PyCoreEnv.env α) : List Applied :=
  (b.instrs.toList.zipIdx.filterMap fun (i, k) => match i with
    | .apply _ _ r _ args _ _ => some ⟨⟨b.label, k⟩, r.name, args⟩
    | .const .. => none) ++
  match b.term with
  | .apply _ r _ args _ _ => [⟨⟨b.label, b.instrs.size⟩, r.name, args⟩]

/-- Why a typed module may not apply `op` at `place`, if it may not: its row does not admit it
there; or it has no row, is not `Base`'s, and the place is no frame or ghost. -/
@[expose] def opRefusal (place : Place) (op : Name) : Option Refusal :=
  match (Operation.ofName? op).map (·.row.admit) with
  | some Admit.anywhere => none
  | some (Admit.only scope) => if scope.holds place then none else some (.notAdmitted op scope)
  | none => if place != .spec && !Base.nameSet.contains op then some (.noRow op) else none

/-- The blocks of the region `r` at `place`, at any depth, each with its place: in an `ensures`
clause, a block inside a `base.old`, which only such a clause applies, is in `.old`. -/
@[expose] def placedBlocks (place : Place) (r : Region PyCoreEnv.env α) :
    List (Place × Block PyCoreEnv.env α) :=
  let old : Std.HashSet Label := if place == .ensures then
      .ofList ((Region.blocksList ((Region.oldRegionsList [] [r]).map (·.1))).map (·.label)) else {}
  (Region.blocksList [r]).map fun b => (if old.contains b.label then .old else place, b)

/-- The blocks of `f`'s contract, each where it is: its `requires` clauses', its `ensures`
clauses', then its frames'. -/
@[expose] def clauseBlocks (f : Func PyCoreEnv.env α) : List (Place × Block PyCoreEnv.env α) :=
  f.contract.requires.toList.flatMap (placedBlocks .requires ·.region)
    ++ f.contract.ensures.toList.flatMap (placedBlocks .ensures ·.region)
    ++ f.contract.frameRegions.flatMap (placedBlocks .spec)

/-- The blocks of `f`, each where it is: its contract's (`clauseBlocks`), then its body's. -/
@[expose] def funcBlocks (f : Func PyCoreEnv.env α) : List (Place × Block PyCoreEnv.env α) :=
  clauseBlocks f ++ placedBlocks .body ⟨f.blocks⟩

/-- The blocks of the ghost `g`'s initializer and invariant, in a frame's place. -/
@[expose] def ghostBlocks (g : Ghost PyCoreEnv.env α) : List (Place × Block PyCoreEnv.env α) :=
  g.regions.flatMap (placedBlocks .spec)

/-- The values the constants of `blocks` define that name a function, with the function. -/
@[expose] def codeConsts (blocks : List (Place × Block PyCoreEnv.env α)) : List (ValId × Name) :=
  blocks.flatMap fun (_, b) => b.instrs.toList.filterMap fun
    | .const _ r (.func g) => some (r.id, g)
    | _ => none

/-- The values of `blocks` that its code constants define (`codeConsts`), as a set. -/
@[expose] def codeSet (blocks : List (Place × Block PyCoreEnv.env α)) : Std.HashSet ValId :=
  .ofList ((codeConsts blocks).map (·.1))

/-- Whether Core's strings, SMT-LIB's, hold a value of the string `s`: no code point of it is at or
above U+30000. -/
@[expose] def heldString (s : String) : Bool := (Strata.SmtStr.ofString? s).isSome

/-- The string literals of the block `b`, each with its point. -/
@[expose] def stringsAt (b : Block PyCoreEnv.env α) : List (Point × String) :=
  b.instrs.toList.zipIdx.filterMap fun
    | (.const _ _ (.str t), k) => some (⟨b.label, k⟩, t)
    | _ => none

/-- The values the constants of `blocks` define that are strings, with the string. -/
@[expose] def stringConsts (blocks : List (Place × Block PyCoreEnv.env α)) : List (ValId × String) :=
  blocks.flatMap fun (_, b) => b.instrs.toList.filterMap fun
    | .const _ r (.str t) => some (r.id, t)
    | _ => none

/-- The values in `blocks` that `py.pushExcInfo` or `py.pushPending` returned: the exception handled
before each, or `None`, which a `py.popExcept` makes handled again. -/
@[expose] def pushResults (blocks : List (Place × Block PyCoreEnv.env α)) : List ValId :=
  blocks.flatMap fun (_, b) => b.instrs.toList.filterMap fun
    | .apply _ d r _ _ _ _ =>
      if r.name == Py.pushExcInfo.name || r.name == Py.pushPending.name then some d.id else none
    | .const .. => none

/-- A successor of an instruction or a terminator: the operation and its operands, the
successor's name, whether it passes values of its own after its target's arguments, and its
target. -/
structure Successor where
  op : Name
  args : Array ValId
  succ : String
  binds : Bool
  target : Target.Raw

/-- The edges out of an instruction or a terminator, one for each successor. -/
@[expose] def edgesOf : Instruction PyCoreEnv.env α ⊕ Terminator PyCoreEnv.env α → List Successor
  | .inl (.apply (isig := s) _ _ r _ args succs _) | .inr (.apply (isig := s) _ r _ args succs _) =>
    (s.succs.toList.zip succs.toList).map fun (p, t) => ⟨r.name, args, p.name, !p.type.isEmpty, t⟩
  | .inl (.const ..) => []

/-- The edges out of the block `b`, each with the position of its instruction or terminator. -/
@[expose] def blockEdges (b : Block PyCoreEnv.env α) : List (Nat × Successor) :=
  (b.instrs.toList.zipIdx.flatMap fun (i, k) => (edgesOf (.inl i)).map (k, ·))
    ++ (edgesOf (.inr b.term)).map (b.instrs.size, ·)

/-- The edges out of the blocks of `blocks`. -/
@[expose] def edges (blocks : List (Place × Block PyCoreEnv.env α)) : List Successor :=
  blocks.flatMap fun (_, b) => (blockEdges b).map (·.2)

/-- The values of `blocks` that hold what `made` holds: `made` itself, and each block parameter
that only edges reach, every one of which passes such a value there; an edge passes the
successor's own value after its target's arguments, which holds it where `holds` says so.  A
worklist: each parameter counts the edges into its block that do not yet pass it such a value,
and each value found lowers the counts of the parameters it is passed to, so the cost is linear
in the edges and their arguments. -/
@[expose] def flowValues (blocks : List (Place × Block PyCoreEnv.env α)) (made : List ValId)
    (holds : Successor → Bool) : List ValId := Id.run do
  let params : Std.HashMap Label (Array ValId) :=
    blocks.foldl (fun m (_, c) => m.insert c.label (c.params.map (·.id))) {}
  -- For each parameter an edge reaches, the edges that pass it no such value yet; for each value,
  -- the parameters an edge passes it to, once per edge.
  let mut pending : Std.HashMap ValId Nat := {}
  let mut feeds : Std.HashMap ValId (List ValId) := {}
  for e in edges blocks do
    for (x, i) in (params.getD e.target.label #[]).toList.zipIdx do
      if i == e.target.args.size && holds e then
        pending := pending.insert x (pending.getD x 0)
      else
        pending := pending.insert x (pending.getD x 0 + 1)
        if let some v := e.target.args[i]? then
          feeds := feeds.insert v (x :: feeds.getD v [])
  -- Each value of `made` once: a value seeded twice would lower its parameters' counts twice.
  let mut seen : Std.HashSet ValId := {}
  let mut found : Array ValId := #[]
  let mut todo : List ValId := []
  for v in made do
    unless seen.contains v do
      seen := seen.insert v
      found := found.push v
      todo := v :: todo
  for (x, n) in pending.toList do
    if n == 0 && !seen.contains x then
      seen := seen.insert x
      found := found.push x
      todo := x :: todo
  -- Each round takes a value from `todo`, which a value joins at most once, when it is found.
  for _ in [:found.size + pending.size + 1] do
    match todo with
    | [] => break
    | v :: rest =>
      todo := rest
      for x in feeds.getD v [] do
        let n := pending.getD x 1 - 1
        pending := pending.insert x n
        if n == 0 && !seen.contains x then
          seen := seen.insert x
          found := found.push x
          todo := x :: todo
  return found.toList

/-- The results of the operations `ops` in `blocks`. -/
@[expose] def resultsOf (ops : List Name) (blocks : List (Place × Block PyCoreEnv.env α)) :
    List ValId :=
  blocks.flatMap fun (_, b) => b.instrs.toList.filterMap fun
    | .apply _ d r _ _ _ _ => if ops.contains r.name then some d.id else none
    | .const .. => none

/-- The operations that make a `py.Completion`. -/
@[expose] def completionMakers : List Name :=
  [Py.Completion.completionNormal.name, Py.Completion.completionReturn.name,
    Py.Completion.completionRaise.name, Py.Completion.completionBreak.name,
    Py.Completion.completionContinue.name]

/-- The values of `blocks` that are completions one of `completionMakers` made, through block
parameters that only such values reach (`flowValues`). -/
@[expose] def completionValues (blocks : List (Place × Block PyCoreEnv.env α)) : List ValId :=
  flowValues blocks (resultsOf completionMakers blocks) fun _ => false

/-- The operations whose results are outcomes, `base.Except`s, that have an exception as their
error: `base.ok`; `base.error`, of an exception (`takesCaught`); and `base.callCode`, whose callee
returns only such outcomes (`returnNotMade`), or is extern. -/
@[expose] def outcomeMakers : List Name :=
  [Base.Except.ok.name, Base.Except.error.name, Base.callCode.name]

/-- The outcomes of `blocks` that one of `outcomeMakers` made, through block parameters that only
such values reach (`flowValues`). -/
@[expose] def outcomeValues (blocks : List (Place × Block PyCoreEnv.env α)) : List ValId :=
  flowValues blocks (resultsOf outcomeMakers blocks) fun _ => false

/-- The values of `blocks` declared with a type other than `base.Except`: block parameters,
results and constants. -/
@[expose] def plainValues (blocks : List (Place × Block PyCoreEnv.env α)) : List ValId :=
  blocks.flatMap fun (_, b) =>
    (b.params.toList.filter (!·.type.isExcept)).map (·.id) ++ b.instrs.toList.filterMap fun
      | .apply _ d _ _ _ _ _ | .const _ d _ => if d.type.isExcept then none else some d.id

/-- Whether a value of the type `t` may be an outcome: `t` applies `base.Except`, or is a type
variable, which may stand for one. -/
@[expose] def mayBeOutcome {scope : Array Kind} (t : TypeExpr PyCoreEnv.env scope) : Bool :=
  t.fold (fun _ _ => true) (fun n _ => n == bn "Except") (fun _ => false)

/-- The regions of an instruction or a terminator, each with whether its declared result may be
an outcome (`mayBeOutcome`). -/
@[expose] def regionsOf : Instruction PyCoreEnv.env α ⊕ Terminator PyCoreEnv.env α →
    List (Region PyCoreEnv.env α × Bool)
  | .inl (.apply (isig := s) _ _ _ _ _ _ rs) | .inr (.apply (isig := s) _ _ _ _ _ rs) =>
    (rs.toList.zip s.regions.toList).map fun (r, p) => (r, mayBeOutcome p.type.returnType)
  | .inl (.const ..) => []

/-- The labels of the blocks of the regions that the operations of `blocks` run, where the
region's declared result may be an outcome (`regionsOf`): only such a region's own blocks return
one. -/
@[expose] def outcomeRegionLabels (blocks : List (Place × Block PyCoreEnv.env α)) : List Label :=
  blocks.flatMap fun (_, b) => (b.instrs.toList.map Sum.inl ++ [Sum.inr b.term]).flatMap fun x =>
    (regionsOf x).flatMap fun (r : Region PyCoreEnv.env α × Bool) =>
      if r.2 then r.1.blocks.toList.map Block.label else []

/-- The labels of `f`'s blocks whose own body or region may return an outcome: its body's, when
its result may be one, and those of the regions of its operations whose result may be one
(`outcomeRegionLabels`).  A clause returns a `base.Bool`, and a frame a `base.Loc`. -/
@[expose] def outcomeLabels (f : Func PyCoreEnv.env α) : List Label :=
  (if mayBeOutcome f.retType then f.blocks.toList.map (·.label) else [])
    ++ outcomeRegionLabels (funcBlocks f)

/-- `outcomeLabels` of the ghost `g`: its initializer's, which gives its type, when that may be an
outcome, and those of its operations' regions; an invariant returns a `base.Bool`. -/
@[expose] def ghostOutcomeLabels (g : Ghost PyCoreEnv.env α) : List Label :=
  (if mayBeOutcome g.type then (g.init.map (·.blocks.toList.map (·.label))).getD [] else [])
    ++ outcomeRegionLabels (ghostBlocks g)

/-- Whether the edge `e` passes an exception after its target's arguments: an `err` successor
passes what its operation raised, or what a region it runs returned as its error; and
`base.Except.case`'s `error` successor, the error of an outcome in `outcomes`, and
`py.Completion.case`'s `completionRaise` successor, the exception of a raise completion in
`completions`. -/
@[expose] def Successor.passesExc (outcomes completions : Std.HashSet ValId) (e : Successor) :
    Bool :=
  e.succ == "err"
    || e.op == Base.Except.case.name && e.succ == "error" && e.args[0]?.any outcomes.contains
    || e.op == Py.Completion.case.name && e.succ == "completionRaise"
      && e.args[0]?.any completions.contains

/-- The values of `blocks` that are exceptions: what `pyc.newError` makes, and each parameter that
every edge reaching it passes an exception (`flowValues`): an `err` successor's, an outcome's error
(`outcomeValues`), a raise completion's exception (`completionValues`), or a jump's argument that
is one, as a `raise` that jumps to its handler passes. -/
@[expose] def caughtValues (blocks : List (Place × Block PyCoreEnv.env α)) : List ValId :=
  caughtFrom blocks (outcomeValues blocks) (completionValues blocks)
where
  /-- `caughtValues`, from the outcomes and completions of `blocks`, computed once. -/
  caughtFrom (blocks : List (Place × Block PyCoreEnv.env α)) (outcomes completions : List ValId) :
      List ValId :=
    flowValues blocks (resultsOf [newError.name] blocks)
      (Successor.passesExc (.ofList outcomes) (.ofList completions))

/-- Whether `op` takes an exception as its operand: `py.pushExcInfo`, `py.completionRaise`, and
`base.error`, whose error a handler may receive. -/
@[expose] def takesCaught (op : Name) : Bool :=
  op == Py.pushExcInfo.name || op == Py.Completion.completionRaise.name
    || op == Base.Except.error.name

/-- The operands of `a` that its operation's row says name a class, and the classes it takes. -/
@[expose] def classOperands (a : Applied) : Option (List ValId × Classes) :=
  ((Operation.ofName? a.op).bind (·.row.classArgs)).map fun c => (c.of a.args, c.classes)

/-- Of every application in `blocks` whose row says operands name a class: each such operand is
a string constant of `blocks` naming a class the operation takes. -/
@[expose] def ClassesNamed (blocks : List (Place × Block PyCoreEnv.env α)) : Prop :=
  ∀ pb ∈ blocks, ∀ a ∈ applications pb.2, ∀ xs cs, classOperands a = some (xs, cs) →
    ∀ x ∈ xs, ∃ s, (x, s) ∈ stringConsts blocks ∧ cs.takes s = true

/-- **What a typed module is**, for a proof (`Checked.typed`): every operation applied at any
depth of a function's body is admitted in a body, and of its contract's clauses and frames
where each is, `base.old`'s region in `.old`; every operation of a ghost is admitted in a frame;
every `base.callCode` of a body calls a code constant of its function, and a code constant is
only a callee; every string literal of a function is one Core's strings hold; every operand a row
says
names a class is a string constant naming a class the operation takes; and every `py.popExcept`
of a function makes handled again a value that `py.pushExcInfo` or `py.pushPending` returned there;
every `py.pushExcInfo`, `py.completionRaise` and `base.error` of a function takes an exception,
one that `pyc.newError` made or that every edge to it passes as one, from an error edge, an
outcome's error or a raise completion; every `py.pushPending` takes a completion a completion
operation made; and every value that the body of a function or one of its regions returns, where
its result may be a `base.Except` (`outcomeLabels`), is declared with a type other than
`base.Except` or is an outcome that `base.ok`, `base.error` or a call made, and none is a
successor's own, so that the error of each outcome it returns is an exception, given that an
extern function raises only exceptions.  `Checked.check` checks a
ghost's blocks alike; this statement does not say so.  So no contracts-only operation, such as
`pyc.listAll`, occurs in a body.  The comprehensions' shape and the helpers' conditions are
`Checked.check`'s, not stated here. -/
structure TypedModule (m : Module PyCoreEnv.env α) : Prop where
  bodies : ∀ f ∈ m.raw.funcs, ∀ b ∈ Block.withNestedList f.blocks.toList, ∀ a ∈ applications b,
    opRefusal .body a.op = none
  clauses : ∀ f ∈ m.raw.funcs, ∀ pb ∈ clauseBlocks f, ∀ a ∈ applications pb.2,
    opRefusal pb.1 a.op = none
  ghosts : ∀ g ∈ m.raw.ghosts, ∀ pb ∈ ghostBlocks g, ∀ a ∈ applications pb.2,
    opRefusal pb.1 a.op = none
  calls : ∀ f ∈ m.raw.funcs, ∀ b ∈ Block.withNestedList f.blocks.toList, ∀ a ∈ applications b,
    a.op = Base.callCode.name → ∃ x g, a.args[0]? = some x ∧ (x, g) ∈ codeConsts (funcBlocks f)
  classes : ∀ f ∈ m.raw.funcs, ClassesNamed (funcBlocks f)
  ghostClasses : ∀ g ∈ m.raw.ghosts, ClassesNamed (ghostBlocks g)
  pops : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ a ∈ applications pb.2,
    a.op = Py.popExcept.name → ∃ x, a.args[0]? = some x ∧ x ∈ pushResults (funcBlocks f)
  caught : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ a ∈ applications pb.2,
    takesCaught a.op = true → ∃ x, a.args[0]? = some x ∧ x ∈ caughtValues (funcBlocks f)
  pending : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ a ∈ applications pb.2,
    a.op = Py.pushPending.name → ∃ x, a.args[0]? = some x ∧ x ∈ completionValues (funcBlocks f)
  returns : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, pb.2.label ∈ outcomeLabels f →
    ∀ ke ∈ blockEdges pb.2, ke.2.target.label = Label.exit → ke.2.binds = false ∧
      ∀ x ∈ ke.2.target.args, x ∈ plainValues (funcBlocks f) ∨ x ∈ outcomeValues (funcBlocks f)
  strings : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ c ∈ stringsAt pb.2, heldString c.2 = true
  callees : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ a ∈ applications pb.2, ∀ x i,
    (x, i) ∈ a.args.toList.zipIdx → (codeSet (funcBlocks f)).contains x = true →
      a.op = Base.callCode.name ∧ i = 0
  codeKept : ∀ f ∈ m.raw.funcs, ∀ pb ∈ funcBlocks f, ∀ ke ∈ blockEdges pb.2,
    ∀ x ∈ ke.2.target.args, (codeSet (funcBlocks f)).contains x = false

/-- The map of `l`'s pairs, a later pair of a key over an earlier one. -/
private def mapOf {κ β : Type} [BEq κ] [Hashable κ] (l : List (κ × β)) : Std.HashMap κ β :=
  l.foldl (fun m (k, v) => m.insert k v) {}

/-- The sites of `blocks` of `func` whose operation is not admitted where it is. -/
private def opSites (func : Name) (blocks : List (Place × Block PyCoreEnv.env α)) : List Site :=
  blocks.flatMap fun (place, b) =>
    (applications b).filterMap fun a => (opRefusal place a.op).map (⟨func, a.point, ·⟩)

/-- The `base.callCode`s of the body among `blocks`, with their callee operands. -/
private def callsOf (blocks : List (Place × Block PyCoreEnv.env α)) : List (Point × Option ValId) :=
  blocks.flatMap fun (place, b) => if place != .body then [] else
    (applications b).filterMap fun a =>
      if a.op == Base.callCode.name then some (a.point, a.args[0]?) else none

/-- The applications in `blocks` with class operands: where, the operation, the operands and the
classes it takes. -/
private def classUses (blocks : List (Place × Block PyCoreEnv.env α)) :
    List (Point × Name × List ValId × Classes) :=
  blocks.flatMap fun (_, b) =>
    (applications b).filterMap fun a => (classOperands a).map fun (xs, cs) => (a.point, a.op, xs, cs)

/-- The refused sites of `blocks` of `func`: an operation not admitted where it is, a
`base.callCode` of the body whose callee is no code constant, a class operand that is no string
constant or names a class its operation does not take, a `py.popExcept` of a value that no
`py.pushExcInfo` or `py.pushPending` returned, a `py.pushExcInfo`, `py.completionRaise` or
`base.error` of a value that may be no exception, a `py.pushPending` of a completion no
completion operation made, and a return, from a block of `exits`, of what may be an outcome that
no `base.ok`, `base.error` or call made. -/
private def refusedSites (func : Name) (blocks : List (Place × Block PyCoreEnv.env α))
    (exits : List Label) : List Site :=
  let code := mapOf (codeConsts blocks)
  let strings := mapOf (stringConsts blocks)
  let pushed := mapOf ((pushResults blocks).map (·, ()))
  let outcomeList := outcomeValues blocks
  let completionList := completionValues blocks
  let caught := mapOf ((caughtValues.caughtFrom blocks outcomeList completionList).map (·, ()))
  let completions := mapOf (completionList.map (·, ()))
  let plain := mapOf ((plainValues blocks).map (·, ()))
  let outcomes := mapOf (outcomeList.map (·, ()))
  let exitSet : Std.HashSet Label := .ofList exits
  let codes := codeSet blocks
  opSites func blocks
    ++ (callsOf blocks).filterMap (fun (point, callee?) =>
      if callee?.any code.contains then none else some ⟨func, point, .indirectCall⟩)
    ++ (classUses blocks).filterMap (fun (point, op, cls, classes) =>
      match cls.mapM (strings[·]?) with
      | none => some ⟨func, point, .classNotLiteral op⟩
      | some names => (names.find? (!classes.takes ·)).map (⟨func, point, .unsupportedClass op ·⟩))
    ++ blocks.flatMap (fun (_, b) => (applications b).filterMap fun a =>
      if a.op != Py.popExcept.name || a.args[0]?.any pushed.contains then none
      else some ⟨func, a.point, .popNotPushed⟩)
    ++ blocks.flatMap (fun (_, b) => (applications b).filterMap fun a =>
      if !takesCaught a.op || a.args[0]?.any caught.contains then none
      else some ⟨func, a.point, .notCaught a.op⟩)
    ++ blocks.flatMap (fun (_, b) => (applications b).filterMap fun a =>
      if a.op != Py.pushPending.name || a.args[0]?.any completions.contains then none
      else some ⟨func, a.point, .pendingNotMade⟩)
    ++ blocks.flatMap (fun (_, b) => (blockEdges b).filterMap fun (k, e) =>
      if e.target.label != Label.exit || !exitSet.contains b.label
          || !e.binds && e.target.args.all (fun x => plain.contains x || outcomes.contains x) then
        none
      else some ⟨func, ⟨b.label, k⟩, .returnNotMade⟩)
    ++ blocks.flatMap (fun (_, b) => (stringsAt b).filterMap fun (point, t) =>
      if heldString t then none else some ⟨func, point, .unheldString⟩)
    ++ blocks.flatMap (fun (_, b) => (applications b).filterMap fun a =>
      if a.args.toList.zipIdx.all fun (x, i) =>
          !codes.contains x || a.op == Base.callCode.name && i == 0 then none
      else some ⟨func, a.point, .codeNotCallee⟩)
    ++ blocks.flatMap (fun (_, b) => (blockEdges b).filterMap fun (k, e) =>
      if e.target.args.any codes.contains then some ⟨func, ⟨b.label, k⟩, .codeNotCallee⟩
      else none)

/-- The functions the body among `blocks` calls, by name. -/
private def callees (blocks : List (Place × Block PyCoreEnv.env α)) : List Name :=
  let code := mapOf (codeConsts blocks)
  (callsOf blocks).filterMap fun (_, callee?) => callee? >>= (code[·]?)

/-- Whether `c` is no contract at all: no clause, and no frame, not even an empty one. -/
private def Contract.absent (c : Contract PyCoreEnv.env α) : Bool :=
  c.requires.isEmpty && c.ensures.isEmpty && c.reads.isNone && c.writes.isNone

/-- What a function reaches by calls from `roots`, them included. -/
private def reach (calls : Std.HashMap Name (List Name)) (roots : List Name) : Std.HashSet Name :=
  Id.run do
    let mut seen : Std.HashSet Name := .ofList roots
    let mut todo := roots
    -- Each round takes a name from `todo` and adds a name to it only if it is new to `seen`,
    -- so it ends after as many rounds as names it reaches, and the calls of each.
    for _ in [:calls.size + roots.length + 1] do
      match todo with
      | [] => break
      | n :: rest =>
        todo := rest
        for c in calls.getD n [] do
          unless seen.contains c do
            seen := seen.insert c
            todo := c :: todo
    return seen

/-- The refused sites of `m`: its ghosts', then its functions'. -/
private def siteRefusals (m : Module PyCoreEnv.env α) : List Site :=
  m.raw.ghosts.toList.flatMap (fun g => refusedSites g.name (ghostBlocks g) (ghostOutcomeLabels g))
    ++ m.raw.funcs.toList.flatMap fun f => refusedSites f.name (funcBlocks f) (outcomeLabels f)

/-- The role of a typed module's operation named `n` to `CompShape`'s rules: the typed
comprehensions', then `Py`'s. -/
private def compRole (n : Name) : CompShape.Role :=
  if n == PyCoreEnv.listComp.name || n == PyCoreEnv.dictComp.name then .comp
  else if n == PyCoreEnv.compFor.name then .compFor
  else if n == PyCoreEnv.compStore.name then .add
  else CompShape.pyRole n

/-- The functions of `m` whose comprehensions break `CompShape`'s rules, each with the first rule
its check names, in the order of the declarations. -/
private def shapeRefusals (m : Module PyCoreEnv.env α) : List Refused :=
  m.raw.funcs.toList.filterMap fun f =>
    match CompShape.checkBodyWith compRole f.name f.blocks with
    | .ok () => none
    | .error msg => some (.shape f.name msg)

/-- The helpers of `helpers` that `m` may not have, and why, in the order of the declarations,
then of the names, so that the refusals do not depend on the set's order. -/
private def helperRefusals (m : Module PyCoreEnv.env α) (helpers : Std.HashSet Name) :
    List Refused :=
  let funcs := m.raw.funcs
  let calls : Std.HashMap Name (List Name) :=
    .ofList (funcs.toList.map fun f => (f.name, callees (funcBlocks f)))
  let reached := reach calls ((funcs.filter (!helpers.contains ·.name)).toList.map (·.name))
  let byName : Std.HashMap Name (Func PyCoreEnv.env α) := .ofList (funcs.toList.map fun f => (f.name, f))
  let helperCalls : Std.HashMap Name (List Name) :=
    .ofList (helpers.toList.map fun h => (h, (calls.getD h []).filter helpers.contains))
  -- A helper on a cycle among helpers: in a component of several, or calling itself.
  let recursive : Std.HashSet Name := .ofList <|
    (Lean.SCC.scc helpers.toList (helperCalls.getD · [])).flatMap fun
      | [h] => if (helperCalls.getD h []).contains h then [h] else []
      | c => c
  let helperRefusal (n : Name) : Option HelperRefusal :=
    match byName[n]? with
    | none => some .notFunction
    | some f =>
      if f.extern then some .extern
      else if !Contract.absent f.contract then some .contract
      else if !reached.contains n then some .unreached
      else if recursive.contains n then some .recursive
      else none
  let named := funcs.toList.map (·.name) |>.filter helpers.contains
  let unknown := helpers.toList.filter (!byName.contains ·) |>.mergeSort fun a b => (compare a b).isLE
  (named ++ unknown).filterMap fun n => (helperRefusal n).map (.helper n)

/-! ## The typed module that a check without refused sites gives -/

/-- A key that the map built from the association list `l` finds came with that value from a pair
of `l`. -/
private theorem mapOf_getElem? {β : Type} {l : List (ValId × β)} {k : ValId} {v : β}
    (h : (mapOf l)[k]? = some v) : (k, v) ∈ l := by
  suffices hfold : ∀ (m : Std.HashMap ValId β),
      (l.foldl (fun m (k, v) => m.insert k v) m)[k]? = some v → m[k]? = some v ∨ (k, v) ∈ l by
    rcases hfold {} h with h | h
    · simp at h
    · exact h
  clear h
  induction l with
  | nil => intro m h; exact .inl h
  | cons p l ih =>
    intro m h
    obtain ⟨k', v'⟩ := p
    rw [List.foldl_cons] at h
    rcases ih (m.insert k' v') h with h' | h'
    · rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i hk
        have hkk : k' = k := beq_iff_eq.mp hk
        have hvv : v' = v := Option.some.inj h'
        exact .inr (by rw [← hkk, ← hvv]; exact List.mem_cons_self ..)
      · exact .inl h'
    · exact .inr (List.mem_cons_of_mem _ h')

/-- A key that the map built from the association list `l` contains comes with some value in a
pair of `l`. -/
private theorem mapOf_contains {β : Type} {l : List (ValId × β)} {k : ValId}
    (h : (mapOf l).contains k = true) : ∃ v, (k, v) ∈ l := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, mapOf_getElem? hv⟩

/-- A `mapM` of `f` that succeeds gives each member of its list an output that `f` maps it to. -/
private theorem mapM_some {β γ : Type} {f : β → Option γ} :
    ∀ {l : List β} {ys : List γ}, l.mapM f = some ys → ∀ x ∈ l, ∃ y ∈ ys, f x = some y
  | [], _, _, x, hx => by simp at hx
  | b :: l, ys, h, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, List.mem_cons_self .., hy⟩
    · obtain ⟨y', hy', hfx⟩ := mapM_some hys' x hx
      exact ⟨y', List.mem_cons_of_mem _ hy', hfx⟩

/-- What `blocks` of `func` without a refused site satisfy: each operation admitted where it is,
each body's `base.callCode` a code constant's call, the class operands named, each
`py.popExcept` of what a push returned, each push, raise completion and `base.error` of an
exception, each `py.pushPending` of a completion a completion operation made, and each return
from a block of `exits` (whose body or region may return a `base.Except`) of a value of another
type or of an outcome that `base.ok`, `base.error` or a call made, and of no successor's own. -/
private theorem refusedSites_nil {func : Name} {blocks : List (Place × Block PyCoreEnv.env α)}
    {exits : List Label} (h : refusedSites func blocks exits = []) :
    (∀ pb ∈ blocks, ∀ a ∈ applications pb.2, opRefusal pb.1 a.op = none) ∧
    (∀ c ∈ callsOf blocks, ∃ x g, c.2 = some x ∧ (x, g) ∈ codeConsts blocks) ∧
    ClassesNamed blocks ∧
    (∀ pb ∈ blocks, ∀ a ∈ applications pb.2, a.op = Py.popExcept.name →
      ∃ x, a.args[0]? = some x ∧ x ∈ pushResults blocks) ∧
    (∀ pb ∈ blocks, ∀ a ∈ applications pb.2, takesCaught a.op = true →
      ∃ x, a.args[0]? = some x ∧ x ∈ caughtValues blocks) ∧
    (∀ pb ∈ blocks, ∀ a ∈ applications pb.2, a.op = Py.pushPending.name →
      ∃ x, a.args[0]? = some x ∧ x ∈ completionValues blocks) ∧
    (∀ pb ∈ blocks, pb.2.label ∈ exits → ∀ ke ∈ blockEdges pb.2, ke.2.target.label = Label.exit →
      ke.2.binds = false ∧
        ∀ x ∈ ke.2.target.args, x ∈ plainValues blocks ∨ x ∈ outcomeValues blocks) ∧
    (∀ pb ∈ blocks, ∀ c ∈ stringsAt pb.2, heldString c.2 = true) ∧
    (∀ pb ∈ blocks, ∀ a ∈ applications pb.2, ∀ x i, (x, i) ∈ a.args.toList.zipIdx →
      (codeSet blocks).contains x = true → a.op = Base.callCode.name ∧ i = 0) ∧
    (∀ pb ∈ blocks, ∀ ke ∈ blockEdges pb.2, ∀ x ∈ ke.2.target.args,
      (codeSet blocks).contains x = false) := by
  simp only [refusedSites, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hops, hcalls⟩, hcls⟩, hpops⟩, hcaught⟩, hpend⟩, hret⟩, hstr⟩, hcode⟩, hkept⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pb hpb a ha
    simp only [opSites, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at hops
    exact hops pb hpb a ha
  · intro c hc
    rw [List.filterMap_eq_nil_iff] at hcalls
    have hcall := hcalls c hc
    obtain ⟨point, callee⟩ := c
    cases callee with
    | none => simp at hcall
    | some x =>
      split at hcall
      · rename_i hany
        obtain ⟨g, hg⟩ := mapOf_contains (by simpa using hany)
        exact ⟨x, g, rfl, hg⟩
      · cases hcall
  · intro pb hpb a ha xs cs hc x hx
    rw [List.filterMap_eq_nil_iff] at hcls
    have hu : (a.point, a.op, xs, cs) ∈ classUses blocks := by
      simp only [classUses, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
      exact ⟨pb, hpb, a, ha, (xs, cs), hc, rfl⟩
    have hclass := hcls _ hu
    split at hclass
    · cases hclass
    · rename_i names hnames
      obtain ⟨s, hs, hsx⟩ := mapM_some hnames x hx
      rw [Option.map_eq_none_iff, List.find?_eq_none] at hclass
      exact ⟨s, mapOf_getElem? hsx, by simpa using hclass s hs⟩
  · intro pb hpb a ha hop
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hpops
    have hpop := hpops pb hpb a ha
    simp only [hop, bne_self_eq_false, Bool.false_or] at hpop
    split at hpop
    · rename_i hany
      cases hx : a.args[0]? with
      | none => simp [hx] at hany
      | some x =>
        rw [hx] at hany
        obtain ⟨_, hv⟩ := mapOf_contains (by simpa using hany)
        exact ⟨x, rfl, by simpa using hv⟩
    · cases hpop
  · intro pb hpb a ha hop
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hcaught
    have hcatch := hcaught pb hpb a ha
    simp only [hop, Bool.not_true, Bool.false_or] at hcatch
    split at hcatch
    · rename_i hany
      cases hx : a.args[0]? with
      | none => simp [hx] at hany
      | some x =>
        rw [hx] at hany
        obtain ⟨_, hv⟩ := mapOf_contains (by simpa using hany)
        exact ⟨x, rfl, by simpa [caughtValues] using hv⟩
    · cases hcatch
  · intro pb hpb a ha hop
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hpend
    have hpending := hpend pb hpb a ha
    simp only [hop, bne_self_eq_false, Bool.false_or] at hpending
    split at hpending
    · rename_i hany
      cases hx : a.args[0]? with
      | none => simp [hx] at hany
      | some x =>
        rw [hx] at hany
        obtain ⟨_, hv⟩ := mapOf_contains (by simpa using hany)
        exact ⟨x, rfl, by simpa using hv⟩
    · cases hpending
  · rintro pb hpb hlabel ⟨k, e⟩ hke hexit
    dsimp only at hexit ⊢
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hret
    have hsite := hret pb hpb (k, e) hke
    split at hsite
    · rename_i hok
      dsimp only at hok
      rw [hexit, bne_self_eq_false, Bool.false_or, Std.HashSet.contains_ofList,
        List.contains_iff_mem.mpr hlabel, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hok
      refine ⟨hok.1, fun x hx => ?_⟩
      rcases Bool.or_eq_true_iff.mp (hok.2 x hx) with h | h
      · obtain ⟨_, hv⟩ := mapOf_contains h
        exact .inl (by simpa using hv)
      · obtain ⟨_, hv⟩ := mapOf_contains h
        exact .inr (by simpa using hv)
    · cases hsite
  · rintro pb hpb ⟨point, t⟩ hc
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hstr
    have hheld := hstr pb hpb (point, t) hc
    dsimp only at hheld ⊢
    split at hheld
    · assumption
    · cases hheld
  · intro pb hpb a ha x i hxi hx
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hcode
    have hcallee := hcode pb hpb a ha
    split at hcallee
    · rename_i hall
      have hxi' := List.all_eq_true.mp hall (x, i) hxi
      simpa [hx] using hxi'
    · cases hcallee
  · rintro pb hpb ⟨k, e⟩ hke x hx
    simp only [List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at hkept
    have hk := hkept pb hpb (k, e) hke
    dsimp only at hk hx ⊢
    split at hk
    · cases hk
    · rename_i hany
      exact Bool.eq_false_iff.mpr fun h => hany (Array.any_eq_true'.mpr ⟨x, hx, h⟩)

/-- A block of `f`'s body, at any depth, is one of `f`'s blocks, in the body's place. -/
private theorem mem_funcBlocks_body {f : Func PyCoreEnv.env α} {b : Block PyCoreEnv.env α}
    (hb : b ∈ Block.withNestedList f.blocks.toList) : (.body, b) ∈ funcBlocks f := by
  apply List.mem_append_right
  rcases hfb : f.blocks with ⟨bs⟩
  rw [hfb] at hb
  simp only [placedBlocks, Region.blocksList, List.append_nil, List.mem_map]
  exact ⟨b, hb, by simp⟩

/-- **A module without refused sites is typed** (`TypedModule`). -/
private theorem typed_of_siteRefusals {m : Module PyCoreEnv.env α} (h : siteRefusals m = []) :
    TypedModule m := by
  simp only [siteRefusals, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨hg, hf⟩ := h
  have hf' (f) (hf' : f ∈ m.raw.funcs) := refusedSites_nil (hf f (Array.mem_toList_iff.mpr hf'))
  have hg' (g) (hg' : g ∈ m.raw.ghosts) := refusedSites_nil (hg g (Array.mem_toList_iff.mpr hg'))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hfm b hb a ha
    exact (hf' f hfm).1 _ (mem_funcBlocks_body hb) a ha
  · intro f hfm pb hpb a ha
    exact (hf' f hfm).1 pb (List.mem_append_left _ hpb) a ha
  · intro g hgm pb hpb a ha
    exact (hg' g hgm).1 pb hpb a ha
  · intro f hfm b hb a ha hop
    have hc : (a.point, a.args[0]?) ∈ callsOf (funcBlocks f) := by
      simp only [callsOf, List.mem_flatMap]
      refine ⟨(.body, b), mem_funcBlocks_body hb, ?_⟩
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
      exact ⟨a, ha, by simp [hop]⟩
    obtain ⟨x, g, hx, hg⟩ := (hf' f hfm).2.1 _ hc
    exact ⟨x, g, hx, hg⟩
  · intro f hfm
    exact (hf' f hfm).2.2.1
  · intro g hgm
    exact (hg' g hgm).2.2.1
  · intro f hfm pb hpb a ha hop
    exact (hf' f hfm).2.2.2.1 pb hpb a ha hop
  · intro f hfm pb hpb a ha hop
    exact (hf' f hfm).2.2.2.2.1 pb hpb a ha hop
  · intro f hfm pb hpb a ha hop
    exact (hf' f hfm).2.2.2.2.2.1 pb hpb a ha hop
  · intro f hfm pb hpb hlabel ke hke hexit
    exact (hf' f hfm).2.2.2.2.2.2.1 pb hpb hlabel ke hke hexit
  · intro f hfm pb hpb c hc
    exact (hf' f hfm).2.2.2.2.2.2.2.1 pb hpb c hc
  · intro f hfm pb hpb a ha x i hxi hx
    exact (hf' f hfm).2.2.2.2.2.2.2.2.1 pb hpb a ha x i hxi hx
  · intro f hfm pb hpb ke hke x hx
    exact (hf' f hfm).2.2.2.2.2.2.2.2.2 pb hpb ke hke x hx

/-- Every operation with a row that a body of a typed module applies is admitted anywhere: no
body applies an operation for contracts only (`pyc.listAll`) or for one kind of clause
(`pyc.isFresh`, `pyc.isInitialClass`). -/
theorem TypedModule.body_admit {m : Module PyCoreEnv.env α} (h : TypedModule m)
    {f : Func PyCoreEnv.env α} (hf : f ∈ m.raw.funcs) {b : Block PyCoreEnv.env α}
    (hb : b ∈ Block.withNestedList f.blocks.toList) {a : Applied} (ha : a ∈ applications b)
    {o : Operation} (ho : Operation.ofName? a.op = some o) : o.row.admit = .anywhere := by
  have hbody := h.bodies f hf b hb a ha
  cases hadm : o.row.admit with
  | anywhere => rfl
  | only s => cases s <;> simp [opRefusal, ho, hadm, Scope.holds] at hbody

/-- No body of a typed module applies `pyc.isFresh`, which reads the state a call started in. -/
theorem TypedModule.body_ne_isFresh {m : Module PyCoreEnv.env α} (h : TypedModule m)
    {f : Func PyCoreEnv.env α} (hf : f ∈ m.raw.funcs) {b : Block PyCoreEnv.env α}
    (hb : b ∈ Block.withNestedList f.blocks.toList) {a : Applied} (ha : a ∈ applications b) :
    Operation.ofName? a.op ≠ some .isFresh := fun ho => by
  have hadmit := h.body_admit hf hb ha ho
  rw [Operation.isFresh_admit] at hadmit
  nomatch hadmit

/-- A typed module, and which of its functions are helpers: only `Checked.check` makes one.  A
consumer also relies on two premises on the module's entries, which the check does not know and
the module's producer owes: no entry is a helper, and a run starts only at an admitted entry,
whose arguments have the entry's parameter types and whose contract holds. -/
structure Checked (α : Type) where private mk ::
  module : Module PyCoreEnv.env α
  /-- The helpers, by name. -/
  helpers : Std.HashSet Name
  /-- What a proof may use of the module being typed (`TypedModule`). -/
  typed : TypedModule module

/-- `m` with the helpers `helpers`, checked: every site of `m` that is not typed, every function
whose comprehensions break their shape rules, and every helper that may not be one, refused. -/
def Checked.check (m : Module PyCoreEnv.env α) (helpers : Std.HashSet Name := {}) :
    Except (List Refused) (Checked α) :=
  match h : siteRefusals m, shapeRefusals m, helperRefusals m helpers with
  | [], [], [] => .ok ⟨m, helpers, typed_of_siteRefusals h⟩
  | sites, shapes, refused => .error (sites.map .site ++ shapes ++ refused)

end

end StrataPython.Dyn.PyCoreEnv
