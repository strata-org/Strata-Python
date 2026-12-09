/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.ToyCore
public import StrataDynTest.Lower.ToyEnv
public import StrataDyn.Core.Vocab
public import StrataDyn.Core.Env
import StrataDyn.DSL
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Env.WF
import all StrataDyn.Lower.Convert
meta import all StrataDyn.Lower.Convert
import all StrataDyn.Core.Policy

set_option autoImplicit false

/-!
# Why the conversion refuses a module

Each reason of `Convert.Reason` that a module can reach, `internal` aside, has a small module
over `CoreToy` that reads and is demoted, and that the conversion (`Lower.toCore`) refuses for
exactly that reason, compared structurally, its error's text pinned; and an accepted twin, the
same module without the one feature, which converts.

* `contractShape`: an extern with a `reads` frame; one whose `requires` clause ends a block in a
  case; an extern whose `writes` frame is not in the form the conversion reads (the state at the
  call closed where it is not open, an allocation, a code constant, an assertion of what is no
  tester, the location of what is no parameter).  Twins: no frame; the clause branching on the
  tester instead; a frame of no location, or of testers of parameters, their assertions and a
  parameter's object.
* `framedBody`: a function with a body and a `writes` frame, of no location (`core.noLoc`) or
  naming its parameter's object.  Twin: the same function without a frame.
* `target`: a target the admission (`Core.Ref.admit`) refuses: a state variable of a code
  pointer's type, a datatype whose field holds a cell (`Holders`), a datatype without constructors
  (`Hollow`), a global of a type `CoreToy` lacks.  Twins: the toy policy; `CoreToy`; the datatype
  with one constructor (`Filled`).
* `ghosts`: a ghost beside a function.  Twin: the function alone.
* `callCycle`: a function that calls itself, `f` of `n`, `0` at `0` and `f (n - 1)` elsewhere,
  whose `ensures` clause says its result is `0`, and which `main` calls at `5000`, where Python
  raises `RecursionError`; two functions that call each other, the cycle named in order.  Twins:
  the same modules on a stage that declares that its functions count their depth
  (`Lower.Stage.countingDepth`).  Three functions in a cycle, reached past a call in none and a
  function without calls, the cycle named from where the search enters it, in order.  A function
  that holds its own code constant but does not call it is no cycle: refused for the constant in
  a contract's, a loop invariant's or a binder's region (`codeInContract`, `codeInBinder`, below)
  and where its body reads it as a value (`codeAsValue`, below), converted where its body holds it
  unread.  `added`, a function that calls itself past a branch on `false`, appended to `plain` by
  a later pass whose stage says nothing of the declaration the stage before it makes, refused, as
  where the later pass keeps a declaration the stage before it does not make.  Twin: the later
  pass keeping the declaration.
* `callOrder`: where the search finds no cycle, its order of the functions is checked; one that
  puts `main` before `f`, which it calls, is refused at the module.  Twin: the search's own order.
* `floatLiteral`: a `base.Float64` literal returned.  Twin: a parameter returned.
* `floatKeySignature`, `floatKeyValue`: a map keyed by `base.Float64`, a parameter read at a key
  and a local chosen, written and read at one.  Twins: the same keyed by `base.Int`.
* `stringLiteral`: a `base.String` literal at U+30000, the first code point outside SMT-LIB's
  alphabet, returned, and one never used.  Twins: the literals at U+2FFFF, its last.
* `codeAsValue`: a code constant returned.  Twin: the constant called.  One from outside a loop
  invariant's region compared with itself in it, refused where the region reads it.  Twin: the
  invariant without the comparison.
* `codeInContract`: a code constant no call reads in a `requires` clause and in a loop
  invariant's region.  Twins: the constant in a definition's body; the invariant without it.
* `cellAsValue`: a cell compared with itself by `core.same` under a quantifier, whose region the
  check of private cells does not look into.  Twin: its contents compared.
* `noDefault`: the toy policy with one more global, a `core.Cell`, which has no initial value.
  Twin: the toy policy.  A call whose result is a `core.Cell` converts in the entry block as in
  a later one: its local is declared ahead without a value.
* `noCoreForm`: a heap instruction, `core.heapGet_Cell_value`.  Twin: the field read from its
  state variable's map.
* `handleSignature`: a parameter (a code pointer, a sequence of them), or a result (a cell), of
  a type that holds a handle.  Twins: the same at a type that holds none.  A code pointer that is
  not a code constant is a parameter's, so no accepted module has an indirect call.
* `handleValue`: a value of a function at such a type: a choice, a generic initial value, a
  sequence of it, a local hoisted from a later arm, a local of a quantifier's body and of a
  clause.  Twins: the same at a type that holds none.
* `callInBinder`: a quantifier's body that calls a definable function, its code constant inside
  the binder or outside it, one binder or two deep, over the integers or the strings.  Twins: the
  body without the call, its code constant outside the binder; the call only in a trigger.
* `codeInBinder`: a code constant no call reads in a quantifier's body.  Twin: the constant in
  the function's own block.
* `atCallOutsideEnsures`: `core.callState` in a body.  Twin: without it.
* `cellAtCall`: a cell made between `core.callState` and `core.atCall` in a `free ensures`
  clause.  Twin: the same clause without it.
* `atCallReadsFresh`: an extern's `free ensures` clause that reads, at the call, the field of
  the cell the call returns, which the state at the call does not have, with the map read
  inside the state at the call or closed around it, the field frozen or not, the map passed
  through a map of maps, a sequence, an update, a block's argument or a join, or the key made
  from the counter at the call or from a quantifier's index below it, the clause that every cell
  allocated before the call keeps its field.  Twins: the field read after the call; the field of
  the parameter's cell, which the state at the call has.
* `wholeMap`: an equality of the field's map at the call with the current one; of the current
  one with a constant map under a frozen field; a map read of a map parameter, or an update of
  it, at the field's map as its key, at the call or frozen; the frozen field's map after the call
  read at a quantifier's index, in that clause.  Twins: the field compared at the
  parameter; the field not frozen; the map parameter read at a constant map.
* `atCallUneven`: an `ensures` clause whose arms reach a join, one inside the state at the call
  and one past it, refused at the join's start; one that closes the state at the call where it
  is not open, at the instruction that closes it.  Twins: open on both arms; opened first.
* `regionShape`: a quantifier in a body whose region has a cycle, at the edge that closes it,
  or ends a block in a case; a trigger with no value, over the integers or the strings.  Twins:
  the region without the back edge; a branch in place of the case; the trigger with a value.
* `invariantNeeds`: a loop invariant of the source whose region asserts of kind unmodelled, itself,
  in a quantifier's body, or after a downcast of the same condition, which decides no gap of the
  source's, nor a property (the same of kind property): a gap that would become a premise of the
  source's claim.  Twin: the same assertions
  of kind fault, the region's domain, which the downcast does decide.
* `freeInChecked`: a free quantifier, which holds where its body is not defined, in a loop
  invariant of the source and in the checked `ensures` of a function with a body, there also
  inside a universal over the strings, and the free universal over the strings there.  Twins:
  the checked one; the free one in an extern's `free ensures`, its program pinned.  Twins: the
  checked quantifier; the free one where nothing checks it, a body's value and an extern's `free
  ensures`, their programs pinned, and a body's value whose body is not what it asserts, an
  implication, beside the checked quantifier's assertion and value.  Where an invariant stands,
  and that nothing uses its result, mainline's checker decides
  (`StrataDynTest/LoopInvariantTest.lean`).
* `headNotLoop`: a loop invariant in a block that is no loop's head.  Twin: without it.
* `armLeaves`: a branch arm that returns.  Twin: the arm to a block that returns.
* `irreducible`: a loop of two blocks, each entered from the entry, so neither dominates the
  other.  Twin: the loop entered at one of them.
* `notExpression`: `core.chooseInt` in a `requires` clause.  Twin: a literal instead.
* `requiresUnmodelled`: the `requires` clause of a function with a body asserting of kind
  unmodelled.  Twin: without the assertion.
* `ensuresUnmodelled`: a checked `ensures` clause asserting of kind unmodelled, of a function
  called before a check (an extern's `ensures` is free).  Twin: without the assertion.
* `callRequiresUnmodelled`: the `requires` clause of an extern asserting of kind unmodelled, called
  before a check.  Twin: without the assertion.
* `freeUnmodelled`: a free quantifier asserting of kind unmodelled wherever it stands: a body's
  command, its value assumed or not, inside another binder's body, in a trigger as a command and
  inside another's body, and in an extern's `free ensures`.  Twins: asserting of kind fault.

A gap in a strict quantifier's trigger is not refused: a trigger means nothing to Core, whose
quantifier holds of its body alone, so the program is its twin's without the gap.

What a module that reads and is demoted cannot have is `internal` (a ghost in a body, an edge
into the entry block or with arguments, a contract region with a cycle), each shown here by the
reader's or the shape's verdict on the module it would need:

* a ghost in a body: a body names no ghost (`Func.WF`), and a contract that names one belongs to
  a module with ghosts, refused for them first;
* an edge into the entry block: no edge targets an entry block (`Func.WF`);
* an edge with arguments: an edge passes a block exactly the parameters it takes (`Func.WF`),
  and only the entry block has any (`NoBlockParams`);
* a contract region with a cycle: its blocks are acyclic (`Func.WF`);
* `contractShape`'s `writes` frame naming a cell: a frame names parameters of type `base.Ref`,
  and no function of a demoted module takes one (`PrivateCells`).

A code constant in the body of a binder in a trigger is refused as `codeInBinder` at the constant.
A call in the trigger of a binder in another binder's body is refused as `notExpression`, or, with
its code constant written in the trigger beside it, as `codeInBinder` at the constant, though the
same trigger on the outer binder converts either way.

`coreRejects` has no module: the conversion's own checks are meant to leave Core nothing to
reject, and Core's checker is the agreement oracle that says when they do not.

The conversion runs the admission first, so through `Lower.toCore` it does not reach these:
`stateVarType`; `handleSignature` at a state variable; `handleSignature` and `handleValue` at a
type that holds a handle through a datatype's field, and so at a datatype's named initial value
of one; and `adapter`'s datatype without constructors, so `adapter` has no test.  Each such target
is refused as `target`, above.
-/

namespace Strata.Dyn.ConvertRefusalTest

open Strata.Dyn.ToyCore
open Strata.Dyn.LowerTest

/-- What becomes of a module: it does not read, it reads but is not demoted, the conversion
refuses it, or it converts. -/
private inductive Verdict where
  | unread (message : String)
  | notDemoted
  | refused (error : Convert.Error)
  | converted

private instance : ToString Verdict where
  toString
    | .unread m => s!"unread: {m}"
    | .notDemoted => "not demoted"
    | .refused e => toString e
    | .converted => "converted"

/-- The verdict on the module `text` over `env`, converted under `policy`: the target's own,
or another only where a test asks for one the generator would not make; on a stage that declares
that the module's functions count their depth where `countsDepth`. -/
private def verdictOver (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env]
    (policy : Core.Policy) (text : String) (definable : List String := [])
    (countsDepth : Bool := false) : IO Verdict := do
  let _ : Core.Target env := ⟨policy, ⟨⟩⟩
  match ← Module.read env text "toy.dyn" with
  | .error e => return .unread (toString e)
  | .ok m =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      let s := Lower.Stage.first m h
      return match Lower.toCore (if countsDepth then s.countingDepth else s)
          (definable := offered definable) with
        | .error e => .refused e
        | .ok _ => .converted
    else return .notDemoted

/-- The verdict on the module `text` over `CoreToy`, under `policy`, the functions `definable`
offered as definable, on a stage that declares that its functions count their depth where
`countsDepth`. -/
private def verdict (text : String) (policy : Core.Policy := toyPolicy)
    (definable : List String := []) (countsDepth : Bool := false) : IO Verdict :=
  verdictOver CoreToy.env policy text definable countsDepth

/-- The verdict on the module `later` over `CoreToy`, on the stage a later pass makes by `next` of
the stage of the module `first`, which its own pass declares to count the depth of its functions'
calls where `declared`. -/
private def verdictAfter (first later : String) (declared : Bool)
    (next : Lower.Stage CoreToy.env Info (DemotedUnder Core.keepsRegions) →
      (m : Module CoreToy.env Info) → DemotedUnder Core.keepsRegions m.raw →
      Lower.Stage CoreToy.env Info (DemotedUnder Core.keepsRegions)) : IO Verdict := do
  let _ : Core.Target CoreToy.env := ⟨toyPolicy, ⟨⟩⟩
  match (← Module.read CoreToy.env first "toy.dyn"),
      (← Module.read CoreToy.env later "toy.dyn") with
  | .ok m, .ok m' =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      if h' : DemotedUnder Core.keepsRegions m'.raw then
        let s := Lower.Stage.first m h
        return match Lower.toCore (next (if declared then s.countingDepth else s) m' h') with
          | .error e => .refused e
          | .ok _ => .converted
      else return .notDemoted
    else return .notDemoted
  | .error e, _ | _, .error e => return .unread (toString e)

/-- Fail unless `refused` is refused for `reason` and `twin` converts; print the refusal. -/
private def twins (refused twin : IO Verdict) (reason : Convert.Reason) : IO Unit := do
  match ← refused with
  | .refused e =>
    unless e.reason == reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | v => throw (.userError s!"not refused: {v}")
  match ← twin with
  | .converted => pure ()
  | v => throw (.userError s!"the twin does not convert: {v}")

/-- Fail unless the verdict on the module `text` is one `expected` holds of; print it. -/
private def stops (text : String) (expected : Verdict → Bool) : IO Unit := do
  let v ← verdict text
  unless expected v do throw (.userError s!"unexpected: {v}")
  IO.println v

/-- The value `s.i`, as the reader names `%s.i`. -/
private def val (s : String) (i : Nat) : Name := .num (.str .base s) i

/-- A function returning its parameter: the twin of a module whose one feature is beside it. -/
private def plain := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- `plain` with `added` appended, which calls itself past a branch on `false`. -/
private def plainAdded := (plain.dropEnd 1).toString ++
  "  func @toy.added(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      branch(false) ^loop.0() ^exit.0()
    loop.0():
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.added, %n.0)
      ret(%r.0)
    exit.0():
      ret(%n.0)
  }
}"

/-! ## The contract's shape -/

private def readsFrame := "module toy {
  extern func @toy.f(%x.0 : base.Int) -> base.Int
    reads({
      r.0():
        %l.0 : base.Loc = core.noLoc
        ret(%l.0)
    })
}"

/-- info: .toy.f: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame -/
#guard_msgs in
#eval twins (verdict readsFrame)
  (verdict "module toy {\n  extern func @toy.f(%x.0 : base.Int) -> base.Int\n}") .contractShape

/-- A `requires` clause whose entry block ends in `tail`. -/
private def caseClause (tail : String) := s!"module toy \{
  extern func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %e.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%x.0)
{tail}      yes.0():
        ret(true)
      no.0():
        ret(false)
    }
}"

/-- info: .toy.f: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame -/
#guard_msgs in
#eval twins
  (verdict ((caseClause "        base.Except.case[base.Int, base.Int](%e.0) ^yes.0() ^no.0()\n").replace
    "yes.0():" "yes.0(%v.0 : base.Int):" |>.replace "no.0():" "no.0(%err.0 : base.Int):"))
  (verdict (caseClause "        %ok.0 : base.Bool = core.isOk[base.Int, base.Int](%e.0)
        branch(%ok.0) ^yes.0() ^no.0()\n"))
  .contractShape

/-- A function with a body, with the `writes` frame whose one entry is `frame`, or without one. -/
private def framedBody (frame : Option String) := s!"module toy \{
  func @toy.f(%c.0 : core.Cell) -> base.Int{match frame with
    | some loc => s!"
    writes(\{
      w.0():
{loc}        ret(%l.0)
    })"
    | none => ""} \{
    entry.0(%c.0 : core.Cell):
      ret(1)
  }
}"

/--
info: .toy.f: a function with a body has a `writes` frame, which nothing checks
.toy.f: a function with a body has a `writes` frame, which nothing checks
-/
#guard_msgs in
#eval do
  twins (verdict (framedBody (some "        %l.0 : base.Loc = core.noLoc\n")))
    (verdict (framedBody none)) .framedBody
  twins (verdict (framedBody (some "        %l.0 : base.Loc = core.objLoc[core.Cell](%c.0)\n")))
    (verdict (framedBody none)) .framedBody

/-- An extern `h` whose `writes` frame is the region `w.0` with the instructions `frame` before it
returns no location, beside `g`, whose code constant a frame may take. -/
private def externFrame (frame : String) := s!"module toy \{
  func @toy.g(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  extern func @toy.h(%x.0 : base.Int) -> base.Int
    writes(\{
      w.0():
{frame}        %l.0 : base.Loc = core.noLoc
        ret(%l.0)
    })
}"

-- Every `writes` frame outside the one form the conversion reads (`Lower.framed`) is refused, so
-- none is a frame the contract semantics would read unsupported while the conversion ignores it:
-- the state at the call closed where it is not open, an allocation, a code constant (whose value
-- is the function's, which a frame never needs), an assertion of what is not a tester.  The twin
-- is the frame of no location.
/--
info: .toy.h: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame
.toy.h: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame
.toy.h: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame
.toy.h: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame
-/
#guard_msgs in
#eval do
  for frame in [
      "        %a.0 : base.Int = core.atCall[base.Int](%x.0)\n",
      "        %a.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)\n",
      "        %f.0 : base.Fn([base.Int], base.Int) = const @toy.g\n",
      "        %t.0 : base.Bool = core.ge(%x.0, 0)\n        %a.0 : base.Unit = core.assertFault(%t.0)\n"] do
    twins (verdict (externFrame frame)) (verdict (externFrame "")) .contractShape

/-- An extern `h` of a cell `c` and a value `v` whose `writes` frame is the region `w.0` of
`frame`, which defines `%l.0`. -/
private def cellFrame (frame : String) := s!"module toy \{
  extern func @toy.h(%c.0 : core.Cell, %v.0 : core.Value) -> base.Int
    writes(\{
      w.0():
{frame}        ret(%l.0)
    })
}"

-- In the form: a tester of a parameter, an assertion of it, the location of a parameter's object.
-- Out of it: the location of what is no parameter.
/-- info: .toy.h: a region of the contract is not in Core's control form, its `writes` frame names a cell or is not one the conversion reads, or it has a `reads` frame -/
#guard_msgs in
#eval twins
  (verdict (cellFrame "        %k.0 : base.Int = const 1\n        %l.0 : base.Loc = core.objLoc[base.Int](%k.0)\n"))
  (verdict (cellFrame "        %t.0 : base.Bool = core.isInteger(%v.0)
        %a.0 : base.Unit = core.assertFault(%t.0)
        %l.0 : base.Loc = core.objLoc[core.Cell](%c.0)\n"))
  .contractShape

/-! ## Handles: cells and code pointers

Core has no value of a cell (its contents are a local of their own) or of a code pointer (only
a callee), so the conversion refuses a value of a type that holds either (`holdsHandleIn`) where
Core would hold one: a parameter or the result of a function, a state variable a function takes,
and any value a function holds but a code constant called and a cell made.  The twin of each is
the same at an integer. -/

/-- `f` returns the choice `op` makes at the type `type`. -/
private def chosen (op type : String) := s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():
      %v.0 : {type} = {op}[{type}]
      ret(0)
  }
}"

-- A chosen cell is no private cell, which demotion refuses first.
/--
info: .toy.f:.entry#0:0: %.v#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f:.entry#0:0: %.v#0 has a type that holds a cell or a code pointer, which has no Core value
not demoted
-/
#guard_msgs in
#eval do
  twins (verdict (chosen "core.choose" "base.Fn([base.Int], base.Int)"))
    (verdict (chosen "core.choose" "base.Int")) (.handleValue (val "v" 0))
  twins (verdict (chosen "core.initial" "base.Fn([base.Int], base.Int)"))
    (verdict (chosen "core.initial" "base.Int")) (.handleValue (val "v" 0))
  stops (chosen "core.choose" "base.Ref(base.Int)") (· matches .notDemoted)

/-- The toy policy with a global `code` of a code pointer's type. -/
private def codeGlobal : Core.Policy :=
  let int : TypeExpr.Raw := .app Base.Int.name #[]
  { toyPolicy with globals := toyPolicy.globals.push ({ name := "code", type := .app Base.Fn.name #[.list #[int], int] }) }

/-- An extern, which takes every state variable. -/
private def anExtern := "module toy {
  extern func @toy.f() -> base.Int
}"

-- A state variable of such a type is not admitted, so the conversion refuses the target first.
/--
info: .toy: the target is not admitted: the state variable code holds a reference or a closure
-/
#guard_msgs in
#eval twins (verdict anExtern codeGlobal) (verdict anExtern) (.target (.stateNotPlain "code"))

/-- A datatype holding a cell. -/
private environment Holders extends Core.Vocab where
  namespace hz
  open base
  data Holder where
    | holder (cell : Ref Int)
  end hz

-- A datatype whose field holds a cell is not admitted, so the conversion refuses every module over
-- `Holders`, at its target.  Twin: the module over `CoreToy`.
/--
info: .toy: the target is not admitted: the field cell of .hz.Holder names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#eval twins (verdictOver Holders.env { primitives := #[] } plain) (verdict plain)
  (.target (.fieldNotPlain (nm ["hz", "Holder"]) "cell"))

-- A sequence of code pointers holds a code pointer, and so does every value of it: a choice of
-- it, its initial value, an empty sequence of it, a parameter of it; the twin of each is the same
-- at a sequence of integers.  A state variable of it, or a datatype's field holding one (and so
-- a datatype's named initial value), is not admitted, so reaches the conversion only over a target
-- the admission refuses, as above.
/--
info: .toy.f:.entry#0:0: %.v#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f:.entry#0:0: %.v#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f:.entry#0:0: %.v#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f: a parameter, the result or a state variable of the function has a type that holds a cell or a code pointer
-/
#guard_msgs in
#eval do
  let held := "base.Sequence(base.Fn([base.Int], base.Int))"
  let plainTy := "base.Sequence(base.Int)"
  let body (insn : String) := s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():
      {insn}
      ret(0)
  }
}"
  for insn in ["%v.0 : TY = core.choose[TY]", "%v.0 : TY = core.initial[TY]",
      "%v.0 : base.Sequence(TY) = core.seqEmpty[TY]"] do
    twins (verdict (body (insn.replace "TY" held))) (verdict (body (insn.replace "TY" plainTy)))
      (.handleValue (val "v" 0))
  let param := "module toy {
  func @toy.f(%v.0 : TY) -> base.Int {
    entry.0(%v.0 : TY):
      ret(0)
  }
}"
  twins (verdict (param.replace "TY" held)) (verdict (param.replace "TY" plainTy)) .handleSignature

/-- `f n` defines `insn` on the arm where `n` is positive, of the types `type`, and returns `0`
there; the other arm returns `1`.  A local of a later arm is declared ahead at the top of the entry
block, so a run that takes the other arm holds it too. -/
private def onArm (insn : String) (type : String) := s!"module toy \{
  func @toy.f(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %p.0 : base.Bool = core.gt(%n.0, 0)
      branch(%p.0) ^pos.0() ^neg.0()
    pos.0():
      {insn.replace "T" type}
      ret(0)
    neg.0():
      ret(1)
  }
}"

/-- `f` with a quantifier whose body defines `insn`, or an extern with a `requires` clause that
does, of the type `type`. -/
private def inRegion (clause : Bool) (insn : String) (type : String) :=
  let body := s!"{insn.replace "T" type}
          ret(true)"
  if clause then s!"module toy \{
  extern func @toy.f() -> base.Int
    requires \{
      pre.0():
          {body}
    }
}" else s!"module toy \{
  func @toy.f() -> base.Bool \{
    entry.0():
      %q.0 : base.Bool = core.forallInt \{
        q.0(%i.0 : base.Int):
          {body}
      }
      ret(%q.0)
  }
}"

-- Each refusal is at the point that defines the value: a local hoisted from the arm that selects
-- a code pointer from an empty sequence of them, which a run through the other arm holds; a local
-- of a quantifier's body; one of a clause.  (A block's parameter of such a type is a parameter's or
-- a clause's result's, which the signature refuses.)
/--
info: .toy.f:.pos#0:0: %.s#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f:.q#0:0: %.s#0 has a type that holds a cell or a code pointer, which has no Core value
.toy.f:.pre#0:0: %.s#0 has a type that holds a cell or a code pointer, which has no Core value
-/
#guard_msgs in
#eval do
  let fn := "base.Fn([base.Int], base.Int)"
  let select := "%s.0 : base.Sequence(T) = core.seqEmpty[T]
      %x.0 : T = core.seqSelect[T](%s.0, 0)"
  twins (verdict (onArm select fn)) (verdict (onArm select "base.Int")) (.handleValue (val "s" 0))
  let empty := "%s.0 : base.Sequence(T) = core.seqEmpty[T]"
  twins (verdict (inRegion false empty fn)) (verdict (inRegion false empty "base.Int")) (.handleValue (val "s" 0))
  twins (verdict (inRegion true empty fn)) (verdict (inRegion true empty "base.Int")) (.handleValue (val "s" 0))

/-- Thirty datatypes, each with one constructor of two fields of the one before: what a type may
hold is looked into once a datatype, not once a path, of which there are `2 ^ 30`. -/
private environment Chain extends Core.Vocab where
  namespace ch
  data T0 where
    | t0
  data T1 where
    | t1 (a : T0) (b : T0)
  data T2 where
    | t2 (a : T1) (b : T1)
  data T3 where
    | t3 (a : T2) (b : T2)
  data T4 where
    | t4 (a : T3) (b : T3)
  data T5 where
    | t5 (a : T4) (b : T4)
  data T6 where
    | t6 (a : T5) (b : T5)
  data T7 where
    | t7 (a : T6) (b : T6)
  data T8 where
    | t8 (a : T7) (b : T7)
  data T9 where
    | t9 (a : T8) (b : T8)
  data T10 where
    | t10 (a : T9) (b : T9)
  data T11 where
    | t11 (a : T10) (b : T10)
  data T12 where
    | t12 (a : T11) (b : T11)
  data T13 where
    | t13 (a : T12) (b : T12)
  data T14 where
    | t14 (a : T13) (b : T13)
  data T15 where
    | t15 (a : T14) (b : T14)
  data T16 where
    | t16 (a : T15) (b : T15)
  data T17 where
    | t17 (a : T16) (b : T16)
  data T18 where
    | t18 (a : T17) (b : T17)
  data T19 where
    | t19 (a : T18) (b : T18)
  data T20 where
    | t20 (a : T19) (b : T19)
  data T21 where
    | t21 (a : T20) (b : T20)
  data T22 where
    | t22 (a : T21) (b : T21)
  data T23 where
    | t23 (a : T22) (b : T22)
  data T24 where
    | t24 (a : T23) (b : T23)
  data T25 where
    | t25 (a : T24) (b : T24)
  data T26 where
    | t26 (a : T25) (b : T25)
  data T27 where
    | t27 (a : T26) (b : T26)
  data T28 where
    | t28 (a : T27) (b : T27)
  data T29 where
    | t29 (a : T28) (b : T28)
  data T30 where
    | t30 (a : T29) (b : T29)
  end ch

/-- info: converted -/
#guard_msgs in
#eval do
  IO.println (← verdictOver Chain.env { primitives := #[] } "module toy {
  func @toy.f(%x.0 : ch.T30) -> ch.T30 {
    entry.0(%x.0 : ch.T30):
      ret(%x.0)
  }
}")

/-! ## The environment and the policy -/

/-- A Core-shaped environment with a datatype of no constructors, which Core cannot declare. -/
private environment Hollow extends Core.Vocab where
  namespace hollow
  data Nothing where
  end hollow

/-- `Hollow`, its datatype with one constructor. -/
private environment Filled extends Core.Vocab where
  namespace hollow
  data Nothing where
    | nothing
  end hollow

-- The admission refuses it first: the datatype has no value.
/--
info: .toy: the target is not admitted: .hollow.Nothing has no value: no constructor's fields all have one
-/
#guard_msgs in
#eval twins (verdictOver Hollow.env { primitives := #[] } plain)
  (verdictOver Filled.env { primitives := #[] } plain)
  (.target (.unwitnessed (nm ["hollow", "Nothing"])))

/-- The toy policy with a global of a type `CoreToy` does not declare. -/
private def strayPolicy : Core.Policy :=
  { toyPolicy with globals := toyPolicy.globals.push { name := "gone", type := .app (nm ["core", "Gone"]) #[] } }

-- The admission refuses it first: the state variable's type has no tag.
/--
info: .toy: the target is not admitted: gone has no tag: its type is neither the base's, the vocabulary's nor a datatype of the target
-/
#guard_msgs in
#eval twins (verdict plain strayPolicy) (verdict plain) (.target (.noTag "gone"))

/-- A function casing on an `Except` by its tester and reading it by its guarded selector. -/
private def exceptCase : String := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %e.0 : base.Except(base.Int, base.Int) = base.error[base.Int, base.Int](%x.0)
      %ok.0 : base.Bool = core.isOk[base.Int, base.Int](%e.0)
      branch(%ok.0) ^yes.0() ^no.0()
    yes.0():
      ret(0)
    no.0():
      %v.0 : base.Int = core.getError_err[base.Int, base.Int](%e.0)
      ret(%v.0)
  }
}"

-- Over a target under `other`, `Except`'s accessors are the vocabulary's `core.isOk` and
-- `core.getError_err`, beside the target's own `other.isOk` and `other.getError_err`: the
-- function converts, as it does under `core`.
/--
info: converted
converted
-/
#guard_msgs in
#eval do
  IO.println (← verdictOver OtherToy.env otherPolicy exceptCase)
  IO.println (← verdict exceptCase)

/-! ## What has no Core form -/

/-- info: .toy: ghosts are not converted -/
#guard_msgs in
#eval twins (verdict "module toy {
  ghost @toy.g : base.Int = {
    init.0():
      ret(0)
  }
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}") (verdict plain) .ghosts

/-- `f`, which returns `0` at `0` and calls itself at `n - 1` elsewhere, and ensures its result
is `0`, and `main`, which asserts that `f` returns `0` at `5000`, where Python's `f` raises
`RecursionError`. -/
private def recursive := "module toy {
  func @toy.f(%n.0 : base.Int) -> base.Int
    ensures \"the result is 0\" {
      post.0(%res.0 : base.Int):
        %e.0 : base.Bool = core.eq(%res.0, 0)
        ret(%e.0)
    } {
    entry.0(%n.0 : base.Int):
      %z.0 : base.Bool = core.eq(%n.0, 0)
      branch(%z.0) ^done.0() ^step.0()
    done.0():
      ret(0)
    step.0():
      %m.0 : base.Int = core.sub(%n.0, 1)
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.f, %m.0)
      ret(%r.0)
  }
  func @toy.main() -> base.Int {
    entry.0():
      %x.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.f, 5000)
      %p.0 : base.Bool = core.eq(%x.0, 0)
      %a.0 : base.Unit = core.assertProperty(%p.0)
      ret(%x.0)
  }
}"

/-- `even` and `odd`, each of which calls the other. -/
private def callEachOther := "module toy {
  func @toy.even(%n.0 : base.Int) -> base.Bool {
    entry.0(%n.0 : base.Int):
      %z.0 : base.Bool = core.eq(%n.0, 0)
      branch(%z.0) ^done.0() ^step.0()
    done.0():
      ret(true)
    step.0():
      %m.0 : base.Int = core.sub(%n.0, 1)
      %r.0 : base.Bool = base.callCode[[base.Int], base.Bool](@toy.odd, %m.0)
      ret(%r.0)
  }
  func @toy.odd(%n.0 : base.Int) -> base.Bool {
    entry.0(%n.0 : base.Int):
      %z.0 : base.Bool = core.eq(%n.0, 0)
      branch(%z.0) ^done.0() ^step.0()
    done.0():
      ret(false)
    step.0():
      %m.0 : base.Int = core.sub(%n.0, 1)
      %r.0 : base.Bool = base.callCode[[base.Int], base.Bool](@toy.even, %m.0)
      ret(%r.0)
  }
}"

/-- `a`, which calls nothing; `b`, which calls `c`; and `c`, `d` and `e`, each of which calls
the next, `e` calling `c`. -/
private def pastAPath :=
  let calling (f g : String) := s!"  func @toy.{f}(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.{g}, %n.0)
      ret(%r.0)
  }
"
  "module toy {
  func @toy.a(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      ret(%n.0)
  }
" ++ calling "b" "c" ++ calling "c" "d" ++ calling "d" "e" ++ calling "e" "c" ++ "}"

/--
info: .toy.f: the calls @.toy.f → @.toy.f form a cycle, and the stage does not declare that the module's functions count the depth of their calls
.toy.even: the calls @.toy.even → @.toy.odd → @.toy.even form a cycle, and the stage does not declare that the module's functions count the depth of their calls
.toy.c: the calls @.toy.c → @.toy.d → @.toy.e → @.toy.c form a cycle, and the stage does not declare that the module's functions count the depth of their calls
-/
#guard_msgs in
#eval do
  twins (verdict recursive) (verdict recursive (countsDepth := true)) (.callCycle [nm ["toy", "f"]])
  twins (verdict callEachOther) (verdict callEachOther (countsDepth := true))
    (.callCycle [nm ["toy", "even"], nm ["toy", "odd"]])
  twins (verdict pastAPath) (verdict pastAPath (countsDepth := true))
    (.callCycle [nm ["toy", "c"], nm ["toy", "d"], nm ["toy", "e"]])

-- A pass declares that the functions of `plain` count their depth; a later pass appends `added`,
-- which calls itself and does not count its depth, and its stage, made as a pass makes one, says
-- nothing of the declaration: refused.  Twin: the later pass keeping the declaration.
/--
info: .toy.added: the calls @.toy.added → @.toy.added form a cycle, and the stage does not declare that the module's functions count the depth of their calls
-/
#guard_msgs in
#eval twins (verdictAfter plain plainAdded true fun s m h => s.next m h)
  (verdictAfter plain plainAdded true fun s m h => s.next m h (keepsDepth := true))
  (.callCycle [nm ["toy", "added"]])

-- The later pass keeps a declaration the stage before it does not make: refused.  Twin: the stage
-- before it making the declaration.
/--
info: .toy.added: the calls @.toy.added → @.toy.added form a cycle, and the stage does not declare that the module's functions count the depth of their calls
-/
#guard_msgs in
#eval twins (verdictAfter plain plainAdded false fun s m h => s.next m h (keepsDepth := true))
  (verdictAfter plain plainAdded true fun s m h => s.next m h (keepsDepth := true))
  (.callCycle [nm ["toy", "added"]])

/-- `main`, which calls `f`, and `f`, which calls nothing. -/
private def callsOnce := "module toy {
  func @toy.main() -> base.Int {
    entry.0():
      %x.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.f, 1)
      ret(%x.0)
  }
  func @toy.f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      ret(%n.0)
  }
}"

-- The search's answer that there is no cycle is checked: its own order of `callsOnce`, `f` then
-- `main`, passes; one that puts `main` before `f`, which it calls, is refused at the module.
/--
info: none
.toy: the search for a cycle of calls found none, but its order of the functions fails the check that each comes once and after every function it calls, and the stage does not declare that the module's functions count the depth of their calls
-/
#guard_msgs in
#eval do
  let .ok m ← Module.read CoreToy.env callsOnce "toy.dyn" | throw (IO.userError "unread")
  let g := Convert.callGraph m.raw
  let shown (found : Body.CycleSearch) : String :=
    match Convert.recursionGiven? m.raw g found with
    | some (f, r) => s!"{f.escaped}: {r.text}"
    | none => "none"
  IO.println (shown (Body.findCycle g))
  IO.println (shown (.order #[0, 1]))

/-- info: .toy.f:.entry#0:1: a float literal has no Core form -/
#guard_msgs in
#eval twins (verdict "module toy {
  func @toy.f() -> base.Float64 {
    entry.0():
      %x.0 : base.Float64 = const 1.5
      ret(%x.0)
  }
}") (verdict "module toy {
  func @toy.f(%x.0 : base.Float64) -> base.Float64 {
    entry.0(%x.0 : base.Float64):
      ret(%x.0)
  }
}") .floatLiteral

/-- `f m k`, what the map `m`, keyed by `key`, holds at `k`; or (`local`) `f k`, what a chosen
map holds at `k` after `1` is written there. -/
private def floatKeyed (key : String) («local» : Bool) : String :=
  let map := s!"core.Map({key}, base.Int)"
  if «local» then s!"module toy \{
  func @toy.f(%k.0 : {key}) -> base.Int \{
    entry.0(%k.0 : {key}):
      %m.0 : {map} = core.choose[{map}]
      %w.0 : {map} = core.mapUpdate[{key}, base.Int](%m.0, %k.0, 1)
      %v.0 : base.Int = core.mapSelect[{key}, base.Int](%w.0, %k.0)
      ret(%v.0)
  }
}" else s!"module toy \{
  func @toy.f(%m.0 : {map}, %k.0 : {key}) -> base.Int \{
    entry.0(%m.0 : {map}, %k.0 : {key}):
      %v.0 : base.Int = core.mapSelect[{key}, base.Int](%m.0, %k.0)
      ret(%v.0)
  }
}"

-- A map keyed by floats, whose keys Dyn compares by `==` and Core by identity, is refused in a
-- signature and as a value: written at a NaN and read there, Dyn's map has no entry and Core's
-- does.  Twins: the same keyed by the integers.
/--
info: .toy.f: a parameter, the result or a state variable of the function has a type that holds a map keyed by a type that holds a Float64, whose keys Dyn compares by == and Core by identity
.toy.f:.entry#0:0: %.m#0 has a type that holds a map keyed by a type that holds a Float64, whose keys Dyn compares by ==, which no NaN satisfies, and Core by identity
-/
#guard_msgs in
#eval do
  twins (verdict (floatKeyed "base.Float64" false)) (verdict (floatKeyed "base.Int" false))
    .floatKeySignature
  twins (verdict (floatKeyed "base.Float64" true)) (verdict (floatKeyed "base.Int" true))
    (.floatKeyValue (val "m" 0))

/-- `f` returns the one-character string literal of the code point `cp`. -/
private def stringLit (cp : Nat) : String := s!"module toy \{
  func @toy.f() -> base.String \{
    entry.0():
      %x.0 : base.String = const \"{String.singleton (Char.ofNat cp)}\"
      ret(%x.0)
  }
}"

/-- info: .toy.f:.entry#0:0: a string literal has a code point a Core string cannot hold -/
#guard_msgs in
#eval twins (verdict (stringLit 0x30000)) (verdict (stringLit 0x2FFFF)) .stringLiteral

/-- `f` holds the one-character string literal of the code point `cp` and returns its parameter. -/
private def unusedStringLit (cp : Nat) : String := s!"module toy \{
  func @toy.f(%y.0 : base.Int) -> base.Int \{
    entry.0(%y.0 : base.Int):
      %x.1 : base.String = const \"{String.singleton (Char.ofNat cp)}\"
      ret(%y.0)
  }
}"

/-- info: .toy.f:.entry#0:0: a string literal has a code point a Core string cannot hold -/
#guard_msgs in
#eval twins (verdict (unusedStringLit 0x30000)) (verdict (unusedStringLit 0x2FFFF)) .stringLiteral

/-- `g`, and `f`, which ends in `tail` after taking `g`'s code constant. -/
private def code (ret tail : String) := s!"module toy \{
  func @toy.g(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.f() -> {ret} \{
    entry.0():
      %p.0 : base.Fn([base.Int], base.Int) = const @toy.g
{tail}  }
}"

/-- info: .toy.f:.entry#0:1: the code pointer @.toy.g is used as a value -/
#guard_msgs in
#eval twins (verdict (code "base.Bool" "      %b.0 : base.Bool = core.same[base.Fn([base.Int], base.Int)](%p.0, %p.0)
      ret(%b.0)\n"))
  (verdict (code "base.Int" "      %y.0 : base.Int = base.callCode[[base.Int], base.Int](%p.0, 1)
      ret(%y.0)\n"))
  (.codeAsValue (nm ["toy", "g"]))

/-- `g`, and `f`, which takes `g`'s code constant and returns `true`, in its `requires` clause if
`inClause`, else in its body, offered as definable. -/
private def codeTaken (inClause : Bool) := s!"module toy \{
  func @toy.g(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.f() -> base.Bool
{if inClause then "    requires {
      pre.0():
        %p.0 : base.Fn([base.Int], base.Int) = const @toy.g
        ret(true)
    }
" else ""}    \{
    entry.0():
{if inClause then "" else "      %p.0 : base.Fn([base.Int], base.Int) = const @toy.g\n"}      ret(true)
  }
}"

-- A code constant no call reads, in a contract, is refused where it is: a contract applies no
-- function by its code; in a definition's body it converts.
/--
info: .toy.f:.pre#0:0: a region of the contract or of a loop invariant takes the code pointer @.toy.g, which neither calls nor holds one
-/
#guard_msgs in
#eval twins (verdict (codeTaken true)) (verdict (codeTaken false) (definable := ["f"]))
  (.codeInContract (nm ["toy", "g"]))

/-- `g`, and `f`, which compares `g`'s code constant with itself if `code`, else a literal, in its
`requires` clause (`place = 0`), its body (`1`) or a binder's body in it (`2`). -/
private def codeCompared (place : Nat) (code : Bool) : String :=
  let cmp (pad : String) := if code then s!"{pad}%p.0 : base.Fn([base.Int], base.Int) = const @toy.g
{pad}%q.0 : base.Bool = core.same[base.Fn([base.Int], base.Int)](%p.0, %p.0)\n"
    else s!"{pad}%p.0 : base.Int = const 1\n{pad}%q.0 : base.Bool = core.same[base.Int](%p.0, %p.0)\n"
  let body := match place with
    | 0 => "      ret(true)\n"
    | 1 => cmp "      " ++ "      ret(%q.0)\n"
    | _ => s!"      %a.0 : base.Bool = core.forallInt \{
        b.0(%i.0 : base.Int):
{cmp "          "}          ret(%q.0)
      }
      ret(%a.0)\n"
  s!"module toy \{
  func @toy.g(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.f() -> base.Bool
{if place == 0 then s!"    requires \{\n      pre.0():\n{cmp "        "}        ret(%q.0)\n    }\n" else ""}    \{
    entry.0():
{body}  }
}"

-- A code constant read as a value is refused for what reads it before the pivot is built: in a
-- clause, in a definable function's body (which is a procedure's then), in a binder's body.
/--
info: .toy.f:.pre#0:0: a region of the contract or of a loop invariant takes the code pointer @.toy.g, which neither calls nor holds one
.toy.f:.entry#0:1: the code pointer @.toy.g is used as a value
.toy.f:.b#0:0: a binder's body takes the code pointer @.toy.g, which neither calls nor holds one
-/
#guard_msgs in
#eval do
  for (place, reason) in [(0, Convert.Reason.codeInContract (nm ["toy", "g"])),
      (1, .codeAsValue (nm ["toy", "g"])), (2, .codeInBinder (nm ["toy", "g"]))] do
    twins (verdict (codeCompared place true) (definable := ["f"]))
      (verdict (codeCompared place false) (definable := ["f"])) reason

/-- A quantifier over the integers whose body compares `what` with itself. -/
private def underBinder (what : String) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Bool \{
    entry.0(%x.0 : base.Int):
      %c.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)
      %all.0 : base.Bool = core.forallInt \{
        body.0(%i.0 : base.Int):
{what}          ret(%s.0)
      }
      ret(%all.0)
  }
}"

/-- info: .toy.f:.body#0:0: the cell %.c#0 is used as a value -/
#guard_msgs in
#eval twins
  (verdict (underBinder "          %s.0 : base.Bool = core.same[base.Ref(base.Int)](%c.0, %c.0)\n"))
  (verdict (underBinder "          %v.0 : base.Int = base.refGet[base.Int](%c.0)
          %s.0 : base.Bool = core.same[base.Int](%v.0, %v.0)\n"))
  (.cellAsValue (val "c" 0))

/-- A call of an extern returning a `core.Cell`, `before` the block it is in. -/
private def cellCall (before : String) := s!"module toy \{
  extern func @toy.mk(%x.0 : base.Int) -> core.Cell
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
{before}      %c.0 : core.Cell = base.callCode[[base.Int], core.Cell](@toy.mk, %x.0)
      ret(%x.0)
  }
}"

/-- The toy policy with a global of a reference type, which has no initial value. -/
private def cellGlobal : Core.Policy :=
  { toyPolicy with globals := toyPolicy.globals.push { name := "held", type := .app (nm ["core", "Cell"]) #[] } }

/--
info: .toy: no default value for a local of type $dyn.type.core.Cell
converted
converted
-/
#guard_msgs in
#eval do
  twins (verdict (cellCall "") cellGlobal) (verdict (cellCall ""))
    (.noDefault (.tcons (CoreTypes.typeName (nm ["core", "Cell"])) []))
  IO.println (← verdict (cellCall ""))
  IO.println (← verdict (cellCall "      jump ^call.0()\n    call.0():\n"))

/-- info: .toy.f:.entry#0:0: .core.heapGet_Cell_value has no Core form -/
#guard_msgs in
#eval twins (verdict "module toy {
  func @toy.f(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}") (verdict "module toy {
  func @toy.f(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
      ret(%v.0)
  }
}") (.noCoreForm (nm ["core", "heapGet_Cell_value"]))

/-- `g`, and `f`, which calls `callee` with its integer, taking a code pointer `%h.0` as well
when `handle`. -/
private def callOf (callee : String) (handle : Bool) :=
  let h := if handle then "%h.0 : base.Fn([base.Int], base.Int), " else ""
  s!"module toy \{
  func @toy.g(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.f({h}%x.0 : base.Int) -> base.Int \{
    entry.0({h}%x.0 : base.Int):
      %y.0 : base.Int = base.callCode[[base.Int], base.Int]({callee}, %x.0)
      ret(%y.0)
  }
}"

-- A code pointer that is not a code constant is a parameter's, which the signature refuses
-- first, so no accepted module has an indirect call.
/-- info: .toy.f: a parameter, the result or a state variable of the function has a type that holds a cell or a code pointer -/
#guard_msgs in
#eval twins (verdict (callOf "%h.0" true)) (verdict (callOf "@toy.g" false)) .handleSignature

/-! ## Where an operation may stand -/

/-- info: .toy.f:.entry#0:0: .core.callState reads the state at the call, which only an `ensures` clause has -/
#guard_msgs in
#eval twins (verdict "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %s.0 : base.Unit = core.callState
      ret(%x.0)
  }
}") (verdict plain) (.atCallOutsideEnsures Core.Vocab.callState.name)

/-- An extern making a cell, whose `free ensures` clause says its field is `0`: read at the call
if `atCall`, else after it. -/
private def made (atCall : Bool) : String :=
  let (open_, close) := if atCall then
      ("%cs.0 : base.Unit = core.callState\n      ",
       "%w.0 : base.Int = core.atCall[base.Int](%v.0)\n      ")
    else ("", "%w.0 : base.Int = core.add(%v.0, 0)\n      ")
  s!"module toy \{
  extern func @toy.make() -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
      {open_}%m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %r.0)
      {close}%ok.0 : base.Bool = core.eq(%w.0, 0)
      ret(%ok.0)
    }
}"

/--
info: .toy.make:.post#0:2: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
-/
#guard_msgs in
#eval twins (verdict (made true)) (verdict (made false))
  (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))

/-- An extern whose `free ensures` clause reads, at the call, the field of the cell `ks` holds at a
key that a binder over the integers makes of `held`: the call's result or a parameter, returned, or
(`branched`) a branch on it returning `true` or `false`. -/
private def binderKey (held : String) (branched : Bool := false) : String := s!"module toy \{
  extern func @toy.pick(%ks.0 : core.Map(base.Bool, core.Cell), %b.0 : base.Bool) -> base.Bool
    free ensures \{
      post.0(%r.0 : base.Bool):
      %q.0 : base.Bool = core.forallInt \{
        every.0(%i.0 : base.Int):
          {if branched then s!"branch({held}) ^t.0() ^f.0()
        t.0():
          ret(true)
        f.0():
          ret(false)" else s!"ret({held})"}
      }
      %c.0 : core.Cell = core.mapSelect[base.Bool, core.Cell](%ks.0, %q.0)
      %cs.0 : base.Unit = core.callState
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
      %w.0 : base.Int = core.atCall[base.Int](%v.0)
      %ok.0 : base.Bool = core.eq(%w.0, 0)
      ret(%ok.0)
    }
}"

-- A binder's value is built from what its body returns and the conditions that select a return:
-- a key it makes of the call's result is refused, returned or branched on; of a parameter it
-- converts.
/--
info: .toy.pick:.post#0:4: .core.mapSelect reads a map of the state at the call at %.c#0, which may name an object that state does not have
.toy.pick:.post#0:4: .core.mapSelect reads a map of the state at the call at %.c#0, which may name an object that state does not have
-/
#guard_msgs in
#eval do
  twins (verdict (binderKey "%r.0")) (verdict (binderKey "%b.0"))
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "c" 0))
  twins (verdict (binderKey "%r.0" true)) (verdict (binderKey "%b.0" true))
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "c" 0))

/-- An extern whose `free ensures` clause reads, under a binder over `i`, the field's map at the call
at the cell `ks` holds at a key: `i < 0`, or the value of an inner binder over `j` whose body is
`inner`. -/
private def indexKey (inner : Option String) : String :=
  let key := match inner with
    | none => "%n.0 : base.Bool = core.lt(%i.0, 0)"
    | some lt => s!"%n.0 : base.Bool = core.forallInt \{
            inner.0(%j.0 : base.Int):
              %l.0 : base.Bool = core.lt({lt}, 0)
              ret(%l.0)
          }"
  s!"module toy \{
  extern func @toy.pick(%ks.0 : core.Map(base.Bool, core.Cell)) -> base.Bool
    free ensures \{
      post.0(%r.0 : base.Bool):
      %cs.0 : base.Unit = core.callState
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %was.0 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%m.0)
      %q.0 : base.Bool = core.forallInt \{
        every.0(%i.0 : base.Int):
          {key}
          %c.0 : core.Cell = core.mapSelect[base.Bool, core.Cell](%ks.0, %n.0)
          %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%was.0, %c.0)
          %ok.0 : base.Bool = core.ge(%v.0, 0)
          ret(%ok.0)
      }
      ret(%q.0)
    }
}"

-- A key built from a quantifier's index ranges over objects not yet made: refused of the map at
-- the call, whether `i < 0` is written in `i`'s body or in an inner binder's over `j`; the inner
-- binder's value built of its own index alone, `j < 0`, converts.
/--
info: .toy.pick:.every#0:3: .core.mapSelect observes %.was#0 whole, a map of the state at the call or a frozen one, at objects not yet made
.toy.pick:.every#0:2: .core.mapSelect observes %.was#0 whole, a map of the state at the call or a frozen one, at objects not yet made
-/
#guard_msgs in
#eval do
  twins (verdict (indexKey none)) (verdict (indexKey (some "%j.0")))
    (.wholeMap Core.Vocab.mapSelect.name (val "was" 0))
  twins (verdict (indexKey (some "%i.0"))) (verdict (indexKey (some "%j.0")))
    (.wholeMap Core.Vocab.mapSelect.name (val "was" 0))

/-- An extern whose `free ensures` clause opens and closes the state at the call, with a cell
made in between (`alloc`) or not: a cell read there would be read at its current value where the
contract semantics reads the call's. -/
private def cellBracketed (alloc : Bool) : String :=
  let cell := if alloc then
      "%z.0 : base.Int = const 0\n        %c.0 : base.Ref(base.Int) = base.refNew[base.Int](%z.0)\n        "
    else ""
  s!"module toy \{
  extern func @toy.f() -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %cs.0 : base.Unit = core.callState
        {cell}%t.0 : base.Bool = const true
        %w.0 : base.Bool = core.atCall[base.Bool](%t.0)
        ret(%w.0)
    }
}"

/-- info: .toy.f:.post#0:2: .base.refNew is a cell operation inside a reading of the state at the call, whose cells the conversion does not keep -/
#guard_msgs in
#eval twins (verdict (cellBracketed true)) (verdict (cellBracketed false))
  (.cellAtCall Base.refNew.name)

/-- An extern whose `free ensures` clause closes the state at the call around the field's map,
then reads it at `cell`: the call's result `%r.0`, which that state does not have, or its
parameter `%c.0`, which it does. -/
private def snapshot (cell : String) : String := s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %old.0 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%m.0)
        %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%old.0, {cell})
        %ok.0 : base.Bool = core.eq(%v.0, 0)
        ret(%ok.0)
    }
}"

/--
info: .toy.make:.post#0:3: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
-/
#guard_msgs in
#eval twins (verdict (snapshot "%r.0")) (verdict (snapshot "%c.0"))
  (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))

/-- The toy policy with the field of a `Cell` frozen: the module writes it only where it makes
the cell, and a call of an extern writes its map as any field's. -/
private def frozenCell : Core.Policy :=
  { toyPolicy with objects := toyPolicy.objects.map fun o =>
      if o.name == "Cell" then { o with frozen := #["value"] } else o }

-- The frozen field read at the call at the cell the call makes, the window closed around the
-- map or the read inside it; twins: at the parameter's cell, and after the call.
/--
info: .toy.make:.post#0:3: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.post#0:2: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
-/
#guard_msgs in
#eval do
  twins (verdict (snapshot "%r.0") frozenCell) (verdict (snapshot "%c.0") frozenCell)
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))
  twins (verdict (made true) frozenCell) (verdict (made false) frozenCell)
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))

/-- `frozenCell` with its global, `count`, frozen too. -/
private def frozenBoth : Core.Policy :=
  { frozenCell with globals := toyPolicy.globals.map fun g => { g with frozen := true } }

/-- An extern `make` without a frame, which may make a cell; `main` calls it and ensures what the
cell's field held at the call; `top` calls `main`. -/
private def frozenCalls := "module toy {
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
  func @toy.main(%c.0 : core.Cell) -> core.Cell
    ensures {
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
        %w.0 : base.Int = core.atCall[base.Int](%v.0)
        %ok.0 : base.Bool = core.ge(%w.0, 0)
        ret(%ok.0)
    } {
    entry.0(%c.0 : core.Cell):
      %d.0 : core.Cell = base.callCode[[core.Cell], core.Cell](@toy.make, %c.0)
      ret(%d.0)
  }
  func @toy.top(%c.0 : core.Cell) -> core.Cell {
    entry.0(%c.0 : core.Cell):
      %d.0 : core.Cell = base.callCode[[core.Cell], core.Cell](@toy.main, %c.0)
      ret(%d.0)
  }
}"

-- A call of an extern without a frame writes every field's map, a frozen one included, since it
-- may make an object, and keeps the frozen global: each caller, the transitive one too, takes the
-- field's map `inout` and the global as an input, and a clause reads the map at the call as `old`.
/-- info: procedure |.toy.make| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), $dyn.state.count : int, out result : $dyn.type.core.Cell)
procedure |.toy.main| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), $dyn.state.count : int, out result : $dyn.type.core.Cell)
ensures [|.toy.main!property@ensures.0|]: int.ge((old $dyn.state.Cell_value)[|.c#0|], 0);
call |.toy.make|(|.c#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, $dyn.state.count, out |.d#0|);
procedure |.toy.top| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), $dyn.state.count : int, out result : $dyn.type.core.Cell)
call |.toy.main|(|.c#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, $dyn.state.count, out |.d#0|); -/
#guard_msgs in
#eval show IO Unit from do
  let _ : Core.Target CoreToy.env := ⟨frozenBoth, ⟨⟩⟩
  let m ← match ← Module.read CoreToy.env frozenCalls "toy.dyn" with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"does not read: {e}")
  if h : DemotedUnder Core.keepsRegions m.raw then
    match Lower.toCore (.first m h) with
    | .error e => IO.println e
    | .ok c =>
      for l in (toString c.program).splitOn "\n" do
        let t := l.trimAscii.toString
        if ["procedure", "call", "ensures"].any (t.startsWith ·) then IO.println t
  else IO.println "not demoted"

/-- The constant map of the counter at the call, read at `key`. -/
private def constantAt (key : String) : String :=
  s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %n.0 : base.Int = core.varGet_count
        %m.0 : core.Map(core.Cell, base.Int) = core.mapConst_Cell[base.Int](%n.0)
        %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, {key})
        %w.0 : base.Int = core.atCall[base.Int](%v.0)
        %ok.0 : base.Bool = core.eq(%w.0, 0)
        ret(%ok.0)
    }
}"

-- Conservative on purpose: a map built from the state at the call, the constant map of the
-- counter at the call too, though it has every entry, is read only at a key built from
-- parameters, literals and that state; at the parameter it converts.
/--
info: .toy.make:.post#0:3: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
-/
#guard_msgs in
#eval twins (verdict (constantAt "%r.0")) (verdict (constantAt "%c.0"))
  (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))

/-- The field's map at the call, closed around it, read at `key`, which may be built after the
window from the state after the call. -/
private def afterCall (key : String) : String := s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %was.0 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%m.0)
        %n.0 : base.Int = core.varGet_count
        %k.0 : core.Cell = core.refCell(%n.0)
        %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%was.0, {key})
        %ok.0 : base.Bool = core.eq(%v.0, 0)
        ret(%ok.0)
    }
}"

-- A key built from the state after the call, which may name an object the call made: refused;
-- at the parameter it converts.  (No state of the toy holds a reference, and a policy whose
-- global does has no initial value for it, so the key is an address made into one.)
/--
info: .toy.make:.post#0:5: .core.mapSelect reads a map of the state at the call at %.k#0, which may name an object that state does not have
-/
#guard_msgs in
#eval twins (verdict (afterCall "%k.0") frozenCell) (verdict (afterCall "%c.0") frozenCell)
  (.atCallReadsFresh Core.Vocab.mapSelect.name (val "k" 0))

/-- An extern's free `ensures` that every cell allocated before the call keeps its field at
`cell`: the field's map after the call and at the call read at `cell`, under the quantifier over
the addresses below the counter at the call, as Thread would state it of a frozen field. -/
private def keptBefore (cell : String) : String := s!"module toy \{
  extern func @toy.touch(%c.0 : core.Cell) -> base.Unit
    free ensures \{
      post.0(%r.0 : base.Unit):
        %cs.0 : base.Unit = core.callState
        %n.0 : base.Int = core.varGet_next
        %n.1 : base.Int = core.atCall[base.Int](%n.0)
        %cs.1 : base.Unit = core.callState
        %was.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %was.1 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%was.0)
        %now.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %all.0 : base.Bool = core.forallInt \{
          every.0(%index.0 : base.Int):
            %from.0 : base.Bool = core.le(0, %index.0)
            %under.0 : base.Bool = core.lt(%index.0, %n.1)
            %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
            %ref.0 : core.Cell = core.refCell(%index.0)
            %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%now.0, {cell})
            %b.0 : base.Int = core.mapSelect[core.Cell, base.Int](%was.1, {cell})
            %same.0 : base.Bool = core.same[base.Int](%a.0, %b.0)
            %later.0 : base.Bool = core.boolNot(%allocated.0)
            %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
            ret(%kept.0)
        }
        ret(%all.0)
    }
}"

-- So a frozen field kept at every cell that exists cannot be an extern's clause: the map at the
-- call read at the reference made of the quantifier's index is refused, though the index is below
-- the counter at the call, and so, under the frozen field, is the map after the call; at the
-- parameter's cell it converts.  Thread states it after each call instead (`ThreadTest`).
/--
info: .toy.touch:.every#0:6: .core.mapSelect reads a map of the state at the call at %.ref#0, which may name an object that state does not have
.toy.touch:.every#0:5: .core.mapSelect observes %.now#0 whole, a map of the state at the call or a frozen one, at objects not yet made
-/
#guard_msgs in
#eval do
  twins (verdict (keptBefore "%ref.0")) (verdict (keptBefore "%c.0"))
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "ref" 0))
  twins (verdict (keptBefore "%ref.0") frozenCell) (verdict (keptBefore "%c.0") frozenCell)
    (.wholeMap Core.Vocab.mapSelect.name (val "now" 0))

/-- An extern whose clause compares `lhs` and `rhs`, each built after `%cs.0` opens the state at
the call; `%was.0` is the field's map at the call and `%now.0` after it. -/
private def compared (lhs rhs : String) : String := s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %was.0 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%m.0)
        %now.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %zero.0 : core.Map(core.Cell, base.Int) = core.mapConst_Cell[base.Int](0)
        %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%was.0, %c.0)
        %b.0 : base.Int = core.mapSelect[core.Cell, base.Int](%now.0, %c.0)
        %ok.0 : base.Bool = core.same[{if lhs.startsWith "%a" then "base.Int" else "core.Map(core.Cell, base.Int)"}]({lhs}, {rhs})
        ret(%ok.0)
    }
}"

-- An equality observes a map at every key: refused of the map at the call, and, under the frozen
-- field, of the current map too, conservatively; the field compared at the parameter converts,
-- and so does the current map where it is not frozen.
/--
info: .toy.make:.post#0:8: .core.same observes %.was#0 whole, a map of the state at the call or a frozen one, at objects not yet made
.toy.make:.post#0:8: .core.same observes %.now#0 whole, a map of the state at the call or a frozen one, at objects not yet made
-/
#guard_msgs in
#eval do
  twins (verdict (compared "%was.0" "%now.0")) (verdict (compared "%a.0" "%b.0"))
    (.wholeMap Core.Vocab.same.name (val "was" 0))
  twins (verdict (compared "%now.0" "%zero.0") frozenCell) (verdict (compared "%now.0" "%zero.0"))
    (.wholeMap Core.Vocab.same.name (val "now" 0))

/-- An extern whose clause reads or updates the map parameter `%o.0`, whose keys are maps, at
`key`: `%was.0`, the field's map at the call, `%now.0` after it, or `%zero.0`, a constant map. -/
private def keyed (key : String) (update : Bool := false) : String :=
  let o := "core.Map(core.Cell, base.Int), base.Bool"
  let use := if update then
      s!"%o.1 : core.Map({o}) = core.mapUpdate[{o}](%o.0, {key}, true)
        %b.0 : base.Bool = core.mapSelect[{o}](%o.1, %zero.0)"
    else s!"%b.0 : base.Bool = core.mapSelect[{o}](%o.0, {key})"
  s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell, %o.0 : core.Map({o})) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %was.0 : core.Map(core.Cell, base.Int) = core.atCall[core.Map(core.Cell, base.Int)](%m.0)
        %now.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
        %zero.0 : core.Map(core.Cell, base.Int) = core.mapConst_Cell[base.Int](0)
        {use}
        ret(%b.0)
    }
}"

-- A key is compared with every other key, so a map read or an update at a key observes that key
-- whole: refused of the field's map at the call, and of the current one under the frozen
-- field; the parameter read at a constant map converts.
/--
info: .toy.make:.post#0:6: .core.mapSelect observes %.was#0 whole, a map of the state at the call or a frozen one, at objects not yet made
.toy.make:.post#0:6: .core.mapSelect observes %.now#0 whole, a map of the state at the call or a frozen one, at objects not yet made
.toy.make:.post#0:7: .core.mapUpdate observes %.was#0 whole, a map of the state at the call or a frozen one, at objects not yet made
.toy.make:.post#0:7: .core.mapUpdate observes %.now#0 whole, a map of the state at the call or a frozen one, at objects not yet made
-/
#guard_msgs in
#eval do
  twins (verdict (keyed "%was.0")) (verdict (keyed "%zero.0"))
    (.wholeMap Core.Vocab.mapSelect.name (val "was" 0))
  twins (verdict (keyed "%now.0") frozenCell) (verdict (keyed "%zero.0") frozenCell)
    (.wholeMap Core.Vocab.mapSelect.name (val "now" 0))
  twins (verdict (keyed "%was.0" (update := true))) (verdict (keyed "%zero.0" (update := true)))
    (.wholeMap Core.Vocab.mapUpdate.name (val "was" 0))
  twins (verdict (keyed "%now.0" (update := true)) frozenCell)
    (verdict (keyed "%zero.0" (update := true)) frozenCell)
    (.wholeMap Core.Vocab.mapUpdate.name (val "now" 0))

/-- An extern whose clause, under the frozen field, makes `%m.9` from the field's map at the
call by `steps`, then reads it at `key`: a map built from the state at the call is read only at a
key built from parameters, literals and that state, whatever it went through. -/
private def laundered (steps key : String) : String := s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
{steps}        %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.9, {key})
        %w.0 : base.Int = core.atCall[base.Int](%v.0)
        %ok.0 : base.Bool = core.eq(%w.0, 0)
        ret(%ok.0)
    }
}"

/-- The ways a map of the state at the call goes: into a map of maps and out by a read at the
parameter, into a sequence and out, through `mapUpdate`, as a block's argument, and through a
join with a constant map. -/
private def launderings : List String := [
  "        %mm.0 : core.Map(core.Cell, core.Map(core.Cell, base.Int)) = core.mapConst_Cell[core.Map(core.Cell, base.Int)](%m.0)
        %m.9 : core.Map(core.Cell, base.Int) = core.mapSelect[core.Cell, core.Map(core.Cell, base.Int)](%mm.0, %c.0)\n",
  "        %s.0 : base.Sequence(core.Map(core.Cell, base.Int)) = core.seqEmpty[core.Map(core.Cell, base.Int)]
        %s.1 : base.Sequence(core.Map(core.Cell, base.Int)) = core.seqBuild[core.Map(core.Cell, base.Int)](%s.0, %m.0)
        %m.9 : core.Map(core.Cell, base.Int) = core.seqSelect[core.Map(core.Cell, base.Int)](%s.1, 0)\n",
  "        %m.9 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%m.0, %c.0, 1)\n",
  "        jump ^last.0(%m.0)
      last.0(%m.9 : core.Map(core.Cell, base.Int)):\n",
  "        %p.0 : base.Bool = core.eq(0, 0)
        branch(%p.0) ^one.0() ^two.0()
      one.0():
        jump ^last.0(%m.0)
      two.0():
        %e.0 : core.Map(core.Cell, base.Int) = core.mapConst_Cell[base.Int](0)
        jump ^last.0(%e.0)
      last.0(%m.9 : core.Map(core.Cell, base.Int)):\n"]

-- Each refused at the call's result, and each converts at the parameter.
/--
info: .toy.make:.post#0:4: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.post#0:6: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.post#0:4: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.last#0:0: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.last#0:0: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
-/
#guard_msgs in
#eval do
  for steps in launderings do
    twins (verdict (laundered steps "%r.0") frozenCell) (verdict (laundered steps "%c.0") frozenCell)
      (.atCallReadsFresh Core.Vocab.mapSelect.name (val "r" 0))

-- A key made from an address, the counter at the call's, names the object the call makes first:
-- refused, and the parameter's twin converts.
/--
info: .toy.make:.post#0:6: .core.mapSelect reads a map of the state at the call at %.k#0, which may name an object that state does not have
-/
#guard_msgs in
#eval
  let steps := "        %n.0 : base.Int = core.varGet_next
        %k.0 : core.Cell = core.refCell(%n.0)
        %m.9 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%m.0, %c.0, 0)\n"
  twins (verdict (laundered steps "%k.0") frozenCell) (verdict (laundered steps "%c.0") frozenCell)
    (.atCallReadsFresh Core.Vocab.mapSelect.name (val "k" 0))

/-- A clause that opens the state at the call, then on one arm closes it before both arms reach
`both.0`: the join in two states.  The twin leaves it open on both. -/
private def uneven (close : String) : String := s!"module toy \{
  extern func @toy.bump(%p.0 : base.Bool, %q.0 : base.Bool) -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %cs.0 : base.Unit = core.callState
        branch(%p.0) ^both.0() ^side.0()
      side.0():
{close}        branch(%q.0) ^both.0() ^early.0()
      early.0():
        ret(true)
      both.0():
        %was.0 : base.Int = core.varGet_count
        %n.0 : base.Int = core.atCall[base.Int](%was.0)
        %ok.0 : base.Bool = core.eq(%n.0, %r.0)
        ret(%ok.0)
    }
}"

/--
info: .toy.bump:.both#0:0: ^.both#0 is reached in different states, at the call or after it, or closes the state at the call where it is not open
-/
#guard_msgs in
#eval twins (verdict (uneven "        %c.0 : base.Int = core.atCall[base.Int](0)\n"))
  (verdict (uneven "")) (.atCallUneven ⟨val "both" 0⟩)

/-- An extern whose `free ensures` clause reads a literal at the call, the state at the call
opened before it where `opened`. -/
private def bracketed (opened : Bool) : String := s!"module toy \{
  extern func @toy.f() -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
{if opened then "        %cs.0 : base.Unit = core.callState\n" else ""}        %z.0 : base.Int = const 0
        %w.0 : base.Int = core.atCall[base.Int](%z.0)
        %ok.0 : base.Bool = core.eq(%w.0, %r.0)
        ret(%ok.0)
    }
}"

-- Refused at the `core.atCall` that closes what is not open, the block's second instruction.
/--
info: .toy.f:.post#0:1: ^.post#0 is reached in different states, at the call or after it, or closes the state at the call where it is not open
-/
#guard_msgs in
#eval twins (verdict (bracketed false)) (verdict (bracketed true)) (.atCallUneven ⟨val "post" 0⟩)

/-- An extern returning a cell, whose clause reads it, or returning the integer itself. -/
private def cellResult (cell : Bool) : String :=
  let (type, get) := if cell then ("base.Ref(base.Int)",
      "%v.0 : base.Int = base.refGet[base.Int](%r.0)\n        ")
    else ("base.Int", "%v.0 : base.Int = core.add(%r.0, 0)\n        ")
  s!"module toy \{
  extern func @toy.cell() -> {type}
    free ensures \{
      post.0(%r.0 : {type}):
        {get}%ok.0 : base.Bool = core.eq(%v.0, 0)
        ret(%ok.0)
    }
}"

-- A cell no function makes is a parameter's or a result's, which the signature refuses first.
/-- info: .toy.cell: a parameter, the result or a state variable of the function has a type that holds a cell or a code pointer -/
#guard_msgs in
#eval twins (verdict (cellResult true)) (verdict (cellResult false)) .handleSignature

/-! ## The shape of a region read as an expression -/

/-- `f` with a quantifier over the integers whose region is `body`. -/
private def binder (body : String) : String := s!"module toy \{
  func @toy.f(%x.0 : base.Except(base.Int, base.Int)) -> base.Bool \{
    entry.0(%x.0 : base.Except(base.Int, base.Int)):
      %q.0 : base.Bool = core.forallInt \{
        q.0(%i.0 : base.Int):
{body}
      }
      ret(%q.0)
  }
}"

/-- A region with a cycle, or without it. -/
private def looping (back : String) : String := binder s!"          jump ^loop.0()
        loop.0():
          %cond.0 : base.Bool = core.eq(%i.0, 0)
          branch(%cond.0) ^{back}.0() ^done.0()
        done.0():
          ret(true)"

-- Refused at the branch whose edge closes the cycle, before the region is walked.
/--
info: .toy.f:.loop#0:2: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value
-/
#guard_msgs in
#eval twins (verdict (looping "loop")) (verdict (looping "done")) .regionShape

/-- A region that ends a block in a case of `base.Except`, or in a branch. -/
private def casing (case : Bool) : String := binder (if case then
  "          base.Except.case[base.Int, base.Int](%x.0) ^yes.0() ^no.0()
        yes.0(%y.0 : base.Int):
          ret(true)
        no.0(%e.0 : base.Int):
          ret(false)"
  else
  "          %c.0 : base.Bool = core.eq(%i.0, 0)
          branch(%c.0) ^yes.0() ^no.0()
        yes.0():
          ret(true)
        no.0():
          ret(false)")

/--
info: .toy.f:.q#0:0: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value
-/
#guard_msgs in
#eval twins (verdict (casing true)) (verdict (casing false)) .regionShape

/-- An extern whose `requires` clause returns `true` where `p` holds, and else enters a chain of
`n` blocks, each branching on `q` to the next on both arms, the last `unreachable`: no block of
the chain returns, and the `k`th is on `2 ^ k` paths. -/
private def chain (n : Nat) : String :=
  let link (k : Nat) := s!"      c.{k}():\n        branch(%q.0) ^c.{k + 1}() ^c.{k + 1}()\n"
  s!"module toy \{
  extern func @toy.f(%p.0 : base.Bool, %q.0 : base.Bool) -> base.Int
    requires \{
      pre.0():
        branch(%p.0) ^yes.0() ^c.0()
      yes.0():
        ret(true)
{String.join ((List.range n).map link)}      c.{n}():
        unreachable
    }
}"

-- Each block of the chain is read once: the chain of sixteen converts, its program less than
-- three times the chain of seven's.
/-- info: the chains of seven and sixteen convert, the longer's program less than three times the shorter's -/
#guard_msgs in
#eval show IO Unit from do
  let size (n : Nat) : IO Nat := do
    let .ok m ← read (chain n) | throw (.userError "does not read")
    match toCore m with
    | .ok c => return (toString c.program).length
    | .error e => throw (.userError s!"the chain of {n} is refused: {e}")
  let s₇ ← size 7
  let s₁₆ ← size 16
  unless s₁₆ < 3 * s₇ do
    throw (.userError s!"the chain of sixteen's program is {s₁₆} bytes, the chain of seven's {s₇}")
  IO.println "the chains of seven and sixteen convert, the longer's program less than three times the shorter's"

/-- An `ensures` clause with a quantifier whose body reads the state at the call by a
`base.old`, which has a successor, or reads it as the lowering leaves it. -/
private def oldUnder (old : Bool) : String :=
  let body := if old then "          %o.0 : base.Int = base.old[base.Int, base.Int] ^fail.0() {
            old.0():
              %e.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](0)
              ret(%e.0)
          }
          %ok.0 : base.Bool = core.eq(%o.0, %i.0)
          ret(%ok.0)
        fail.0(%exc.0 : base.Int):
          unreachable"
    else "          %ok.0 : base.Bool = core.eq(0, %i.0)
          ret(%ok.0)"
  s!"module toy \{
  extern func @toy.f() -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %q.0 : base.Bool = core.forallInt \{
          q.0(%i.0 : base.Int):
{body}
        }
        ret(%q.0)
    }
}"

/--
info: .toy.f:.q#0:0: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value
-/
#guard_msgs in
#eval twins (verdict (oldUnder true)) (verdict (oldUnder false)) .regionShape

/-- A quantifier whose trigger returns no value, every path of it ending in `unreachable`, or
returns its index. -/
private def triggered (valueless : Bool) : String := binder s!"          %ok.0 : base.Bool = core.ge(%i.0, 0)
          ret(%ok.0)
      } \{
        t.0(%j.0 : base.Int):
          {if valueless then "unreachable" else "ret(%j.0)"}"
  |>.replace "core.forallInt" "core.forallIntTrigger[base.Int]"

/--
info: .toy.f:.entry#0:0: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value
-/
#guard_msgs in
#eval twins (verdict (triggered true)) (verdict (triggered false)) .regionShape

/-- `yes`, which returns `true`, and `f`, a quantifier whose body is `body`, the code constant
of `yes` in the binder (`inner`) or in `f`'s own block. -/
private def callsIn (body : String) (inner : Bool) : String :=
  let yes := "%y.0 : base.Fn([base.Int], base.Bool) = const @toy.yes\n"
  s!"module toy \{
  func @toy.yes(%i.0 : base.Int) -> base.Bool \{
    entry.0(%i.0 : base.Int):
      ret(true)
  }
  func @toy.f() -> base.Bool \{
    entry.0():
      {if inner then "" else yes}      %q.0 : base.Bool = core.forallInt \{
        q.0(%i.1 : base.Int):
          {if inner then yes ++ "          " else ""}{body}
      }
      ret(%q.0)
  }
}"

private def callYes := "%b.0 : base.Bool = base.callCode[[base.Int], base.Bool](%y.0, %i.1)\n          ret(%b.0)"

-- A quantifier's body that calls a function with a definition is refused, wherever the code
-- constant is: the contract semantics reads the body as a region, which makes no call (so the
-- binder would be unsupported), where Core's quantifier applies the definition.  Its twins: the
-- body without the call, the code constant outside the binder (inside it, `codeInBinder`), and
-- the call only in a trigger, a pattern never run.
/--
info: .toy.f:.q#0:1: a quantifier's body calls a function, which a binder's region cannot
.toy.f:.p#0:0: a quantifier's body calls a function, which a binder's region cannot
.toy.f:.q#0:0: a quantifier's body calls a function, which a binder's region cannot
-/
#guard_msgs in
#eval do
  twins (verdict (callsIn callYes true) (definable := ["yes"]))
    (verdict (callsIn "ret(true)" false) (definable := ["yes"])) .callInBinder
  -- Two binders deep, as one.  (A definition has no quantifier: a function with one is no
  -- definition, `unfoldableGiven`, and stays a procedure.)
  let deep := "%inner.0 : base.Bool = core.forallInt {
            p.0(%j.1 : base.Int):
              %b.1 : base.Bool = base.callCode[[base.Int], base.Bool](%y.0, %j.1)
              ret(%b.1)
          }
          ret(%inner.0)"
  twins (verdict (callsIn deep true) (definable := ["yes"]))
    (verdict (callsIn "ret(true)" false) (definable := ["yes"])) .callInBinder
  twins (verdict (callsIn callYes false) (definable := ["yes"]))
    (verdict ((callsIn "ret(true)\n      } {\n        t.0(%j.0 : base.Int):\n          %b.0 : base.Bool = base.callCode[[base.Int], base.Bool](%y.0, %j.0)\n          ret(%b.0)" false).replace
      "core.forallInt" "core.forallIntTrigger[base.Bool]") (definable := ["yes"])) .callInBinder

-- A code constant no call reads, in a quantifier's body, is refused where it is, as in a
-- contract: a binder's body applies no function by its code.  In the function's own block it
-- converts.
/--
info: .toy.f:.q#0:0: a binder's body takes the code pointer @.toy.yes, which neither calls nor holds one
-/
#guard_msgs in
#eval twins (verdict (callsIn "ret(true)" true) (definable := ["yes"]))
  (verdict (callsIn "ret(true)" false) (definable := ["yes"])) (.codeInBinder (nm ["toy", "yes"]))

/-- `f`'s quantifier with the trigger region `trigger`, its body `true`. -/
private def withTrigger (trigger : String) : String :=
  (callsIn s!"ret(true)\n      } \{\n        t.0(%j.0 : base.Int):\n{trigger}" false).replace
    "%q.0 : base.Bool = core.forallInt" "%q.0 : base.Bool = core.forallIntTrigger[base.Bool]"

/-- A quantifier in another's trigger, its body taking a code pointer no call reads, or not. -/
private def triggerBinder (code : Bool) := withTrigger s!"          %inner.0 : base.Bool = core.forallInt \{
            p.0(%k.0 : base.Int):
{if code then "              %y.1 : base.Fn([base.Int], base.Bool) = const @toy.yes\n" else ""}              ret(true)
          }
          ret(%inner.0)"

-- The code pointer in the body of a binder in a trigger is refused as `codeInBinder` where it is.
-- Twin: the inner body without the code pointer.
/--
info: .toy.f:.p#0:0: a binder's body takes the code pointer @.toy.yes, which neither calls nor holds one
-/
#guard_msgs in
#eval twins (verdict (triggerBinder true) (definable := ["yes"]))
  (verdict (triggerBinder false) (definable := ["yes"]))
  (.codeInBinder (nm ["toy", "yes"]))

/-- A trigger's lines, indented by `pad`, that call `yes` through `%y.0`, the code constant in
`f`'s block, or (`held`) through `%y.1`, a code constant written beside the call. -/
private def triggerCall (held : Bool) (pad : String) : String :=
  let y := if held then "%y.1" else "%y.0"
  (if held then s!"{pad}%y.1 : base.Fn([base.Int], base.Bool) = const @toy.yes\n" else "") ++
    s!"{pad}%b.0 : base.Bool = base.callCode[[base.Int], base.Bool]({y}, %j.0)\n{pad}ret(%b.0)"

/-- `f`'s quantifier whose body is a quantifier with a trigger that calls `yes` (`triggerCall`). -/
private def callInInnerTrigger (held : Bool) : String :=
  callsIn s!"%inner.0 : base.Bool = core.forallIntTrigger[base.Bool] \{
            p.0(%k.0 : base.Int):
              ret(true)
          } \{
            t.0(%j.0 : base.Int):
{triggerCall held "              "}
          }
          ret(%inner.0)" false

-- As it stands, not as it should be: a call in the trigger of a binder in another binder's body
-- is refused as a write at the call, because the outer binder's check of its body looks into
-- every region below it, the inner trigger, a pattern never run, among them.  Twin: the same
-- trigger on the outer binder itself, which converts (`callInBinder`'s last twin).
/-- info: .toy.f:.t#0:0: .base.callCode is not an expression, so a contract cannot apply it -/
#guard_msgs in
#eval twins (verdict (callInInnerTrigger false) (definable := ["yes"]))
  (verdict (withTrigger (triggerCall false "          ")) (definable := ["yes"]))
  (.notExpression (nm ["base", "callCode"]))

-- As it stands, not as it should be: the same inner trigger, its code constant written beside the
-- call, is refused as `codeInBinder` at the constant, though a trigger is no body and the call
-- reads the constant: the outer binder's check of its body looks for a code constant before a
-- write, in the inner trigger too.  Twin: the same trigger on the outer binder itself, which
-- converts.
/--
info: .toy.f:.t#0:0: a binder's body takes the code pointer @.toy.yes, which neither calls nor holds one
-/
#guard_msgs in
#eval twins (verdict (callInInnerTrigger true) (definable := ["yes"]))
  (verdict (withTrigger (triggerCall true "          ")) (definable := ["yes"]))
  (.codeInBinder (nm ["toy", "yes"]))

-- A code pointer the outer binder's trigger reads as a value, as an operand or as what it returns,
-- is refused as `codeAsValue`, a real callee in a trigger staying legal (above).  Twins: an integer
-- read the same way.
/--
info: .toy.f:.t#0:1: the code pointer @.toy.yes is used as a value
.toy.f:.t#0:1: the code pointer @.toy.yes is used as a value
-/
#guard_msgs in
#eval do
  let read (ty k : String) := withTrigger s!"          %p.0 : {ty} = const {k}
          %s.0 : base.Bool = core.same[{ty}](%p.0, %p.0)
          ret(%s.0)"
  let returned (ty k : String) := (withTrigger s!"          %p.0 : {ty} = const {k}
          ret(%p.0)").replace "core.forallIntTrigger[base.Bool]" s!"core.forallIntTrigger[{ty}]"
  for form in [read, returned] do
    twins (verdict (form "base.Fn([base.Int], base.Bool)" "@toy.yes") (definable := ["yes"]))
      (verdict (form "base.Int" "1") (definable := ["yes"])) (.codeAsValue (nm ["toy", "yes"]))

/-- `yes`, which returns `true` of a string, and `f`, a universal over the strings whose body is
`body` and whose trigger is `trigger`, the code constant of `yes` in `f`'s own block. -/
private def keyCalls (body trigger : String) : String := s!"module toy \{
  func @toy.yes(%k.0 : base.String) -> base.Bool \{
    entry.0(%k.0 : base.String):
      ret(true)
  }
  func @toy.f(%m.0 : core.Map(base.String, base.Bool)) -> base.Bool \{
    entry.0(%m.0 : core.Map(base.String, base.Bool)):
      %y.0 : base.Fn([base.String], base.Bool) = const @toy.yes
      %q.0 : base.Bool = core.forallStrTrigger[base.Bool] \{
        q.0(%k.1 : base.String):
          {body}
      } \{
        t.0(%k.2 : base.String):
          {trigger}
      }
      ret(%q.0)
  }
}"

/-- The trigger of `keyCalls`: the map's lookup at the key. -/
private def keyLookup :=
  "%h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.2)\n          ret(%h.0)"

-- A universal over the strings is read as one over the integers is: a body that calls a function
-- with a definition is refused, a trigger that calls it is a pattern; a trigger without a value is
-- refused, one with its lookup converts.
/--
info: .toy.f:.q#0:0: a quantifier's body calls a function, which a binder's region cannot
.toy.f:.entry#0:1: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value
-/
#guard_msgs in
#eval do
  twins
    (verdict (keyCalls "%b.0 : base.Bool = base.callCode[[base.String], base.Bool](%y.0, %k.1)\n          ret(%b.0)"
      keyLookup) (definable := ["yes"]))
    (verdict (keyCalls "ret(true)"
      "%b.1 : base.Bool = base.callCode[[base.String], base.Bool](%y.0, %k.2)\n          ret(%b.1)")
      (definable := ["yes"])) .callInBinder
  twins (verdict (keyCalls "ret(true)" "unreachable")) (verdict (keyCalls "ret(true)" keyLookup))
    .regionShape

/-- A function with a body that ensures, by a universal over the strings triggered on `m`'s
lookups, the quantifier `inner` over the integers at every key: free, which a checked clause may
not have, or checked. -/
private def keyNested (inner : String) := s!"module toy \{
  func @toy.f(%m.0 : core.Map(base.String, base.Bool)) -> base.Int
    ensures \{
      post.0(%r.0 : base.Int):
        %all.0 : base.Bool = core.forallStrTrigger[base.Bool] \{
          q.0(%k.0 : base.String):
            %in.0 : base.Bool = {inner} \{
              p.0(%i.0 : base.Int):
                ret(true)
            }
            ret(%in.0)
        } \{
          t.0(%k.1 : base.String):
            %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.1)
            ret(%h.0)
        }
        ret(%all.0)
    } \{
    entry.0(%m.0 : core.Map(base.String, base.Bool)):
      ret(0)
  }
}"

-- The universal over the strings has no free form; a free one over the integers inside it, in a
-- checked clause, is refused as anywhere in one, and the checked one converts.
/-- info: .toy.f:.q#0:0: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined -/
#guard_msgs in
#eval twins (verdict (keyNested "core.forallIntFree")) (verdict (keyNested "core.forallInt"))
  .freeInChecked

/-- A function with a body that ensures, by a universal over the strings `binder` triggered on
`m`'s lookups, that `m` holds every key, a fault where it does not; or, `free`, an extern that
assumes it after each call. -/
private def keyEnsured (binder : String) (free : Bool := false) :=
  let body := if free then "" else " {\n    entry.0(%m.0 : core.Map(base.String, base.Bool)):\n      ret(0)\n  }"
  s!"module toy \{
  {if free then "extern func" else "func"} @toy.f(%m.0 : core.Map(base.String, base.Bool)) -> base.Int
    {if free then "free ensures" else "ensures"} \{
      post.0(%r.0 : base.Int):
        %all.0 : base.Bool = {binder}[base.Bool] \{
          q.0(%k.0 : base.String):
            %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.0)
            %a.0 : base.Unit = core.assertFault(%h.0)
            ret(%h.0)
        } \{
          t.0(%k.1 : base.String):
            %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.1)
            ret(%h.1)
        }
        ret(%all.0)
    }{body}
}"

-- The free universal over the strings, as the free one over the integers: refused in a checked
-- clause, beside the checked one; kept in an extern's `free ensures`, only assumed, where it
-- holds where its body is defined.
/--
info: .toy.f:.post#0:0: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
.toy.f:.post#0:0: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.f| (|.m#0| : Map smtString bool, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.f!specification@ensures.0|]: forall |.k#0| : smtString ::  { |.m#0|[|.k#0|] }
    true;
  } ;

round trip: same text
-/
#guard_msgs in
#eval do
  twins (verdict (keyEnsured "core.forallStrFree")) (verdict (keyEnsured "core.forallStrTrigger"))
    .freeInChecked
  twins (verdict (keyEnsured "core.forallStrFree"))
    (verdict (keyEnsured "core.forallStrFree" (free := true))) .freeInChecked
  check (keyEnsured "core.forallStrFree" (free := true))

/-- `f m n`, a universal over the strings whose body asserts, a fault, that `m` holds the key, and
is that `n` is not negative there, triggered on `m`'s lookups. -/
private def keyDomain := "module toy {
  func @toy.f(%m.0 : core.Map(base.String, base.Bool), %n.0 : core.Map(base.String, base.Int)) -> base.Bool {
    entry.0(%m.0 : core.Map(base.String, base.Bool), %n.0 : core.Map(base.String, base.Int)):
      %all.0 : base.Bool = core.forallStrTrigger[base.Bool] {
        q.0(%k.0 : base.String):
          %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.0)
          %a.0 : base.Unit = core.assertFault(%h.0)
          %v.0 : base.Int = core.mapSelect[base.String, base.Int](%n.0, %k.0)
          %p.0 : base.Bool = core.ge(%v.0, 0)
          ret(%p.0)
      } {
        t.0(%k.1 : base.String):
          %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.1)
          ret(%h.1)
      }
      ret(%all.0)
  }
}"

-- Checked, as an integer binder is: its body's domain owed at every key, then its value, each
-- quantified over Core's `string` with the trigger.
/--
info: program Core;

procedure |.toy.f| (|.m#0| : Map smtString bool, |.n#0| : Map smtString int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!fault.all#0|]: forall |.k#0| : smtString ::  { |.m#0|[|.k#0|] }
      |.m#0|[|.k#0|];
    var |.all#0| : bool := forall |.k#0| : smtString ::  { |.m#0|[|.k#0|] }
      int.ge(|.n#0|[|.k#0|], 0);
    result := |.all#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check keyDomain

/-- An extern whose `requires` clause is `x ≥ y`, with `between` after the comparison. -/
private def clause (y between : String) := s!"module toy \{
  extern func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
{y}        %p.0 : base.Bool = core.ge(%x.0, %y.0)
{between}        ret(%p.0)
    }
}"

private def zero := "        %y.0 : base.Int = const 0\n"

/-- info: .toy.f:.pre#0:0: .core.chooseInt is not an expression, so a contract cannot apply it -/
#guard_msgs in
#eval twins (verdict (clause "        %y.0 : base.Int = core.chooseInt\n" ""))
  (verdict (clause zero "")) (.notExpression Core.Vocab.chooseInt.name)

/-- info: .toy.f: the requires clause 0 is assumed where nothing checks it, and its branches do not decide what the lowering models -/
#guard_msgs in
#eval twins
  (verdict "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %p.0 : base.Bool = core.ge(%x.0, 0)
        %a.0 : base.Unit = core.assertUnmodelled(%p.0)
        ret(%p.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}")
  (verdict "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %p.0 : base.Bool = core.ge(%x.0, 0)
        ret(%p.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}")
  (.requiresUnmodelled 0)

/-- `g`, whose `ensures` clause asserts of kind unmodelled where `gap`, and `f`, which calls `g`
and then checks its parameter. -/
private def ensuresGap (gap : Bool) := s!"module toy \{
  func @toy.g(%b.0 : base.Bool) -> base.Int
    ensures \{
      post.0(%res.0 : base.Int):
        %p.0 : base.Bool = core.gt(%res.0, 0)
{if gap then "        %a.0 : base.Unit = core.assertUnmodelled(%p.0)\n" else ""}        ret(%p.0)
    } \{
    entry.0(%b.0 : base.Bool):
      ret(7)
  }
  func @toy.f(%b.0 : base.Bool) -> base.Int \{
    entry.0(%b.0 : base.Bool):
      %r.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.g, %b.0)
      %a.0 : base.Unit = core.assertProperty(%b.0)
      ret(%r.0)
  }
}"

/-- info: .toy.g: the ensures clause 0 is assumed after each call, and its branches do not decide what the lowering models -/
#guard_msgs in
#eval twins (verdict (ensuresGap true)) (verdict (ensuresGap false)) (.ensuresUnmodelled 0)

/-- The extern `g`, whose `requires` clause asserts of kind unmodelled where `gap`, and `f`, which
calls `g` and then checks its parameter. -/
private def externRequiresGap (gap : Bool) := s!"module toy \{
  extern func @toy.g(%n.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %p.0 : base.Bool = core.gt(%n.0, 0)
{if gap then "        %a.0 : base.Unit = core.assertUnmodelled(%p.0)\n" else ""}        ret(%p.0)
    }
  func @toy.f(%b.0 : base.Bool) -> base.Int \{
    entry.0(%b.0 : base.Bool):
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.g, 1)
      %a.0 : base.Unit = core.assertProperty(%b.0)
      ret(%r.0)
  }
}"

/-- info: .toy.g: the requires clause 0 is asserted at each call, and its branches do not decide what the lowering models -/
#guard_msgs in
#eval twins (verdict (externRequiresGap true)) (verdict (externRequiresGap false))
  (.callRequiresUnmodelled 0)

/-- The extern `g`, whose `requires` clause is a strict quantifier over the integers whose trigger
has a gap where `gap`, an assertion of kind unmodelled and the assumption of `false`. -/
private def triggerGap (gap : Bool) := s!"module toy \{
  extern func @toy.g(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %q.0 : base.Bool = core.forallIntTrigger[base.Int] \{
          p.0(%i.0 : base.Int):
            ret(true)
        } \{
          t.0(%j.0 : base.Int):
{if gap then "            %b.0 : base.Bool = const false
            %u.0 : base.Unit = core.assertUnmodelled(%b.0)
            %a.0 : base.Unit = core.assumeLowering(%b.0)\n" else ""}            %v.0 : base.Int = core.add(%j.0, 2)
            ret(%v.0)
        }
        ret(%q.0)
    }
}"

/-- info: a gap in a trigger: converted, the twin's program: true, a gap's check: false -/
#guard_msgs in
#eval show IO Unit from do
  let _ : Core.Target CoreToy.env := ⟨toyPolicy, ⟨⟩⟩
  let converted (text : String) : IO (Converted Info) := do
    let m ← IO.ofExcept ((← Module.read CoreToy.env text "toy.dyn").mapError toString)
    if h : DemotedUnder Core.keepsRegions m.raw then
      IO.ofExcept ((Lower.toCore (.first m h)).mapError toString)
    else throw (.userError "not demoted")
  let c ← converted (triggerGap true)
  let twin ← converted (triggerGap false)
  IO.println s!"a gap in a trigger: converted, the twin's program: \
    {toString c.program == toString twin.program}, a gap's check: \
    {c.statements.any (·.role matches .asserts .unmodelled)}"

/-! ## Loop invariants -/

/-- `count n` counts up from `0` to `n`: its head's loop invariant, the source's, states that the
counter is not negative, and asserts first what `asserted` says of it; it returns `returned`. -/
private def loop (asserted : String) (returned : String := "%nonneg.0") := s!"module toy \{
  func @toy.count(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %i.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
          %c.0 : base.Int = base.refGet[base.Int](%i.0)
          %nonneg.0 : base.Bool = core.ge(%c.0, 0)
{asserted}          ret({returned})
      }
      %iv.0 : base.Int = base.refGet[base.Int](%i.0)
      %lt.0 : base.Bool = core.lt(%iv.0, %n.0)
      branch(%lt.0) ^body.0() ^done.0()
    body.0():
      %iv.1 : base.Int = base.refGet[base.Int](%i.0)
      %iv.2 : base.Int = core.add(%iv.1, 1)
      %u.0 : base.Unit = base.refSet[base.Int](%i.0, %iv.2)
      jump ^head.0()
    done.0():
      %r.0 : base.Int = base.refGet[base.Int](%i.0)
      ret(%r.0)
  }
}"

/-- An assertion of `kind` that the counter is not negative. -/
private def asserting (kind : String) :=
  s!"          %a.0 : base.Unit = core.assert{kind}(%nonneg.0)\n"

/-- The same assertion of `kind` in a quantifier's body. -/
private def quantifiedAsserting (kind : String) := s!"          %all.0 : base.Bool = core.forallInt \{
            q.0(%j.0 : base.Int):
              %pj.0 : base.Bool = core.ge(%j.0, %c.0)
              %aj.0 : base.Unit = core.assert{kind}(%pj.0)
              ret(%pj.0)
          }
"

/-- info: .toy.count:.head#0:0: the loop invariant .inv#0 needs a condition of kind unmodelled to be defined -/
#guard_msgs in
#eval twins (verdict (loop (asserting "Unmodelled"))) (verdict (loop (asserting "Fault")))
  (.invariantNeeds (val "inv" 0) .unmodelled)

-- A code constant no call reads, in a loop invariant's region, is refused where it is, as in a
-- contract's; twin: the invariant without it.
/--
info: .toy.count:.inv#0:3: a region of the contract or of a loop invariant takes the code pointer @.toy.count, which neither calls nor holds one
-/
#guard_msgs in
#eval twins
  (verdict (loop "          %p.0 : base.Fn([base.Int], base.Int) = const @toy.count\n"))
  (verdict (loop "")) (.codeInContract (nm ["toy", "count"]))

/-- `count n` takes its own code constant in its entry block, and its head's loop invariant, if
`compared`, compares the constant with itself, else is `true`. -/
private def outerCode (compared : Bool) := s!"module toy \{
  func @toy.count(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %p.0 : base.Fn([base.Int], base.Int) = const @toy.count
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
{if compared then "          %q.0 : base.Bool = core.same[base.Fn([base.Int], base.Int)](%p.0, %p.0)
          ret(%q.0)" else "          ret(true)"}
      }
      %b.0 : base.Bool = core.eq(%n.0, 0)
      branch(%b.0) ^head.0() ^done.0()
    done.0():
      ret(%n.0)
  }
}"

-- A code constant from outside a loop invariant's region, which the region reads as a value, is
-- refused where the region reads it; twin: the invariant without the comparison.
/-- info: .toy.count:.inv#0:0: the code pointer @.toy.count is used as a value -/
#guard_msgs in
#eval twins (verdict (outerCode true)) (verdict (outerCode false)) (.codeAsValue (nm ["toy", "count"]))

/-- info: .toy.count:.head#0:0: the loop invariant .inv#0 needs a condition of kind unmodelled to be defined -/
#guard_msgs in
#eval twins (verdict (loop (quantifiedAsserting "Unmodelled")))
  (verdict (loop (quantifiedAsserting "Fault"))) (.invariantNeeds (val "inv" 0) .unmodelled)

/-- A downcast of the counter's sign, then an assertion of `kind` of it, in a source's invariant
that returns `true`: what it is defined on is all it claims. -/
private def downcastThen (kind : String) := s!"          %d.0 : base.Unit = core.assumeDowncast(%nonneg.0)
          %a.0 : base.Unit = core.assert{kind}(%nonneg.0)
"

/-- info: .toy.count:.head#0:0: the loop invariant .inv#0 needs a condition of kind unmodelled to be defined -/
#guard_msgs in
#eval twins (verdict (loop (downcastThen "Unmodelled") "true"))
  (verdict (loop (downcastThen "Fault") "true")) (.invariantNeeds (val "inv" 0) .unmodelled)

/-- info: .toy.count:.head#0:0: the loop invariant .inv#0 needs a condition of kind property to be defined -/
#guard_msgs in
#eval twins (verdict (loop (downcastThen "Property") "true"))
  (verdict (loop (downcastThen "Fault") "true")) (.invariantNeeds (val "inv" 0) .property)

-- A downcast's condition, asserted and restated as a fact, is still a premise, not a test.
/-- info: .toy.count:.head#0:0: the loop invariant .inv#0 needs a condition of kind unmodelled to be defined -/
#guard_msgs in
#eval twins
  (verdict (loop (downcastThen "Fault" ++ "          %f.0 : base.Unit = core.assumeFact(%nonneg.0)
          %gap.0 : base.Unit = core.assertUnmodelled(%nonneg.0)
") "true"))
  (verdict (loop (downcastThen "Fault" ++ "          %f.0 : base.Unit = core.assumeFact(%nonneg.0)
") "true")) (.invariantNeeds (val "inv" 0) .unmodelled)

/-- `f c`, the free quantifier of `quantifiedAsserting` as a value of its body, which nothing
checks as defined and value. -/
private def freeValue := "module toy {
  func @toy.f(%c.0 : base.Int) -> base.Bool {
    entry.0(%c.0 : base.Int):
      %all.0 : base.Bool = core.forallIntFree {
        q.0(%j.0 : base.Int):
          %pj.0 : base.Bool = core.ge(%j.0, %c.0)
          %aj.0 : base.Unit = core.assertFault(%pj.0)
          ret(%pj.0)
      }
      ret(%all.0)
  }
}"

-- Twins: the checked quantifier, and the free one kept where nothing checks it.
/--
info: .toy.count:.inv#0:3: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
.toy.count:.inv#0:3: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
-/
#guard_msgs in
#eval do
  twins
    (verdict (loop ((quantifiedAsserting "Fault").replace "core.forallInt" "core.forallIntFree")))
    (verdict (loop (quantifiedAsserting "Fault"))) .freeInChecked
  twins
    (verdict (loop ((quantifiedAsserting "Fault").replace "core.forallInt" "core.forallIntFree")))
    (verdict freeValue) .freeInChecked

/-- `freeValue`'s free quantifier inside a strict one's body: `f` states that every `i` has every
`j ≥ c` it guards, a body's binder nested in another. -/
private def nestedFree := "module toy {
  func @toy.f(%c.0 : base.Int) -> base.Bool {
    entry.0(%c.0 : base.Int):
      %all.0 : base.Bool = core.forallInt {
        p.0(%i.0 : base.Int):
          %inner.0 : base.Bool = core.forallIntFree {
            q.0(%j.0 : base.Int):
              %pj.0 : base.Bool = core.ge(%j.0, %c.0)
              %aj.0 : base.Unit = core.assertFault(%pj.0)
              ret(%pj.0)
          }
          ret(%inner.0)
      }
      ret(%all.0)
  }
}"

/-- `freeValue`, its quantifier's value assumed as a fact after it. -/
private def freeAssumed :=
  freeValue.replace "      ret(%all.0)" "      %u.0 : base.Unit = core.assumeFact(%all.0)\n      ret(%all.0)"

/-- `f`, a strict quantifier whose trigger is a free one asserting of kind fault: `f`'s command,
or (`nested`) inside another strict quantifier's body. -/
private def freeInTrigger (nested : Bool) : String :=
  let strict (pad : String) := s!"{pad}%s.0 : base.Bool = core.forallIntTrigger[base.Bool] \{
{pad}  p.0(%k.0 : base.Int):
{pad}    ret(true)
{pad}} \{
{pad}  t.0(%j.0 : base.Int):
{pad}    %fr.0 : base.Bool = core.forallIntFree \{
{pad}      q.0(%m.0 : base.Int):
{pad}        %pm.0 : base.Bool = core.ge(%m.0, %j.0)
{pad}        %am.0 : base.Unit = core.assertFault(%pm.0)
{pad}        ret(%pm.0)
{pad}    }
{pad}    ret(%fr.0)
{pad}}
"
  let body := if nested then s!"      %all.0 : base.Bool = core.forallInt \{
        o.0(%i.0 : base.Int):
{strict "          "}          ret(%s.0)
      }
      ret(%all.0)" else s!"{strict "      "}      ret(%s.0)"
  s!"module toy \{
  func @toy.f(%c.0 : base.Int) -> base.Bool \{
    entry.0(%c.0 : base.Int):
{body}
  }
}"

/-- A function with a body that ensures, by a quantifier `binder`, that its result is positive,
where it is defined; or, `free`, an extern that assumes it after each call. -/
private def ensuredBy (binder : String) (free : Bool := false) :=
  let body := if free then "" else "{\n    entry.0(%x.0 : base.Int):\n      ret(%x.0)\n  }"
  s!"module toy \{
  {if free then "extern func" else "func"} @toy.f(%x.0 : base.Int) -> base.Int
    {if free then "free ensures" else "ensures"} \{
      post.0(%r.0 : base.Int):
        %all.0 : base.Bool = {binder} \{
          q.0(%i.0 : base.Int):
            %pos.0 : base.Bool = core.gt(%r.0, 0)
            %a.0 : base.Unit = core.assertFault(%pos.0)
            ret(%pos.0)
        }
        ret(%all.0)
    } {body}
}"

-- Twins: the checked quantifier, and the free one kept in an extern's `free ensures`, only
-- assumed.
/--
info: .toy.f:.post#0:0: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
.toy.f:.post#0:0: a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined
-/
#guard_msgs in
#eval do
  twins (verdict (ensuredBy "core.forallIntFree")) (verdict (ensuredBy "core.forallInt"))
    .freeInChecked
  twins (verdict (ensuredBy "core.forallIntFree"))
    (verdict (ensuredBy "core.forallIntFree" (free := true))) .freeInChecked

-- A free quantifier whose body has an unmodelled part, which it would make hold where the lowering
-- does not model it, is refused wherever it stands, as a `requires` clause with one is: a body's
-- command, its value assumed or not, inside another binder's body, in a binder's trigger as a
-- command and inside another's body, and in an extern's `free ensures`.  Twins: the same with a
-- fault assertion, a part of where the quantifier holds.
/--
info: .toy.f:.entry#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
.toy.f:.entry#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
.toy.f:.p#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
.toy.f:.t#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
.toy.f:.t#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
.toy.f:.post#0:0: a free quantifier whose body needs what the lowering models, which it would make hold where the lowering does not model it
-/
#guard_msgs in
#eval do
  for m in [freeValue, freeAssumed, nestedFree, freeInTrigger false, freeInTrigger true,
      ensuredBy "core.forallIntFree" (free := true)] do
    twins (verdict (m.replace "assertFault" "assertUnmodelled")) (verdict m) .freeUnmodelled

-- What the free quantifiers that convert become: a free binder holds where its body is defined,
-- and these bodies return what they assert, so each holds at every index.
/--
info: program Core;

procedure |.toy.f| (|.c#0| : int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.all#0| : bool := forall |.j#0| : int :: true;
    result := |.all#0|;
    return;
  }
};

round trip: same text
program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.f| (|.x#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.f!specification@ensures.0|]: forall |.i#0| : int :: true;
  } ;

round trip: same text
-/
#guard_msgs in
#eval do
  check freeValue
  check (ensuredBy "core.forallIntFree" (free := true))

/-- `f c k`, a quantifier `binder` over `j` whose body asserts `j ≥ c`, a fault, and is `j < k`, a
condition over the index and a parameter. -/
private def boundedAbove (binder : String) := s!"module toy \{
  func @toy.f(%c.0 : base.Int, %k.0 : base.Int) -> base.Bool \{
    entry.0(%c.0 : base.Int, %k.0 : base.Int):
      %all.0 : base.Bool = {binder} \{
        q.0(%j.0 : base.Int):
          %pj.0 : base.Bool = core.ge(%j.0, %c.0)
          %aj.0 : base.Unit = core.assertFault(%pj.0)
          %lt.0 : base.Bool = core.lt(%j.0, %k.0)
          ret(%lt.0)
      }
      ret(%all.0)
  }
}"

-- A free binder whose body's value is not what it asserts: it holds where its body is defined,
-- `j ≥ c ==> j < k`, false at every `j` at least both; the checked one asserts its body defined
-- at every index before its value.  Neither runs: a logical formula does not execute.
/--
info: program Core;

procedure |.toy.f| (|.c#0| : int, |.k#0| : int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.all#0| : bool := forall |.j#0| : int :: int.ge(|.j#0|, |.c#0|) ==> int.lt(|.j#0|, |.k#0|);
    result := |.all#0|;
    return;
  }
};

round trip: same text
program Core;

procedure |.toy.f| (|.c#0| : int, |.k#0| : int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!fault.all#0|]: forall |.j#0| : int :: int.ge(|.j#0|, |.c#0|);
    var |.all#0| : bool := forall |.j#0| : int :: int.lt(|.j#0|, |.k#0|);
    result := |.all#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval do
  check (boundedAbove "core.forallIntFree")
  check (boundedAbove "core.forallInt")

/-- A source's invariant of a loop over a cell with a frozen field: `observed` compares the
field's map, read before the loop, with a constant map, which observes it whole. -/
private def capturedMap (observed : String) := s!"module toy \{
  func @toy.f(%c.0 : core.Cell, %n.0 : base.Int) -> base.Int \{
    entry.0(%c.0 : core.Cell, %n.0 : base.Int):
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
          %zero.0 : core.Map(core.Cell, base.Int) = core.mapConst_Cell[base.Int](0)
{observed}          ret(%ok.0)
      }
      %p.0 : base.Bool = core.gt(%n.0, 0)
      branch(%p.0) ^head.0() ^done.0()
    done.0():
      ret(0)
  }
}"

/-- An extern that assumes of the field's map at each address its quantifier names, at `key`, that
it holds `0`: at a reference made from the index, it says that of objects not yet made. -/
private def zeroes (key : String) := s!"module toy \{
  extern func @toy.zeroes(%c.0 : core.Cell) -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %all.0 : base.Bool = core.forallInt \{
          q.0(%i.0 : base.Int):
            %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
            %k.0 : core.Cell = core.refCell(%i.0)
            %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, {key})
            %z.0 : base.Bool = core.eq(%v.0, 0)
            ret(%z.0)
        }
        ret(%all.0)
    }
}"

-- A frozen map read in a clause at a key built from a quantifier's index is observed at every
-- address: refused; read at the parameter, it converts.
/-- info: .toy.zeroes:.q#0:2: .core.mapSelect observes %.m#0 whole, a map of the state at the call or a frozen one, at objects not yet made -/
#guard_msgs in
#eval twins (verdict (zeroes "%k.0") frozenCell) (verdict (zeroes "%c.0") frozenCell)
  (.wholeMap Core.Vocab.mapSelect.name (val "m" 0))

-- A map the region captures from the body may be a frozen one, which it reads at a key only.
/-- info: .toy.f:.inv#0:2: .core.same observes %.m#0 whole, a map of the state at the call or a frozen one, at objects not yet made -/
#guard_msgs in
#eval twins
  (verdict (capturedMap "          %ok.0 : base.Bool = core.same[core.Map(core.Cell, base.Int)](%m.0, %zero.0)\n")
    frozenCell)
  (verdict (capturedMap "          %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
          %ok.0 : base.Bool = core.eq(%a.0, 0)
") frozenCell)
  (.wholeMap Core.Vocab.same.name (val "m" 0))

/-- The verdict on `text` over `CoreToy` under `policy`, its loop invariant `inv.0` stated by
`supplier`, as only the chain's builders state one (`Lower.toCoreSupplied`). -/
private def verdictSupplied (text : String) (supplier : Core.Supplier) (policy : Core.Policy) :
    IO Verdict := do
  let _ : Core.Target CoreToy.env := ⟨policy, ⟨⟩⟩
  match ← Module.read CoreToy.env text "toy.dyn" with
  | .error e => return .unread (toString e)
  | .ok m =>
    match supplied [("inv.0", supplier)] m with
    | .error e => return .unread e
    | .ok m =>
      if h : DemotedUnder Core.keepsRegions m.raw then
        return match Lower.toCoreSupplied (.first m h) with
          | .error e => .refused e
          | .ok _ => .converted
      else return .notDemoted

-- So it is in an invariant the analysis states, or a gap; only the lowering's own, threading's,
-- whose reads it guards by allocation, reads it whole.
/-- info: .toy.f:.inv#0:2: .core.same observes %.m#0 whole, a map of the state at the call or a frozen one, at objects not yet made -/
#guard_msgs in
#eval twins
  (verdictSupplied (capturedMap "          %ok.0 : base.Bool = core.same[core.Map(core.Cell, base.Int)](%m.0, %zero.0)\n")
    .fact frozenCell)
  (verdictSupplied (capturedMap "          %ok.0 : base.Bool = core.same[core.Map(core.Cell, base.Int)](%m.0, %zero.0)\n")
    .lowering frozenCell)
  (.wholeMap Core.Vocab.same.name (val "m" 0))

-- A source's invariant that compares two frozen maps at every address, pointwise under a
-- quantifier, compares them whole: refused, as in a clause; at the parameter, it converts.
/-- info: .toy.f:.q#0:1: .core.mapSelect observes %.m#0 whole, a map of the state at the call or a frozen one, at objects not yet made -/
#guard_msgs in
#eval twins
  (verdict (capturedMap "          %ok.0 : base.Bool = core.forallInt {
            q.0(%i.0 : base.Int):
              %k.0 : core.Cell = core.refCell(%i.0)
              %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %k.0)
              %now.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
              %b.0 : base.Int = core.mapSelect[core.Cell, base.Int](%now.0, %k.0)
              %e.0 : base.Bool = core.eq(%a.0, %b.0)
              ret(%e.0)
          }
") frozenCell)
  (verdict (capturedMap "          %ok.0 : base.Bool = core.forallInt {
            q.0(%i.0 : base.Int):
              %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
              %now.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
              %b.0 : base.Int = core.mapSelect[core.Cell, base.Int](%now.0, %c.0)
              %e.0 : base.Bool = core.eq(%a.0, %b.0)
              ret(%e.0)
          }
") frozenCell)
  (.wholeMap Core.Vocab.mapSelect.name (val "m" 0))

-- So it is when the region passes it on to a block of its own.
/-- info: .toy.f:.cmp#0:0: .core.same observes %.x#0 whole, a map of the state at the call or a frozen one, at objects not yet made -/
#guard_msgs in
#eval twins
  (verdict (capturedMap "          jump ^cmp.0(%m.0)
        cmp.0(%x.0 : core.Map(core.Cell, base.Int)):
          %ok.0 : base.Bool = core.same[core.Map(core.Cell, base.Int)](%x.0, %zero.0)
") frozenCell)
  (verdict (capturedMap "          jump ^cmp.0(%m.0)
        cmp.0(%x.0 : core.Map(core.Cell, base.Int)):
          %a.0 : base.Int = core.mapSelect[core.Cell, base.Int](%x.0, %c.0)
          %ok.0 : base.Bool = core.eq(%a.0, 0)
") frozenCell)
  (.wholeMap Core.Vocab.same.name (val "x" 0))

/-- A source's invariant that reads `%n.0` at the call (`base.old`), which the conversion reads in
no body: refused as a region it does not read.  Twin: `%n.0` as it is. -/
private def oldCount (old : Bool) := s!"module toy \{
  func @toy.count(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
{if old then "          %o.0 : base.Int = base.old[base.Int, base.Int] ^fail.0() {
            old.0():
              %w.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%n.0)
              ret(%w.0)
          }
" else "          %o.0 : base.Int = core.add(%n.0, 0)\n"}          %ok.0 : base.Bool = core.ge(%o.0, 0)
          ret(%ok.0)
{if old then "        fail.0(%e.0 : base.Int):
          ret(false)
" else ""}      }
      %p.0 : base.Bool = core.gt(%n.0, 0)
      branch(%p.0) ^head.0() ^done.0()
    done.0():
      ret(0)
  }
}"

/-- info: .toy.count:.inv#0:0: a region read as an expression has a cycle, a terminator other than a jump, a branch or unreachable, an instruction with successors or a region not a binder's, or no value -/
#guard_msgs in
#eval twins (verdict (oldCount true)) (verdict (oldCount false)) .regionShape

/-- A function whose block after the entry, no loop's head, starts with `invariant`. -/
private def notHead (invariant : String) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      jump ^next.0()
    next.0():
{invariant}      ret(%x.0)
  }
}"

/-- info: .toy.f:.next#0:0: ^.next#0 has a loop invariant but is not the head of a loop -/
#guard_msgs in
#eval twins (verdict (notHead "      %i.0 : base.Unit = base.loopInvariant {
        inv.0():
          %p.0 : base.Bool = core.ge(%x.0, 0)
          ret(%p.0)
      }
"))
  (verdict (notHead "")) (.headNotLoop ⟨val "next" 0⟩)

/-! ## Control -/

/-- A branch on the sign of `x`, its arm for `x ≥ 0` `arm`. -/
private def branchTo (arm : String) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %p.0 : base.Bool = core.ge(%x.0, 0)
      branch(%p.0) {arm} ^neg.0()
    pos.0():
      ret(1)
    neg.0():
      ret(0)
  }
}"

/-- info: .toy.f:.entry#0:3: a branch arm leaves the function -/
#guard_msgs in
#eval twins (verdict ((branchTo "^_(1)").replace "    pos.0():\n      ret(1)\n" ""))
  (verdict (branchTo "^pos.0()")) .armLeaves

/-- `f`, which enters the loop of `p` and `q` at `p`, and, where `twoEntries`, at `q` too. -/
private def entries (twoEntries : Bool) := s!"module toy \{
  func @toy.f(%a.0 : base.Bool, %b.0 : base.Bool) -> base.Int \{
    entry.0(%a.0 : base.Bool, %b.0 : base.Bool):
      branch(%a.0) ^p.0() ^{if twoEntries then "q" else "done"}.0()
    p.0():
      branch(%b.0) ^q.0() ^done.0()
    q.0():
      jump ^p.0()
    done.0():
      ret(0)
  }
}"

-- Refused at the edge from `q` back to `p`, which closes a cycle `p` does not head.
/--
info: .toy.f:.q#0:0: a cycle through ^.p#0 has more than one entry, so no loop head dominates it and Core's verifier cannot cut it
-/
#guard_msgs in
#eval twins (verdict (entries true)) (verdict (entries false)) (.irreducible ⟨val "p" 0⟩)

/-! ## Unreachable reasons

Each module has the one feature a reason needs, and does not read or is not demoted. -/

/-- info: unread: toy.dyn:8:40: @toy.f uses ghost @toy.g outside its contract -/
#guard_msgs in
#eval stops "module toy {
  ghost @toy.g : base.Int = {
    init.0():
      ret(0)
  }
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : base.Ref(base.Int) = const ghost @toy.g
      %v.0 : base.Int = base.refGet[base.Int](%c.0)
      ret(%v.0)
  }
}" (· matches .unread _)

/-- info: unread: toy.dyn:5:19: no block entry.0 to transfer to here -/
#guard_msgs in
#eval stops "module toy {
  func @toy.f() -> base.Int {
    entry.0():
      %b.0 : base.Bool = core.chooseBool
      branch(%b.0) ^entry.0() ^done.0()
    done.0():
      ret(0)
  }
}" (· matches .unread _)

/-- An edge from the entry passing `x` to a block that takes `params`. -/
private def edgeArgs (params : String) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      jump ^done.0(%x.0)
    done.0({params}):
      ret(%x.0)
  }
}"

/-- info: unread: toy.dyn:4:11: block done.0 takes 0 argument(s), given 1 here and 0 by base.jump -/
#guard_msgs in
#eval stops (edgeArgs "") (· matches .unread _)

/-- info: not demoted -/
#guard_msgs in
#eval stops ((edgeArgs "%y.0 : base.Int").replace "ret(%x.0)" "ret(%y.0)") (· matches .notDemoted)

/-- info: unread: toy.dyn:6:6: a contract region of @toy.f has a cycle through again.0 -/
#guard_msgs in
#eval stops "module toy {
  extern func @toy.f(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        jump ^again.0()
      again.0():
        %b.0 : base.Bool = core.ge(%x.0, 0)
        branch(%b.0) ^pre.1() ^_(false)
      pre.1():
        jump ^again.0()
    }
}" (· matches .unread _)

end Strata.Dyn.ConvertRefusalTest
