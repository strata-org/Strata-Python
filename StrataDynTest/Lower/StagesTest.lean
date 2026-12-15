/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.Residuals
import StrataDynTest.Lower.ToyCore
import all StrataDyn.Lower.Pipeline
meta import StrataDynTest.Lower.Residuals
meta import StrataDynTest.Lower.ToyCore
meta import all StrataDyn.Lower.Pipeline
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The chain, from a source module to Core

The three residual modules over `Res` go through the whole chain (`Lower.Pipeline.run`:
`regions`, `lower` by the test table, the loop heads' items marked, `cases`, `demote` and the
threading of the heap) and are converted (`Lower.toCore`) into a Core program, type checked by
Core; the program reads back by Core's parser to the same text, and its statements table matches
its commands, clauses and domains.  Then the demoted stage and the threaded one, on Dyn's engine,
and the Core procedure, on Core's interpreter, run on the grid of integer inputs and must be seen
to do the same: return an integer, raise, or fail an assertion of a kind.  Where Core's run stops
at a check of the specification, which Dyn's engine does not make, the two are not compared; but a
loop invariant a fact supplied fails where the fact did, so where Core's run stops at one the stage
before the loop-head pass must fault, and where that stage faults and the compared one does not,
Core's run must stop at one.

The loop-head pass alone: modules over `CoreRes` with no instruction successors, their heads'
items marked (`Stage.invariants`), printed, then through the rest of the chain to Core and run.
A fact and a gap at a head become loop invariants, and a weaker invariant than a fact's is told
from it by the source's faults; an assertion that restates nothing ends the items; an
irreducible cycle and a loop without facts get none; the heads are mainline's
(`Body.backEdges`), so a head with two latches is one head.
-/

namespace Strata.Dyn.StagesTest

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest
open Strata.Dyn.ToyCore (nm)

/-- What a run of either side is seen to do. -/
inductive Seen where
  | returned (value : Int)
  | raised
  /-- An assertion with this tag failed. -/
  | failed (tag : String)
  /-- An assumption did not hold: the path is infeasible. -/
  | blocked
  /-- The fuel ran out. -/
  | exhausted
  | other (what : String)
  /-- Core's run stopped at a check of the specification that Dyn's engine does not make: the
  precondition of the function it runs, or a loop invariant. -/
  | outside (label : String)
  deriving BEq

instance : ToString Seen where
  toString
    | .returned n => s!"returned {n}"
    | .raised => "raised"
    | .failed tag => s!"failed {tag}"
    | .blocked => "blocked"
    | .exhausted => "exhausted"
    | .other what => s!"other: {what}"
    | .outside label => s!"stopped at {label}"

/-- The kind in the message of a failed Dyn assertion, `core.assert: false condition (kind)`. -/
private def dynTag (msg : String) : Option String :=
  let marker := "core.assert: false condition ("
  match msg.splitOn marker with
  | [_, rest] => some ((rest.splitOn ")").headD "")
  | _ => none

/-- A run of the demoted Dyn stage, seen. -/
private def seenDyn (out : Outcome CoreResSem.model) : Seen :=
  match out.result with
  | .fault (.failure msg) =>
    match dynTag msg with
    | some tag => .failed tag
    | none => .other msg
  | .fault .outOfFuel => .exhausted
  | .fault (.blocked _) => .blocked
  | .fault f => .other (repr f).pretty
  | .ok _ =>
    match out.read? (Except CoreRes.Value.Val CoreRes.Value.Val) with
    | some (.ok (.integer n)) => .returned n
    | some (.error .exceptional) => .raised
    | _ => .other "unexpected result"

/-- The kind of a Core assertion label: the word it starts with. -/
private def coreTag (label : String) : String := String.ofList (label.toList.takeWhile Char.isAlpha)

/-- The name of a Core operator, its annotation and metadata aside. -/
private def opName : Core.Expression.Expr → Option String
  | .op _ o _ => some o.name
  | _ => none

/-- A run of the converted procedure, seen: the output `base.ok(core.integer(n))` or
`base.error(core.exceptional)` read back by the adapter's constructor names. -/
private def seenCore : Convert.Exec.Result → Seen
  | .returned (.app _ k (.app _ c (.const _ (.intConst n)))) _ =>
    if opName k == some (CoreTypes.constructorName (bn "ok")) &&
        opName c == some (CoreTypes.constructorName (nm ["core", "integer"])) then .returned n
    else .other "unexpected result"
  | .returned (.app _ k c) _ =>
    if opName k == some (CoreTypes.constructorName (bn "error")) &&
        opName c == some (CoreTypes.constructorName (nm ["core", "exceptional"])) then .raised
    else .other "unexpected result"
  | .returned _ _ => .other "unexpected result"
  | .assertionFailed label =>
    if label.startsWith "invariant " || (label.splitOn "@requires").length > 1 then .outside label
    else .failed (coreTag label)
  | .blocked _ => .blocked
  | .exhausted => .exhausted
  | .halted why => .other why

/-- The Core expression of the boxed integer `n`, `core.integer(n)`, unannotated. -/
private def boxed (n : Int) : Core.Expression.Expr :=
  .app Strata.Dyn.Convert.execLoc (.op Strata.Dyn.Convert.execLoc ⟨CoreTypes.constructorName (nm ["core", "integer"]), ()⟩ none) (.intConst Strata.Dyn.Convert.execLoc n)

/-- Function `f` of the module `m` as Dyn's engine runs it on an input, seen, whatever its stage
claims; or why the engine cannot run it. -/
private def runner {β : Type} (m : Module CoreRes.env β) (f : Name) : Except String (Array Int → Seen) :=
  match prepare CoreResSem.model m f with
  | .error e => .error s!"dyn: {repr e}"
  | .ok ⟨_, wf, index⟩ => .ok fun inputs => seenDyn (runPrepared wf index
      (inputs.map fun n => CoreResSem.model.arg (CoreRes.Value.Val.integer n) Run) 10000 fun _ => 0)

/-- Run function `f` of the stage `s`, of its conversion `c` and of `source`, the module before
the loop-head pass, on the grid, each input cut to `f`'s `arity`, and report whether `s` and `c`
are seen to do the same on every input, and whether `c` stops at a loop invariant a fact supplied
exactly where `source` faults and `s` does not; else the inputs where they do not, the first three. -/
private def compare {α β γ : Type} {P : Module.Raw CoreRes.env β → Prop} (source : Module CoreRes.env γ)
    (s : Lower.Stage CoreRes.env β P) (c : Converted α) (f : Name) (arity : Nat := 2) : IO Unit := do
  let grid := ((grid.map (·.extract 0 arity)).toList.eraseDups).toArray
  match runner source f, runner s.module f with
  | .error e, _ | _, .error e => IO.println e
  | .ok src, .ok dyn =>
    let core (inputs : Array Int) : Seen :=
      match Convert.Exec.run c f (inputs.toList.map boxed) with
      | .ok r => seenCore r
      | .error e => .other e
    -- Core's run's checks of the loop invariants that facts supplied, by their labels.
    let facts : Std.HashSet String := .ofArray (c.invariants.filterMap fun i =>
      if i.supplier == .fact then some (Convert.Exec.invariantCheck i.procedure i.head i.label)
      else none)
    let atFact (inputs : Array Int) : Bool := match core inputs with
      | .outside label => facts.contains label
      | _ => false
    let faults (inputs : Array Int) (run : Array Int → Seen) : Bool := run inputs == .failed "fault"
    -- Dyn's engine checks neither a precondition nor a loop invariant, which Core's run monitors:
    -- an input where Core's run stops at one is outside what the two are compared on.  But a fact
    -- the pass made a loop invariant faults the source where the invariant fails: so where Core's
    -- run stops at such an invariant the source must fault, and where the source faults and `s`
    -- does not, Core's run must stop at one.
    let (outside, inside) := grid.partition fun inputs => core inputs matches .outside _
    let disagree := grid.filter fun inputs =>
      if atFact inputs then !faults inputs src
      else !(core inputs matches .outside _) &&
        (dyn inputs != core inputs || faults inputs src && !faults inputs dyn)
    if disagree.isEmpty then
      let atFacts := (outside.filter atFact).size
      IO.println s!"dyn and core agree on {inside.size} inputs{if outside.isEmpty then "" else
        s!", Core's run stops at the specification on {outside.size}"}{if atFacts == 0 then "" else
        s!", on {atFacts} of them at a fact's invariant where the source faults"}"
    else
      IO.println s!"they disagree on {disagree.size} inputs"
      for inputs in disagree.extract 0 3 do
        IO.println s!"{inputs}: source {src inputs}, dyn {dyn inputs}, core {core inputs}"

/-- Convert the threaded stage of `stages`, print its Core program if `print`, say whether it
reads back and whether its statements table matches, and compare the demoted and the threaded
stages with it, and with the lowered stage, on the grid, and Core alone on `inputs`. -/
private def convertAndCompare {α : Type} (stages : Lower.Pipeline.Stages Res.env CoreRes.env α)
    (f : Name) (print : Bool) (inputs : List (Array Int) := []) : IO Unit := do
  let t := stages.threaded
  match ToyCore.premised t.toCore with
  | .error e => IO.println (toString e)
  | .ok c =>
    if print then IO.println (toString c.program)
    IO.println s!"round trip: {← ToyCore.roundTrip c.program}"
    IO.println s!"table matches: {ToyCore.tableStatements c == ToyCore.programStatements c.program}"
    compare stages.lowered.module stages.demoted c f
    compare stages.lowered.module t.stage c f
    for i in inputs do
      match Convert.Exec.run c f (i.toList.map boxed) with
      | .ok r => IO.println s!"core on {i}: {seenCore r}"
      | .error e => IO.println s!"core on {i}: {e}"

/-- Read the residual module `text`, run the chain, convert and compare. -/
private def check (text : String) (f : List String) (print : Bool := false)
    (inputs : List (Array Int) := []) : IO Unit := do
  match ← Module.read Res.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match Lower.Pipeline.run table m with
    | .error e => IO.println (toString e)
    | .ok stages => convertAndCompare stages (nm f) print inputs

/-! ## The residuals through the whole chain -/

/--
info: program Core;

type $dyn.Closure;
datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
type $dyn.type.base.Float64;
type $dyn.type.base.Ref (a : Type);
datatype $dyn.type.base.Except ($dyn.param.0 : Type, $dyn.param.1 : Type) {
  $dyn.ctor.base.ok($dyn.field.base.ok.value : $dyn.param.1),
  $dyn.ctor.base.error($dyn.field.base.error.err : $dyn.param.0)
};
type $dyn.type.base.Loc;
datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional()
};
datatype $dyn.type.core.Completion {
  $dyn.ctor.core.completionNormal(),
  $dyn.ctor.core.completionReturn($dyn.field.core.completionReturn.value : $dyn.type.core.Value),
  $dyn.ctor.core.completionRaise($dyn.field.core.completionRaise.error : $dyn.type.core.Value),
  $dyn.ctor.core.completionBreak(),
  $dyn.ctor.core.completionContinue()
};
procedure |.gcd.gcd| (|.a#0| : $dyn.type.core.Value, |.b#0| : $dyn.type.core.Value, out result : $dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value)
opaque cfg |.gcd.gcd!.entry#0| {
  |.gcd.gcd!.entry#0|: {
    var |.a#1| : $dyn.type.core.Value;
    var |.b#1| : $dyn.type.core.Value;
    var |.zero#0| : $dyn.type.core.Value;
    var |.x#0| : int;
    var |.x#1| : int;
    var |.x#2| : int;
    var |.x#3| : int;
    var |.m#0| : int;
    var |.r#0| : $dyn.type.core.Value;
    var |.r#1| : $dyn.type.core.Value;
    var |.k#1| : $dyn.type.core.Completion;
    var |.value#0| : $dyn.type.core.Value;
    var |.error#0| : $dyn.type.core.Value;
    var |.v#0| : $dyn.type.core.Value;
    var |.e#0| : $dyn.type.core.Value;
    var |.k#3| : $dyn.type.core.Completion;
    var |.value#1| : $dyn.type.core.Value;
    var |.error#1| : $dyn.type.core.Value;
    var |.ok#0| : ($dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value);
    var |.err#0| : ($dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value);
    var |.a.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.b.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.t.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.a.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.b.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.k.cell#0| : $dyn.type.core.Completion := $dyn.ctor.core.completionNormal;
    var |.v.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.e.cell#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.k.cell#1| : $dyn.type.core.Completion := $dyn.ctor.core.completionNormal;
    var |.v.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    var |.e.cell#1| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    goto |.gcd.gcd!.pre#0|;
  }
  |.gcd.gcd!.pre#0|: {
    |.a.cell#0| := |.a#0|;
    |.b.cell#0| := |.b#0|;
    goto |.gcd.gcd!.head#0|;
  }
  |.gcd.gcd!.head#0|: {
    |.a#1| := |.a.cell#0|;
    |.b#1| := |.b.cell#0|;
    |.zero#0| := $dyn.ctor.core.integer(0);
    assert [|.gcd.gcd!fault.x#0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.b#1|);
    |.x#0| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.b#1|);
    assert [|.gcd.gcd!fault.x#1|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.zero#0|);
    |.x#1| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.zero#0|);
    branch (!(|.x#0| == |.x#1|)) goto |.gcd.gcd!.body#0| else goto |.gcd.gcd!.normal#0|;
  }
  |.gcd.gcd!.body#0|: {
    assert [|.gcd.gcd!fault.x#2|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.a#1|);
    |.x#2| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.a#1|);
    assert [|.gcd.gcd!fault.x#3|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.b#1|);
    |.x#3| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.b#1|);
    assert [|.gcd.gcd!fault.u#0|]: !(|.x#3| == 0);
    |.m#0| := if |.x#3| == 0 then |.x#2| else int.mod(|.x#2|, |.x#3|);
    |.r#0| := $dyn.ctor.core.integer(|.m#0|);
    |.r#1| := $dyn.ctor.core.integer(int.add(|.m#0|, |.x#3|));
    branch (int.lt(|.x#3|, 0) && !(|.m#0| == 0)) goto |.gcd.gcd!.cases#0| else goto |.gcd.gcd!.cases#1|;
  }
  |.gcd.gcd!.cases#0|: {
    |.t.cell#0| := |.r#1|;
    goto |.gcd.gcd!.lower#0|;
  }
  |.gcd.gcd!.cases#1|: {
    |.t.cell#0| := |.r#0|;
    goto |.gcd.gcd!.lower#0|;
  }
  |.gcd.gcd!.lower#0|: {
    |.a.cell#1| := |.b#1|;
    |.b.cell#1| := |.t.cell#0|;
    goto |.gcd.gcd!.latch#0|;
  }
  |.gcd.gcd!.latch#0|: {
    |.a.cell#0| := |.a.cell#1|;
    |.b.cell#0| := |.b.cell#1|;
    goto |.gcd.gcd!.head#0|;
  }
  |.gcd.gcd!.normal#0|: {
    |.k.cell#0| := $dyn.ctor.core.completionNormal;
    goto |.gcd.gcd!.done#0|;
  }
  |.gcd.gcd!.done#0|: {
    |.k#1| := |.k.cell#0|;
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionNormal(|.k#1|)) goto |.gcd.gcd!.after#0| else goto |.gcd.gcd!.cases#6|;
  }
  |.gcd.gcd!.cases#6|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#1|)) goto |.gcd.gcd!.cases#2| else goto |.gcd.gcd!.cases#5|;
  }
  |.gcd.gcd!.cases#2|: {
    assert [|.gcd.gcd!fault.value#0|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#1|);
    |.value#0| := $dyn.type.core.Completion..$dyn.field.core.completionReturn.value!(|.k#1|);
    |.v.cell#0| := |.value#0|;
    goto |.gcd.gcd!.dead#0|;
  }
  |.gcd.gcd!.cases#5|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#1|)) goto |.gcd.gcd!.cases#3| else goto |.gcd.gcd!.cases#4|;
  }
  |.gcd.gcd!.cases#3|: {
    assert [|.gcd.gcd!fault.error#0|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#1|);
    |.error#0| := $dyn.type.core.Completion..$dyn.field.core.completionRaise.error!(|.k#1|);
    |.e.cell#0| := |.error#0|;
    goto |.gcd.gcd!.dead#1|;
  }
  |.gcd.gcd!.cases#4|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionBreak(|.k#1|)) goto |.gcd.gcd!.dead#2| else goto |.gcd.gcd!.dead#3|;
  }
  |.gcd.gcd!.after#0|: {
    |.k.cell#1| := $dyn.ctor.core.completionReturn(|.a#1|);
    goto |.gcd.gcd!.post#0|;
  }
  |.gcd.gcd!.dead#0|: {
    |.v#0| := |.v.cell#0|;
    assert [|.gcd.gcd!fault^.dead#0|]: false;
    return;
  }
  |.gcd.gcd!.dead#1|: {
    |.e#0| := |.e.cell#0|;
    assert [|.gcd.gcd!fault^.dead#1|]: false;
    return;
  }
  |.gcd.gcd!.dead#2|: {
    assert [|.gcd.gcd!fault^.dead#2|]: false;
    return;
  }
  |.gcd.gcd!.dead#3|: {
    assert [|.gcd.gcd!fault^.dead#3|]: false;
    return;
  }
  |.gcd.gcd!.post#0|: {
    |.k#3| := |.k.cell#1|;
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionNormal(|.k#3|)) goto |.gcd.gcd!.dead#4| else goto |.gcd.gcd!.cases#11|;
  }
  |.gcd.gcd!.cases#11|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#3|)) goto |.gcd.gcd!.cases#7| else goto |.gcd.gcd!.cases#10|;
  }
  |.gcd.gcd!.cases#7|: {
    assert [|.gcd.gcd!fault.value#1|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionReturn(|.k#3|);
    |.value#1| := $dyn.type.core.Completion..$dyn.field.core.completionReturn.value!(|.k#3|);
    |.v.cell#1| := |.value#1|;
    goto |.gcd.gcd!.ret#0|;
  }
  |.gcd.gcd!.cases#10|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#3|)) goto |.gcd.gcd!.cases#8| else goto |.gcd.gcd!.cases#9|;
  }
  |.gcd.gcd!.cases#8|: {
    assert [|.gcd.gcd!fault.error#1|]: $dyn.type.core.Completion..is$dyn.ctor.core.completionRaise(|.k#3|);
    |.error#1| := $dyn.type.core.Completion..$dyn.field.core.completionRaise.error!(|.k#3|);
    |.e.cell#1| := |.error#1|;
    goto |.gcd.gcd!.raise#0|;
  }
  |.gcd.gcd!.cases#9|: {
    branch ($dyn.type.core.Completion..is$dyn.ctor.core.completionBreak(|.k#3|)) goto |.gcd.gcd!.dead#5| else goto |.gcd.gcd!.dead#6|;
  }
  |.gcd.gcd!.dead#4|: {
    assert [|.gcd.gcd!fault^.dead#4|]: false;
    return;
  }
  |.gcd.gcd!.ret#0|: {
    |.ok#0| := $dyn.ctor.base.ok(|.v.cell#1|);
    result := |.ok#0|;
    return;
  }
  |.gcd.gcd!.raise#0|: {
    |.err#0| := $dyn.ctor.base.error(|.e.cell#1|);
    result := |.err#0|;
    return;
  }
  |.gcd.gcd!.dead#5|: {
    assert [|.gcd.gcd!fault^.dead#5|]: false;
    return;
  }
  |.gcd.gcd!.dead#6|: {
    assert [|.gcd.gcd!fault^.dead#6|]: false;
    return;
  }
};

round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval check gcd ["gcd", "gcd"] (print := true)

/--
info: round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
core on #[12, 0]: raised
core on #[0, 0]: raised
core on #[-7, 3]: returned 2
-/
#guard_msgs in
#eval check unguardedMod ["unguarded_mod", "unguarded_mod"] (inputs := [#[12, 0], #[0, 0], #[-7, 3]])

/--
info: round trip: same text
table matches: true
dyn and core agree on 109 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval check guardedMod ["guarded_mod", "guarded_mod"]

/-! ## A source's loop invariant through the chain

The source states loop invariants at `gcd`'s head (`base.loopInvariant`).  The regions pass keeps
each, the lowering lowers its region as a clause's, a raising operation's failure exit included,
case lowering lowers the control the fragments put in it, demotion keeps it first and has it read
the head's parameters from their cells, and the conversion makes each a property, which the
catalog holds as the source's (`Pipeline.toCore` checks that it holds every one).  Dyn's engine
skips an invariant, the source's as the stages'; Core's run checks each where the head is
entered. -/

/-- `gcd` with `invariants` at the start of its head. -/
private def gcdWith (invariants : String) : String :=
  gcd.replace "    head.0(%a.1 : res.Value, %b.1 : res.Value):\n"
    ("    head.0(%a.1 : res.Value, %b.1 : res.Value):\n" ++ invariants)

/-- That `a mod 1` is not `1`: true at every visit. -/
private def modOne : String := "      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %one.0 : res.Value = res.intLit(1)
          %m.0 : res.Value = res.intMod(%a.1, %one.0)
          %ne.1 : base.Bool = res.intNe(%m.0, %one.0)
          ret(%ne.1)
      }
"

/-- That `a mod b`, which raises where `b` is zero, is not `100`: false at the visit that ends
the loop, where the remainder's failure exit gives `false`. -/
private def modB : String := "      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %r.0 : res.Value = res.intModMayRaise(%a.1, %b.1) ^fail.0()
          %h.0 : res.Value = res.intLit(100)
          %ok.1 : base.Bool = res.intNe(%r.0, %h.0)
          ret(%ok.1)
        fail.0(%exc.0 : res.Value):
          ret(false)
      }
"

/-- Read `text`, run the chain to Core (`Pipeline.toCore`), print the demoted head up to the
instruction after its invariants and the catalog, and compare the source and the threaded stage
on the grid, and the threaded stage with Core and with the lowered stage. -/
private def sourceInvariants (text : String) (f : List String) : IO Unit := do
  match ← Module.read Res.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match Lower.Pipeline.toCore table m with
    | .error e => IO.println (toString e)
    | .ok (stages, c) =>
      IO.ofExcept (ToyCore.premises c)
      let demoted := (toString stages.demoted.module).splitOn "\n"
      let start := (demoted.findIdx? (·.startsWith "    head.0")).getD 0
      let after := demoted.drop start |>.findIdx? fun l =>
        l.startsWith "      %" && !l.startsWith "      %inv."
      IO.println ("\n".intercalate (demoted.extract start (start + (after.getD 0) + 1)))
      IO.print c.catalogText
      IO.println s!"table matches: {ToyCore.tableStatements c == ToyCore.programStatements c.program}"
      agreement m (nm f) stages.threaded.stage
      compare stages.lowered.module stages.threaded.stage c (nm f)

/-- A `base.old` in a source's invariant, refused by the lowering as its own; twin: the same
invariant over `a` as it is. -/
private def oldA (old : Bool) : String := gcdWith s!"      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
{if old then "          %o.0 : res.Value = base.old[res.Value, res.Value] ^fail.0() {
            old.0():
              %w.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%a.0)
              ret(%w.0)
          }
" else "          %o.0 : res.Value = res.intLit(3)\n"}          %ne.1 : base.Bool = res.intNe(%o.0, %a.1)
          ret(%ne.1)
{if old then "        fail.0(%exc.0 : res.Value):
          ret(false)
" else ""}      }
"

/--
info:     head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %a.3 : core.Value = base.refGet[core.Value](%a.cell.0)
          %one.0 : core.Value = core.integer(1)
          %x.0 : base.Int = core.getInteger_value(%a.3)
          %x.1 : base.Int = core.getInteger_value(%one.0)
          %nonzero.0 : base.Bool = core.ne(%x.1, 0)
          %u.0 : base.Unit = core.assertFault(%nonzero.0)
          %m.1 : base.Int = core.mod(%x.0, %x.1)
          %neg.0 : base.Bool = core.lt(%x.1, 0)
          %nonexact.0 : base.Bool = core.ne(%m.1, 0)
          %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
          %shifted.0 : base.Int = core.add(%m.1, %x.1)
          %r.0 : core.Value = core.integer(%m.1)
          %r.1 : core.Value = core.integer(%shifted.0)
          branch(%fix.0) ^cases.0() ^cases.1()
        cases.0():
          jump ^lower.0(%r.1)
        cases.1():
          jump ^lower.0(%r.0)
        lower.0(%m.0 : core.Value):
          %x.2 : base.Int = core.getInteger_value(%m.0)
          %x.3 : base.Int = core.getInteger_value(%one.0)
          %ne.1 : base.Bool = core.ne(%x.2, %x.3)
          ret(%ne.1)
      }
      %a.1 : core.Value = base.refGet[core.Value](%a.cell.0)
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
table matches: true
agree on 110 inputs
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval sourceInvariants (gcdWith modOne) ["gcd", "gcd"]

/--
info:     head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %a.3 : core.Value = base.refGet[core.Value](%a.cell.0)
          %one.0 : core.Value = core.integer(1)
          %x.0 : base.Int = core.getInteger_value(%a.3)
          %x.1 : base.Int = core.getInteger_value(%one.0)
          %nonzero.0 : base.Bool = core.ne(%x.1, 0)
          %u.0 : base.Unit = core.assertFault(%nonzero.0)
          %m.1 : base.Int = core.mod(%x.0, %x.1)
          %neg.0 : base.Bool = core.lt(%x.1, 0)
          %nonexact.0 : base.Bool = core.ne(%m.1, 0)
          %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
          %shifted.0 : base.Int = core.add(%m.1, %x.1)
          %r.1 : core.Value = core.integer(%m.1)
          %r.2 : core.Value = core.integer(%shifted.0)
          branch(%fix.0) ^cases.0() ^cases.1()
        cases.0():
          jump ^lower.0(%r.2)
        cases.1():
          jump ^lower.0(%r.1)
        lower.0(%m.0 : core.Value):
          %x.2 : base.Int = core.getInteger_value(%m.0)
          %x.3 : base.Int = core.getInteger_value(%one.0)
          %ne.1 : base.Bool = core.ne(%x.2, %x.3)
          ret(%ne.1)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %a.4 : core.Value = base.refGet[core.Value](%a.cell.0)
          %b.3 : core.Value = base.refGet[core.Value](%b.cell.0)
          %x.4 : base.Int = core.getInteger_value(%a.4)
          %x.5 : base.Int = core.getInteger_value(%b.3)
          %nonzero.1 : base.Bool = core.ne(%x.5, 0)
          %exc.1 : core.Value = core.exceptional
          branch(%nonzero.1) ^lower.2() ^cases.2()
        cases.2():
          jump ^fail.0(%exc.1)
        lower.2():
          %m.2 : base.Int = core.mod(%x.4, %x.5)
          %neg.1 : base.Bool = core.lt(%x.5, 0)
          %nonexact.1 : base.Bool = core.ne(%m.2, 0)
          %fix.1 : base.Bool = core.boolAnd(%neg.1, %nonexact.1)
          %shifted.1 : base.Int = core.add(%m.2, %x.5)
          %r.3 : core.Value = core.integer(%m.2)
          %r.4 : core.Value = core.integer(%shifted.1)
          branch(%fix.1) ^cases.3() ^cases.4()
        cases.3():
          jump ^lower.1(%r.4)
        cases.4():
          jump ^lower.1(%r.3)
        lower.1(%r.0 : core.Value):
          %h.0 : core.Value = core.integer(100)
          %x.6 : base.Int = core.getInteger_value(%r.0)
          %x.7 : base.Int = core.getInteger_value(%h.0)
          %ok.1 : base.Bool = core.ne(%x.6, %x.7)
          ret(%ok.1)
        fail.0(%exc.0 : core.Value):
          ret(false)
      }
      %a.1 : core.Value = base.refGet[core.Value](%a.cell.0)
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
.gcd.gcd	.gcd.gcd!.head#0	1	.gcd.gcd!property.inv#1	source
table matches: true
agree on 110 inputs
dyn and core agree on 0 inputs, Core's run stops at the specification on 109
-/
#guard_msgs in
#eval sourceInvariants (gcdWith (modOne ++ modB)) ["gcd", "gcd"]

/--
info: .gcd.gcd:.inv#0:0: lower: a loop invariant applies base.old, the state at the function's call
lowers
-/
#guard_msgs in
#eval show IO Unit from do
  for old in [true, false] do
    let m ← match ← Module.read Res.env (oldA old) "t.dyn" with
      | .ok m => pure m
      | .error e => throw (.userError (toString e))
    match Lower.Pipeline.run table m with
    | .error e => IO.println (toString e)
    | .ok _ => IO.println "lowers"

-- On given inputs, the exact outcome: `gcd(12, 8)` returns `4` with the true invariant, and with
-- both, Core's run stops at the second's label at the visit that ends the loop.
/--
info: modOne: gcd(12, 8): returned 4
modOne, modB: gcd(12, 8): stopped at invariant .gcd.gcd!property.inv#1 @.gcd.gcd ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  for (text, name) in [(gcdWith modOne, "modOne"), (gcdWith (modOne ++ modB), "modOne, modB")] do
    let .ok m ← Module.read Res.env text "t.dyn" | IO.println "unread"
    match Lower.Pipeline.toCore table m with
    | .error e => IO.println (toString e)
    | .ok (_, c) =>
      IO.ofExcept (ToyCore.premises c)
      match Convert.Exec.run c (nm ["gcd", "gcd"]) [boxed 12, boxed 8] with
      | .ok r => IO.println s!"{name}: gcd(12, 8): {seenCore r}"
      | .error e => IO.println e

-- The end of the chain finds each of the source's loop invariants: the catalog's claims of the
-- source are the copies the lowering kept, by procedure and label, an invariant in the catalog
-- with its row or a check where its block is entered by its assertion, a row without a site or of
-- no copy refused; a copy not held is refused for what it lacks, its entry, its row at its site or
-- that row's assertion.  Each program's catalog is what the conversion makes of its rows of
-- invariants but where a case changes it: an entry gone, or one for a check.
/--
info: each copy: kept
a copy dropped: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
a copy cut off: kept
a copy checked: kept
one relabelled: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
one without a site: .f: the catalog holds property.d#0 as the source's, which the source does not state
one of no copy: .f: the catalog holds property.d#0 as the source's, which the source does not state
a copy at another site: .f: no row of the statements table places the source's loop invariant property.c#0 at its site as the source's
its catalog entry gone: .f: the source's loop invariant property.b#0 is not in the program's catalog as the source's
its row an assumption: .f: the row of the source's loop invariant property.b#0 at its site does not assert a property
a check dropped: .f: no row of the statements table places the check of the source's loop invariant property.b#0 at its site
a check in the catalog: .f: the catalog holds property.b#0 as the source's, which the source does not state
-/
#guard_msgs in
#eval show IO Unit from do
  let row (label : String) (site : Option Nat) (supplier : Core.Supplier := .source) :
      Convert.Statement (Lower.Sited Unit) :=
    { procedure := ".f", label, role := .asserts supplier.kind, place := .invariant supplier
      origin := { info := (), site } }
  let copy (label : String) (site : Nat) (invariant : Bool := true) : Lower.SourceCopy :=
    { procedure := ".f", label, site, invariant }
  let copies := #[copy "property.a#0" 0, copy "property.b#0" 0, copy "property.c#0" 1]
  let catalogOf (statements : Array (Convert.Statement (Lower.Sited Unit))) :
      Array Convert.Invariant :=
    statements.filterMap fun st => match st.place with
      | .invariant supplier =>
        some { procedure := st.procedure, head := ".f!.head#0", index := 0, label := st.label
               supplier, origin := .empty }
      | _ => none
  let held (kept : Array Lower.SourceCopy)
      (statements : Array (Convert.Statement (Lower.Sited Unit)))
      (invariants : Array Convert.Invariant := catalogOf statements) :=
    match Lower.sourceKept kept
        { program := default, statements, state := #[], approximate := false, invariants } with
    | .ok () => "kept"
    | .error e => toString e
  let all := #[row "property.a#0" (some 0), row "property.b#0" (some 0), row "property.c#0" (some 1)]
  -- A copy the lowering cut off, and one it checks where its block is entered.
  let checked := { row "property.b#0" (some 0) with place := .command }
  let bChecked := copies.set! 1 (copy "property.b#0" 0 (invariant := false))
  for (name, kept, statements) in [
      ("each copy", copies, all),
      ("a copy dropped", copies, #[row "property.a#0" (some 0), row "property.c#0" (some 1)]),
      ("a copy cut off", copies.eraseIdx! 1, #[row "property.a#0" (some 0), row "property.c#0" (some 1)]),
      ("a copy checked", bChecked, all.set! 1 checked),
      ("one relabelled", copies, all.set! 1 (row "property.b#0" (some 0) .fact)),
      ("one without a site", copies, all.push (row "property.d#0" none)),
      ("one of no copy", copies, all.push (row "property.d#0" (some 1))),
      ("a copy at another site", copies, all.set! 2 (row "property.c#0" (some 0))),
      ("its row an assumption", copies,
        all.set! 1 { row "property.b#0" (some 0) with role := .assumes .fact }),
      ("a check dropped", bChecked, all.eraseIdx! 1)] do
    IO.println s!"{name}: {held kept statements}"
    if name == "a copy at another site" then
      IO.println s!"its catalog entry gone: {held copies all ((catalogOf all).eraseIdx! 1)}"
  IO.println s!"a check in the catalog: {held bChecked (all.set! 1 checked) (catalogOf all)}"

-- A real loop's catalog entry and its row, both gone, and its head's assertion left: the table
-- still describes the program's commands, and the end of the chain finds the invariant dropped;
-- with its row alone gone, it finds the row lacking, the entry still there.
/--
info: as converted: table ok; kept
its catalog entry and row gone: table ok; .gcd.gcd: the source's loop invariant .gcd.gcd!property.inv#0 is not in the program's catalog as the source's
its row alone gone: table ok; .gcd.gcd: no row of the statements table places the source's loop invariant .gcd.gcd!property.inv#0 at its site as the source's
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env (gcdWith modOne) "t.dyn").mapError toString)
  let stages ← IO.ofExcept ((Lower.Pipeline.run table m).mapError toString)
  let c ← IO.ofExcept (ToyCore.premised stages.threaded.toCore)
  let kept := Lower.sourceCopies stages.lowered.module.raw
  let verdict (c : Converted (Lower.Sited Info)) : String :=
    let table := match Lower.Audit.check c.program c.statements with
      | .ok () => "table ok"
      | .error e => toString e
    match Lower.sourceKept kept c with
    | .ok () => s!"{table}; kept"
    | .error e => s!"{table}; {e}"
  IO.println s!"as converted: {verdict c}"
  let gone := { c with
    invariants := c.invariants.filter (·.supplier != .source)
    statements := c.statements.filter (·.place != .invariant .source) }
  IO.println s!"its catalog entry and row gone: {verdict gone}"
  IO.println s!"its row alone gone: \
    {verdict { c with statements := c.statements.filter (·.place != .invariant .source) }}"

-- A consumer reads the catalog by procedure, head and position (`Lower.attribution`), so at each
-- entry's position the program's head must hold an invariant of the expression the head asserts
-- under the entry's label: a real loop's two invariants with their positions exchanged
-- are refused, every label and row as converted, as are an entry twice, an entry whose row is of
-- another supplier, and an invariant without an entry; as converted, the catalog agrees.
/--
info: as converted: ok
positions exchanged: the catalog gives .gcd.gcd!property.inv#0 as the invariant 1 at .gcd.gcd!.head#0 of .gcd.gcd, which the program's head does not hold there under that label
an entry twice: the catalog gives the invariant 0 at .gcd.gcd!.head#0 of .gcd.gcd twice
its supplier another: the catalog holds .gcd.gcd!property.inv#0 of .gcd.gcd as the fact's, which no row of the statements table places so
an entry gone: the program's invariant 1 at .gcd.gcd!.head#0 of .gcd.gcd is not in the catalog
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env (gcdWith (modOne ++ modB)) "t.dyn").mapError toString)
  let stages ← IO.ofExcept ((Lower.Pipeline.run table m).mapError toString)
  let c ← IO.ofExcept (ToyCore.premised stages.threaded.toCore)
  let audit (invariants : Array Convert.Invariant) : String :=
    match Lower.Audit.checkCatalog c.program c.statements invariants with
    | .ok () => "ok"
    | .error e => toString e
  let some first := c.invariants[0]? | throw (IO.userError "no invariant")
  IO.println s!"as converted: {audit c.invariants}"
  IO.println s!"positions exchanged: {audit (c.invariants.map fun i => { i with index := 1 - i.index })}"
  IO.println s!"an entry twice: {audit (c.invariants.push first)}"
  IO.println s!"its supplier another: {audit (c.invariants.set! 0 { first with supplier := .fact })}"
  IO.println s!"an entry gone: {audit c.invariants.pop}"

/-! ### A source's loop invariant in code a gap cuts off

A gap ends the path it is on, so the lowering drops what it cuts off.  Before the loop
(`completionRaise` a gap in `pre.0`) it drops the loop and the invariant with it; in the loop's
body (`intMod` a gap) it drops the latch, and the head, no loop's any more, checks the
invariant where it is entered, as the property it asserts: no invariant in the catalog, and the
assertion of its label.  Both convert, approximate, as their twins do with the test table, whose
head keeps the invariant. -/

/-- `table`, but that the operation `op` of `operands` operands and `exits` exits is a gap, built
with the flag `flagged`. -/
private def gapping (op : Name) (operands : Nat) (flagged : Bool := true) (exits : Nat := 1) :
    Lower.Table S C :=
  { table with
    insn := fun ls i =>
      match i with
      | .apply _ _ r _ _ _ _ =>
        if r.name == op then
          Fragment.buildRaw (Array.replicate operands CoreRes.Value) exits (approximate := flagged)
            fun _ _ => Lower.unmodelled
        else table.insn ls i
      | .const .. => table.insn ls i }

/-- `gcd` with `modOne` at its head, and a raise of `a` before the loop. -/
private def raiseBefore : String :=
  (gcdWith modOne).replace "    pre.0():\n"
    "    pre.0():\n      %kk.0 : res.Completion = res.completionRaise(%a.0)\n"

/-- That `a` is not `1`. -/
private def notOne : String := "      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %one.0 : res.Value = res.intLit(1)
          %ne.1 : base.Bool = res.intNe(%a.1, %one.0)
          ret(%ne.1)
      }
"

/-- Run the chain to Core by `tbl` on `text`: whether the stage is approximate, the catalog of its
invariants, and the labels of the program's assertions of the source's invariant. -/
private def cut (tbl : Lower.Table S C) (text : String) : IO Unit := do
  let m ← IO.ofExcept ((← Module.read Res.env text "t.dyn").mapError toString)
  match Lower.Pipeline.toCore tbl m with
  | .error e => IO.println s!"refused: {e}"
  | .ok (stages, c) =>
    IO.ofExcept (ToyCore.premises c)
    IO.println s!"converted; approximate: {stages.threaded.stage.approximate}"
    IO.print c.catalogText
    for line in (toString c.program).splitOn "\n" do
      if line.contains "assert [|.gcd.gcd!property.inv" then
        IO.println ((line.trimAscii.toString.splitOn "]:").headD "" ++ "]")

/--
info: converted; approximate: true
converted; approximate: false
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
assert [|.gcd.gcd!property.inv#0|]
converted; approximate: true
assert [|.gcd.gcd!property.inv#0|]
converted; approximate: false
.gcd.gcd	.gcd.gcd!.head#0	0	.gcd.gcd!property.inv#0	source
assert [|.gcd.gcd!property.inv#0|]
-/
#guard_msgs in
#eval show IO Unit from do
  cut (gapping (nm ["res", "completionRaise"]) 1) raiseBefore
  cut table raiseBefore
  cut (gapping Res.intMod.name 2) (gcdWith notOne)
  cut table (gcdWith notOne)

/-! ### The gaps a check may come after

A gap stops every path of Core's that reaches it, where the source's run goes on.  In `halving`,
with the raising remainder a gap, the loop's back edge is gone in Core, so `done.0` is reached only
from the entry, where `s` is `1`, and Core proves the remainder's nonzero check there; but the
source runs round the loop and comes to `done.0` with `s` zero, as from `(3, 2)`.  So each check
records the gaps that may come before it, by their own checks (`Convert.Statement.gapsBefore`):
here the remainder's, which each other check of the function records; with the test table, which
lowers the remainder, there is none. -/

/-- A loop that takes `x` to `x % b` until it is `1`, `s` zero once round, then the remainder of
`a` by `s`. -/
private def halving := "module t {
  func @t.f(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {
    entry.0(%a.0 : res.Value, %b.0 : res.Value):
      %one.0 : res.Value = res.intLit(1)
      %zero.0 : res.Value = res.intLit(0)
      jump ^head.0(%a.0, %one.0)
    head.0(%x.0 : res.Value, %s.0 : res.Value):
      %ne.0 : base.Bool = res.intNe(%x.0, %one.0)
      branch(%ne.0) ^body.0() ^done.0()
    body.0():
      %y.0 : res.Value = res.intModMayRaise(%x.0, %b.0) ^err.0()
      jump ^head.0(%y.0, %zero.0)
    done.0():
      %t.0 : res.Value = res.intMod(%a.0, %s.0)
      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%t.0)
      ret(%ok.0)
    err.0(%e.0 : res.Value):
      %r.0 : base.Except(res.Value, res.Value) = base.error[res.Value, res.Value](%e.0)
      ret(%r.0)
  }
}"

/-- Run the chain to Core by `tbl` on `text` and print each check of the table, its label, and
the gaps it records. -/
private def recorded (tbl : Lower.Table S C) (text : String) : IO Unit := do
  let m ← IO.ofExcept ((← Module.read Res.env text "t.dyn").mapError toString)
  match Lower.Pipeline.toCore tbl m with
  | .error e => IO.println s!"refused: {e}"
  | .ok (stages, c) =>
    IO.ofExcept (ToyCore.premises c)
    IO.println s!"approximate: {stages.threaded.stage.approximate}"
    for st in c.statements do
      if st.role matches .asserts _ then
        IO.println s!"{st.label} ({st.place.word}): gaps before {st.gapsBefore.toList}"

/--
info: approximate: true
.t.f!fault.x#1 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#2 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!unmodelled.u#0 (command): gaps before []
.t.f!fault^.body#0 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#3 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.x#4 (command): gaps before [.t.f!unmodelled.u#0]
.t.f!fault.u#1 (command): gaps before [.t.f!unmodelled.u#0]
approximate: false
.t.f!fault.x#1 (command): gaps before []
.t.f!fault.x#2 (command): gaps before []
.t.f!fault.x#3 (command): gaps before []
.t.f!fault.x#4 (command): gaps before []
.t.f!fault.x#5 (command): gaps before []
.t.f!fault.x#6 (command): gaps before []
.t.f!fault.u#0 (command): gaps before []
-/
#guard_msgs in
#eval show IO Unit from do
  recorded (gapping (nm ["res", "intModMayRaise"]) 2 (exits := 2)) halving
  recorded table halving

/-! Over calls, a check records the gaps of its procedure and of each it calls, and a call's
precondition those of each caller's, over the calls of the source, of the module converted and
of the code the lowering removed.  In `cut`, with the sum a gap, the lowering drops the call of
`need` after it, which the exact twin shows failing `need`'s precondition: the precondition
records the gap all the same, and with the sum lowered it records none.  So it does where the
call it drops is a fragment's, of the operation after the gap (`madeCall`).  In `caller`, the checks after the call of `branch` record the gap
`branch` holds on one arm.  A check of a callee's body is proved for every input its `requires`
allows, so a gap on a caller's path to the call does not weaken it: in `intoCallee`, `need`'s check
records no gap of `cut`'s, and on the exact twin Core's run of `need` fails it at `0`, which only
the gap's arm passes, as the twin's run of `cut` does. -/

/-- The test policy's table over `CoreToy`, `core.add` a gap where `gap`, and `core.sub` a call
of `@toy.need` with its first operand, as a fragment that checks an operation's domain by a
helper calls it. -/
private def toyTable (gap : Bool) : Lower.Table CoreToy.env CoreToy.env :=
  let std := Lower.Table.ofPolicy CoreToy.env CoreToy.env
  { std with type := pure, insn := fun ls i => match i with
    | .apply _ _ r ts args _ _ =>
      if gap && r.name == nm ["core", "add"] then
        Fragment.buildRaw #[Base.Int, Base.Int] 1 (approximate := true) fun _ _ => Lower.unmodelled
      else if r.name == nm ["core", "sub"] then
        Fragment.build [Base.Int, Base.Int] [[Base.Int]] fun a _ ok => do
          let g := Base.Fn [Base.Int] Base.Int
          let f := Val.ofId g (← Build.emitFunc (nm ["toy", "need"]) g)
          Base.jump (ok.bind (← Base.callCode f (.cons a .nil)))
      else Fragment.sameOp r.name ts.args args.size
    | _ => std.insn ls i }

/-- Run the chain to Core by `toyTable gap` on `text`, print each check of the table and the gaps
it records, then Core's run of each function of `runs` on its inputs. -/
private def recordedOver (gap : Bool) (text : String)
    (runs : List (String × List ToyCore.Input) := []) : IO Unit := do
  let m ← IO.ofExcept (← ToyCore.read text)
  let (_, c) ← IO.ofExcept ((Lower.Pipeline.toCore (toyTable gap) m).mapError toString)
  IO.ofExcept (ToyCore.premises c)
  for st in c.statements do
    if st.role matches .asserts _ then
      IO.println s!"{st.label} ({st.place.word}): gaps before {st.gapsBefore.toList}"
  for (f, inputs) in runs do
    let seen := match ← IO.ofExcept (Convert.Exec.run c (nm ["toy", f]) (inputs.map (·.core))) with
      | .assertionFailed l => s!"failed {l}"
      | r => toString (ToyCore.seenCore r)
    IO.println s!"Core's run of {f}: {seen}"

/-- `cut` calls `need`, whose `requires` asks for a positive argument, at `0 + 0`; `survives` at
`1`. -/
private def cutCall := "module toy {
  func @toy.need(%n.0 : base.Int) -> base.Int
    requires {
      req.0():
        %ok.0 : base.Bool = core.gt(%n.0, 0)
        ret(%ok.0)
    }
  {
    entry.0(%n.0 : base.Int):
      %v.0 : base.Bool = core.gt(%n.0, 0)
      %a.0 : base.Unit = core.assertProperty(%v.0)
      ret(%n.0)
  }
  func @toy.cut() -> base.Int {
    entry.0():
      %x.0 : base.Int = core.add(0, 0)
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.need, %x.0)
      ret(%r.0)
  }
  func @toy.survives() -> base.Int {
    entry.0():
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.need, 1)
      ret(%r.0)
  }
}"

/-- `cut` takes `0 + 0` less `0`, which the table lowers to a call of `need`, whose `requires` asks
for a positive argument. -/
private def madeCall := "module toy {
  func @toy.need(%n.0 : base.Int) -> base.Int
    requires {
      req.0():
        %ok.0 : base.Bool = core.gt(%n.0, 0)
        ret(%ok.0)
    }
  {
    entry.0(%n.0 : base.Int):
      ret(%n.0)
  }
  func @toy.cut() -> base.Int {
    entry.0():
      %x.0 : base.Int = core.add(0, 0)
      %r.0 : base.Int = core.sub(%x.0, 0)
      ret(%r.0)
  }
}"

/-- `branch` sums on one arm; `caller` calls it, checks the result, and passes it to the model
`need`, whose `requires` asks for a positive argument. -/
private def afterCall := "module toy {
  func @toy.branch(%b.0 : base.Bool) -> base.Int {
    entry.0(%b.0 : base.Bool):
      branch(%b.0) ^gap.0() ^other.0()
    gap.0():
      %g.0 : base.Int = core.add(0, 0)
      ret(%g.0)
    other.0():
      ret(1)
  }
  extern func @toy.need(%n.0 : base.Int) -> base.Unit
    requires {
      req.0():
        %ok.0 : base.Bool = core.gt(%n.0, 0)
        ret(%ok.0)
    }
  func @toy.caller(%b.0 : base.Bool) -> base.Int {
    entry.0(%b.0 : base.Bool):
      %x.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.branch, %b.0)
      %ok.0 : base.Bool = core.gt(%x.0, 0)
      %a.0 : base.Unit = core.assertProperty(%ok.0)
      %u.0 : base.Unit = base.callCode[[base.Int], base.Unit](@toy.need, %x.0)
      ret(%x.0)
  }
}"

/-- `cut` sums on one arm and passes the sum, or `1` on the other, to `need`, which checks that its
argument is positive and has no `requires`. -/
private def intoCallee := "module toy {
  func @toy.need(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %ok.0 : base.Bool = core.gt(%n.0, 0)
      %a.0 : base.Unit = core.assertProperty(%ok.0)
      ret(%n.0)
  }
  func @toy.cut(%flag.0 : base.Bool) -> base.Int {
    entry.0(%flag.0 : base.Bool):
      branch(%flag.0) ^gap.0() ^good.0()
    gap.0():
      %g.0 : base.Int = core.add(0, 0)
      jump ^call.0(%g.0)
    good.0():
      jump ^call.0(1)
    call.0(%x.0 : base.Int):
      %v.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.need, %x.0)
      ret(%v.0)
  }
}"

/--
info: .toy.need!fault$.toy.need$@requires.0 (precondition): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!property.a#0 (command): gaps before []
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.entry#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before []
.toy.need!property.a#0 (command): gaps before []
Core's run of cut: failed .toy.need!fault$.toy.need$@requires.0
Core's run of survives: returned 1
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before [.toy.cut!unmodelled.u#0]
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.entry#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!fault$.toy.need$@requires.0 (precondition): gaps before []
Core's run of cut: failed .toy.need!fault$.toy.need$@requires.0
.toy.branch!unmodelled.u#0 (command): gaps before []
.toy.branch!fault^.gap#0 (command): gaps before [.toy.branch!unmodelled.u#0]
.toy.need!property$.toy.need$@requires.0 (precondition): gaps before [.toy.branch!unmodelled.u#0]
.toy.caller!property.a#0 (command): gaps before [.toy.branch!unmodelled.u#0]
.toy.need!property$.toy.need$@requires.0 (precondition): gaps before []
.toy.caller!property.a#0 (command): gaps before []
.toy.need!property.a#0 (command): gaps before []
.toy.cut!unmodelled.u#0 (command): gaps before []
.toy.cut!fault^.gap#0 (command): gaps before [.toy.cut!unmodelled.u#0]
.toy.need!property.a#0 (command): gaps before []
Core's run of need: failed .toy.need!property.a#0
Core's run of cut: failed .toy.need!property.a#0
-/
#guard_msgs in
#eval show IO Unit from do
  recordedOver true cutCall
  recordedOver false cutCall [("cut", []), ("survives", [])]
  recordedOver true madeCall
  recordedOver false madeCall [("cut", [])]
  recordedOver true afterCall
  recordedOver false afterCall
  recordedOver true intoCallee
  recordedOver false intoCallee [("need", [.int 0]), ("cut", [.bool true])]

/-- How `splitGapping`'s gap has its `false`: defined in the block before the gap's (`before`),
passed by that block's jump (`jump`), or carried around a loop, whose head takes it with a flag
`true` on entry, its back edge passing it on with `false`, and goes to the gap when the flag is
`false` (`loop`). -/
private inductive Carry where
  | before | jump | loop

/-- `table`, but that the operation `op` of `operands` operands is an unflagged gap whose `false`
is defined before the gap's block and reaches the gap as `carry` says. -/
private def splitGapping (op : Name) (operands : Nat) (carry : Carry) : Lower.Table S C :=
  { table with
    insn := fun ls i =>
      match i with
      | .apply _ _ r _ _ _ _ =>
        if r.name == op then
          Fragment.buildRaw (Array.replicate operands CoreRes.Value) 1 fun _ _ => do
            let no ← Emit.bool (.str .base "no") false
            let gap ← Build.Raw.freshLabel "gap"
            let cond ← match carry with
              | .before => do
                Build.Raw.jump (Build.Raw.goto gap)
                Build.Raw.startBlock gap
                pure no
              | .jump => do
                Build.Raw.jump (Build.Raw.goto gap #[no.id])
                pure (Val.ofId Base.Bool (← Build.Raw.startBlockWith gap (.str .base "p") Base.Bool))
              | .loop => do
                let yes ← Emit.bool (.str .base "yes") true
                let head ← Build.Raw.freshLabel "head"
                Build.Raw.jump (Build.Raw.goto head #[no.id, yes.id])
                let p ← Build.freshVal (.str .base "p") Base.Bool
                let again ← Build.freshVal (.str .base "again") Base.Bool
                Build.Raw.startBlock head #[p, again]
                Build.Raw.branch again.id (Build.Raw.goto head #[p.id, no.id])
                  (Build.Raw.goto gap #[p.id])
                pure (Val.ofId Base.Bool (← Build.Raw.startBlockWith gap (.str .base "q") Base.Bool))
            discard <| Lower.assertion .unmodelled cond
            discard <| Lower.assumption .lowering cond (stem := "v")
            Base.unreachable
        else table.insn ls i
      | .const .. => table.insn ls i }

-- A gap built without the flag approximates all the same: the table reads the gap in the function
-- it lowered (`Lower.holdsGap`), wherever its `false` may come from, the gap's block, a block before
-- it, a jump, or a loop's back edge, so the lowered stage and the program are for verification
-- only, and Core's run is refused; the twin, without the gap, is exact and runs.
/--
info: unflagged gap: lowered approximate: true; converted approximate: true; approximate: not executed
its false a block before: lowered approximate: true; converted approximate: true; approximate: not executed
its false passed by a jump: lowered approximate: true; converted approximate: true; approximate: not executed
its false carried around a loop: lowered approximate: true; converted approximate: true; approximate: not executed
no gap: lowered approximate: false; converted approximate: false; returned 4
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Res.env raiseBefore "t.dyn").mapError toString)
  let raise := nm ["res", "completionRaise"]
  let unflagged := gapping raise 1 (flagged := false)
  for (name, tbl) in [("unflagged gap", unflagged),
      ("its false a block before", splitGapping raise 1 .before),
      ("its false passed by a jump", splitGapping raise 1 .jump),
      ("its false carried around a loop", splitGapping raise 1 .loop), ("no gap", table)] do
    match Lower.Pipeline.toCore tbl m with
    | .error e => IO.println s!"{name}: refused: {e}"
    | .ok (stages, c) =>
      IO.ofExcept (ToyCore.premises c)
      let run := match Convert.Exec.run c (nm ["gcd", "gcd"]) [boxed 12, boxed 8] with
        | .ok r => toString (seenCore r)
        | .error e => e
      IO.println s!"{name}: lowered approximate: {stages.lowered.approximate}; \
        converted approximate: {c.approximate}; {run}"

/-! A loop invariant whose loop a gap cut off is checked where its block is entered, its region
written into the body, where it runs: an assumption there would cut off every path after it where
it is false, which at a loop's head is an implication; a call would go through, a choice take one
value, and a free binder hold where its body is not defined, where a head's visit reads them as a
specification, and the conversion refuses a free binder in it.  So such an invariant is refused
where its region assumes, chooses or binds freely, and the lowering refuses a call in any
invariant, which writes; their twin, whose fragment does none of these, converts. -/

/-- A loop whose body applies `res.intMod`, which `assumingGap` makes a gap, so the lowering drops
the latch; its invariant applies `res.intModMayRaise`. -/
private def lostHead := "module t {
  func @t.g(%x.0 : res.Value) -> res.Value {
    entry.0(%x.0 : res.Value):
      ret(%x.0)
  }
  func @t.f(%a.0 : res.Value, %b.0 : res.Value) -> res.Value {
    entry.0(%a.0 : res.Value, %b.0 : res.Value):
      jump ^head.0(%a.0)
    head.0(%a.1 : res.Value):
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %one.0 : res.Value = res.intLit(1)
          %r.0 : res.Value = res.intModMayRaise(%a.1, %one.0) ^fail.0()
          %c.0 : base.Bool = res.intNe(%r.0, %one.0)
          ret(%c.0)
        fail.0(%e.0 : res.Value):
          ret(false)
      }
      %z.0 : res.Value = res.intLit(0)
      %n.0 : base.Bool = res.intNe(%b.0, %z.0)
      branch(%n.0) ^body.0() ^exit.0()
    body.0():
      %t.0 : res.Value = res.intMod(%a.1, %b.0)
      jump ^head.0(%t.0)
    exit.0():
      ret(%a.1)
  }
}"

/-- What `filledGap`'s `res.intModMayRaise` delivers: a bare assumption of `false` then its first
operand, the call of `@t.g` on it, a chosen value, or its first operand after a free binder whose
body is defined nowhere. -/
private inductive Fill where
  | assume | call | choose | free

/-- `gapping` `res.intMod`, and, given a `fill`, `res.intModMayRaise` filled with it. -/
private def filledGap (fill : Option Fill) : Lower.Table S C :=
  let gapped := gapping Res.intMod.name 2
  { gapped with
    insn := fun ls i =>
      match i, fill with
      | .apply _ _ r _ _ _ _, some fill =>
        if r.name == Res.intModMayRaise.name then
          Fragment.build [CoreRes.Value, CoreRes.Value] [[CoreRes.Value], [CoreRes.Value]]
            fun lhs _ ok _ => do
              match fill with
              | .assume =>
                discard <| Lower.assumption .lowering (← Emit.bool (.str .base "no") false) "trusted"
                Base.jump (ok.bind lhs)
              | .call =>
                let g := Base.Fn [CoreRes.Value] CoreRes.Value
                let f := Val.ofId g (← Build.emitFunc (.str (.str .base "t") "g") g)
                Base.jump (ok.bind (← Base.callCode f (.cons lhs .nil)))
              | .choose => Base.jump (ok.bind (← Core.Vocab.choose))
              | .free =>
                discard <| Core.Vocab.forallIntFree fun (_ : Val C Base.Int) done => do
                  discard <| Lower.assertion .fault (← Emit.bool (.str .base "no") false)
                  Base.jump (done.bind (← Emit.bool (.str .base "never") false))
                Base.jump (ok.bind lhs)
        else gapped.insn ls i
      | _, _ => gapped.insn ls i }

/--
info: assume: refused, its invariant applying .core.assumeLowering
call: refused by the lowering, its invariant applying .res.intModMayRaise
choose: refused, its invariant applying .core.choose
free: refused, its invariant applying .core.forallIntFree
twin: converted
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, fill) in [("assume", some Fill.assume), ("call", some .call), ("choose", some .choose),
      ("free", some .free), ("twin", none)] do
    let m ← IO.ofExcept ((← Module.read Res.env lostHead "t.dyn").mapError toString)
    match Lower.Pipeline.toCore (filledGap fill) m with
    | .error (.chain { reason := .invariants (.notSpecInLostHead ⟨.num (.str .base "head") 0⟩ op), .. }) =>
      IO.println s!"{name}: refused, its invariant applying {op.escaped}"
    | .error (.chain { reason := .lower (.invariantWrites op), .. }) =>
      IO.println s!"{name}: refused by the lowering, its invariant applying {op.escaped}"
    | .error e => IO.println s!"{name}: refused for another reason: {e}"
    | .ok (_, c) =>
      IO.ofExcept (ToyCore.premises c)
      IO.println s!"{name}: converted"

/-! ## The loop-head pass -/

/-- A loop whose head starts with two facts, about its two parameters. -/
private def counted := "module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires \"a is an integer\" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires \"b is a natural number\" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    } {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %isA.0 : base.Bool = core.isInteger(%a.1)
      %fa.0 : base.Unit = core.assertFault(%isA.0)
      %ua.0 : base.Unit = core.assumeFact(%isA.0)
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %nonneg.0 : base.Bool = core.ge(%x.0, 0)
      %fb.0 : base.Unit = core.assertFault(%nonneg.0)
      %ub.0 : base.Unit = core.assumeFact(%nonneg.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}"


/-- Read the module `text` over `CoreRes`, which has no instruction successors, mark its loop
heads' items and print the result and whether it is monitored, then lower its cases, demote and thread it and convert it,
print its invariants' catalog, and compare the demoted stage with Core, and with `text`, on the
grid.  With `twin`, the chain runs on the module `twin` instead and `text` stays the source: the
stages a pass that wrote `twin`'s invariants would make of `text`. -/
private def marked (text : String) (f : List String) (arity : Nat := 2) (twin : Option String := none) :
    IO Unit := do
  match ← Module.read CoreRes.env text "t.dyn", ← Module.read CoreRes.env (twin.getD text) "t.dyn" with
  | .error e, _ | _, .error e => IO.println e
  | .ok source, .ok m =>
    if h : NoSuccessors m.raw then
      match (Lower.Stage.of m).next m h |>.invariants with
      | .error e => IO.println (toString e)
      | .ok s =>
        IO.println (toString s.module)
        IO.println s!"monitored: {s.monitored}"
        match s.cases >>= (·.demote) with
        | .error e => IO.println (toString e)
        | .ok demoted =>
          match demoted.thread with
          | .error e => IO.println (toString e)
          | .ok t =>
            match ToyCore.premised t.toCore with
            | .error e => IO.println (toString e)
            | .ok c =>
              IO.print c.catalogText
              compare source demoted c (nm f) arity
    else IO.println "an instruction has successors"

/--
info: module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires "a is an integer" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires "b is a natural number" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    }
  {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fa.0 : base.Unit = base.loopInvariant {
        inv.0():
          %isA.1 : base.Bool = core.isInteger(%a.1)
          ret(%isA.1)
      }
      %fb.0 : base.Unit = base.loopInvariant {
        inv.1():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.counted	.counted!.head#0	0	.counted!fault.fa#0	fact
.counted	.counted!.head#0	1	.counted!fault.fb#0	fact
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked counted ["counted"]

/-- A loop that checks that `b` is not negative at its head and takes 2 from it each time round:
from an odd `b` the source faults where `b` is `-1`, as on `(0, 3)`. -/
private def byTwo := "module byTwo {
  func @byTwo(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %nonneg.0 : base.Bool = core.ge(%x.0, 0)
      %fb.0 : base.Unit = core.assertFault(%nonneg.0)
      %ub.0 : base.Unit = core.assumeFact(%nonneg.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 2)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}"

-- Core's run stops at the fact's invariant on every input where the source faults.
/--
info: module byTwo {
  func @byTwo(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fb.0 : base.Unit = base.loopInvariant {
        inv.0():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 2)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.byTwo	.byTwo!.head#0	0	.byTwo!fault.fb#0	fact
dyn and core agree on 32 inputs, Core's run stops at the specification on 77, on 77 of them at a fact's invariant where the source faults
-/
#guard_msgs in
#eval marked byTwo ["byTwo"]

-- The twin: the stages of the loop whose fact is that `b` is an integer, which a pass writing
-- that weaker invariant would make of `byTwo`.  Core's run and the demoted stage agree on every
-- input, and on each where the source faults neither does.
/--
info: module byTwo {
  func @byTwo(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fb.0 : base.Unit = base.loopInvariant {
        inv.0():
          %nonneg.1 : base.Bool = core.isInteger(%b.1)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 2)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.byTwo	.byTwo!.head#0	0	.byTwo!fault.fb#0	fact
they disagree on 77 inputs
#[-7, -3]: source failed fault, dyn returned -7, core returned -7
#[-7, -2]: source failed fault, dyn returned -7, core returned -7
#[-7, -1]: source failed fault, dyn returned -7, core returned -7
-/
#guard_msgs in
#eval marked byTwo ["byTwo"] (twin := byTwo.replace "%nonneg.0 : base.Bool = core.ge(%x.0, 0)"
  "%nonneg.0 : base.Bool = core.isInteger(%b.1)")

-- An assertion that restates nothing ends the items: the fact about `b` after it is no item.
-- On the input that counts down from `10 ^ 20` neither run finishes, and both runs say their fuel
-- ran out, Core's where it ran out inside an expression.
/--
info: module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires "a is an integer" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires "b is a natural number" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    }
  {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %isA.0 : base.Bool = core.isInteger(%a.1)
      %fa.0 : base.Unit = core.assertProperty(%isA.0)
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %nonneg.0 : base.Bool = core.ge(%x.0, 0)
      %fb.0 : base.Unit = core.assertFault(%nonneg.0)
      %ub.0 : base.Unit = core.assumeFact(%nonneg.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: false
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked (counted.replace "      %fa.0 : base.Unit = core.assertFault(%isA.0)
      %ua.0 : base.Unit = core.assumeFact(%isA.0)
" "      %fa.0 : base.Unit = core.assertProperty(%isA.0)
") ["counted"]

-- Two latches, one the arm of a branch that may also leave the loop: one head.
/--
info: module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires "a is an integer" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires "b is a natural number" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    }
  {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fa.0 : base.Unit = base.loopInvariant {
        inv.0():
          %isA.1 : base.Bool = core.isInteger(%a.1)
          ret(%isA.1)
      }
      %fb.0 : base.Unit = base.loopInvariant {
        inv.1():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      %big.0 : base.Bool = core.gt(%y.0, 5)
      branch(%big.0) ^head.0(%a.1, %r.0) ^again.0()
    again.0():
      %even.0 : base.Bool = core.gt(%y.0, 2)
      branch(%even.0) ^done.0() ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.counted	.counted!.head#0	0	.counted!fault.fa#0	fact
.counted	.counted!.head#0	1	.counted!fault.fb#0	fact
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked (counted.replace "      jump ^head.0(%a.1, %r.0)
    done.0():" "      %big.0 : base.Bool = core.gt(%y.0, 5)
      branch(%big.0) ^head.0(%a.1, %r.0) ^again.0()
    again.0():
      %even.0 : base.Bool = core.gt(%y.0, 2)
      branch(%even.0) ^done.0() ^head.0(%a.1, %r.0)
    done.0():") ["counted"]

/-- `counted` with a gap, that `b` is an integer, before the fact about `b`. -/
private def gapped : String :=
  counted.replace "      %x.0 : base.Int = core.getInteger_value(%b.1)
" "      %isB.0 : base.Bool = core.isInteger(%b.1)
      %gb.0 : base.Unit = core.assertUnmodelled(%isB.0)
      %vb.0 : base.Unit = core.assumeLowering(%isB.0)
      %x.0 : base.Int = core.getInteger_value(%b.1)
"


-- A gap at the head is an item, before the fact after it.
/--
info: module counted {
  func @counted(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value)
    requires "a is an integer" {
      pre.0():
        %ia.0 : base.Bool = core.isInteger(%a.0)
        ret(%ia.0)
    }
    requires "b is a natural number" {
      pre.1():
        %ib.0 : base.Bool = core.isInteger(%b.0)
        branch(%ib.0) ^int.0() ^none.0()
      int.0():
        %n.0 : base.Int = core.getInteger_value(%b.0)
        %ge.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ge.0)
      none.0():
        ret(false)
    }
  {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %fa.0 : base.Unit = base.loopInvariant {
        inv.0():
          %isA.1 : base.Bool = core.isInteger(%a.1)
          ret(%isA.1)
      }
      %gb.0 : base.Unit = base.loopInvariant {
        inv.1():
          %isA.2 : base.Bool = core.isInteger(%a.1)
          %isB.1 : base.Bool = core.isInteger(%b.1)
          ret(%isB.1)
      }
      %fb.0 : base.Unit = base.loopInvariant {
        inv.2():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %nonneg.1 : base.Bool = core.ge(%x.1, 0)
          ret(%nonneg.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.1)
      ret(%ok.0)
  }
}

monitored: true
.counted	.counted!.head#0	0	.counted!fault.fa#0	fact
.counted	.counted!.head#0	1	.counted!unmodelled.gb#0	gap
.counted	.counted!.head#0	2	.counted!fault.fb#0	fact
dyn and core agree on 63 inputs, Core's run stops at the specification on 46
-/
#guard_msgs in
#eval marked gapped ["counted"]

private def irreducible (fact : String := "      %fl.0 : base.Unit = core.assertFault(%ge.0)
      %ul.0 : base.Unit = core.assumeFact(%ge.0)
") := s!"module irreducible \{
  func @irreducible(%a.0 : core.Value) -> base.Except(core.Value, core.Value) \{
    entry.0(%a.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %p.0 : base.Bool = core.gt(%x.0, 0)
      branch(%p.0) ^left.0(%x.0) ^right.0(%x.0)
    left.0(%l.0 : base.Int):
      %ge.0 : base.Bool = core.ge(%l.0, -100)
{fact}      %l.1 : base.Int = core.sub(%l.0, 1)
      %more.0 : base.Bool = core.gt(%l.1, 0)
      branch(%more.0) ^right.0(%l.1) ^done.0()
    right.0(%r.0 : base.Int):
      %r.1 : base.Int = core.sub(%r.0, 1)
      %more.1 : base.Bool = core.gt(%r.1, 0)
      branch(%more.1) ^left.0(%r.1) ^done.0()
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
}"


-- An irreducible cycle has no head: its facts stay as they are, and the conversion refuses it.
/--
info: module irreducible {
  func @irreducible(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %p.0 : base.Bool = core.gt(%x.0, 0)
      branch(%p.0) ^left.0(%x.0) ^right.0(%x.0)
    left.0(%l.0 : base.Int):
      %ge.0 : base.Bool = core.ge(%l.0, -100)
      %fl.0 : base.Unit = core.assertFault(%ge.0)
      %ul.0 : base.Unit = core.assumeFact(%ge.0)
      %l.1 : base.Int = core.sub(%l.0, 1)
      %more.0 : base.Bool = core.gt(%l.1, 0)
      branch(%more.0) ^right.0(%l.1) ^done.0()
    right.0(%r.0 : base.Int):
      %r.1 : base.Int = core.sub(%r.0, 1)
      %more.1 : base.Bool = core.gt(%r.1, 0)
      branch(%more.1) ^left.0(%r.1) ^done.0()
    done.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
}

monitored: false
.irreducible:.cases#3:1: a cycle through ^.left#0 has more than one entry, so no loop head dominates it and Core's verifier cannot cut it
-/
#guard_msgs in
#eval marked irreducible ["irreducible"] (arity := 1)

private def plainCount := "module count {
  func @count(%n.0 : core.Value, %m.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%n.0 : core.Value, %m.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%n.0)
      %y.0 : base.Int = core.getInteger_value(%m.0)
      %zero.0 : base.Int = const 0
      %f.0 : base.Bool = const false
      jump ^loop.0(%x.0, %zero.0, %f.0)
    loop.0(%i.0 : base.Int, %acc.0 : base.Int, %odd.0 : base.Bool):
      %pos.0 : base.Bool = core.gt(%i.0, 0)
      branch(%pos.0) ^step.0() ^exit.0()
    step.0():
      %i.1 : base.Int = core.sub(%i.0, 1)
      %sum.0 : base.Int = core.add(%acc.0, %i.0)
      %acc.1 : base.Int = core.add(%sum.0, %y.0)
      %odd.1 : base.Bool = core.boolNot(%odd.0)
      jump ^loop.0(%i.1, %acc.1, %odd.1)
    exit.0():
      branch(%odd.0) ^negate.0() ^keep.0()
    negate.0():
      %neg.0 : base.Int = core.neg(%acc.0)
      jump ^finish.0(%neg.0)
    keep.0():
      jump ^finish.0(%acc.0)
    finish.0(%res.0 : base.Int):
      %v.0 : core.Value = core.integer(%res.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
  }
}"



-- A loop without facts has no invariant.
/--
info: module count {
  func @count(%n.0 : core.Value, %m.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%n.0 : core.Value, %m.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%n.0)
      %y.0 : base.Int = core.getInteger_value(%m.0)
      jump ^loop.0(%x.0, 0, false)
    loop.0(%i.0 : base.Int, %acc.0 : base.Int, %odd.0 : base.Bool):
      %pos.0 : base.Bool = core.gt(%i.0, 0)
      branch(%pos.0) ^step.0() ^exit.0()
    step.0():
      %i.1 : base.Int = core.sub(%i.0, 1)
      %sum.0 : base.Int = core.add(%acc.0, %i.0)
      %acc.1 : base.Int = core.add(%sum.0, %y.0)
      %odd.1 : base.Bool = core.boolNot(%odd.0)
      jump ^loop.0(%i.1, %acc.1, %odd.1)
    exit.0():
      branch(%odd.0) ^negate.0() ^keep.0()
    negate.0():
      %neg.0 : base.Int = core.neg(%acc.0)
      jump ^finish.0(%neg.0)
    keep.0():
      jump ^finish.0(%acc.0)
    finish.0(%res.0 : base.Int):
      %v.0 : core.Value = core.integer(%res.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
  }
}

monitored: false
dyn and core agree on 109 inputs
-/
#guard_msgs in
#eval marked plainCount ["count"]

/-! ## A run of the loop-head pass's stage

The pass makes a check that a run makes into a loop invariant, which Dyn's engine skips, so its
stage is monitored and feeds no run on Dyn's engine (`Stage.exact`); the stage before it is
exact.  `counted` on `(3, -1)`, whose fact that `b` is not negative is false at its head: before
the pass Dyn's engine fails the fact, after it, run all the same, it returns. -/

/-- What Dyn's engine is seen to do running function `f` of the stage `s` on `inputs`, whatever
the stage claims. -/
private def dynRun {β : Type} {P : Module.Raw CoreRes.env β → Prop} (s : Lower.Stage CoreRes.env β P)
    (f : Name) (inputs : Array Int) : String :=
  match runner s.module f with
  | .error e => e
  | .ok run => toString (run inputs)

/--
info: before: exact true, on (3, -1): failed fault
after: exact false, on (3, -1): returned 3
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read CoreRes.env counted "t.dyn").mapError toString)
  if h : NoSuccessors m.raw then
    let before := (Lower.Stage.of m).next m h
    let after ← IO.ofExcept (before.invariants.mapError toString)
    let f := nm ["counted"]
    IO.println s!"before: exact {before.exact}, on (3, -1): {dynRun before f #[3, -1]}"
    IO.println s!"after: exact {after.exact}, on (3, -1): {dynRun after f #[3, -1]}"
  else IO.println "an instruction has successors"

/-! ## Threading without a heap

`CoreRes`'s policy has no object types, so its target has no allocation counter and no value holds
a reference: threading states nothing of either, and an entry, a call of an extern and the havoc
of the state thread and convert.  A havoc the module states itself, which threading interprets
for verification only, makes the threaded stage approximate. -/

/-- Read `text` over `CoreRes`, lower its cases, demote and thread it with `entries`, convert it,
and print the threaded module. -/
private def threadRes (text : String) (entries : List String := []) : IO Unit := do
  match ← Module.read CoreRes.env text "res.dyn" with
  | .error e => IO.println e
  | .ok m =>
    let .ok m := ToyCore.sourced m | IO.println "not well formed"
    match (Lower.Stage.of m).cases >>= (·.demote) with
    | .error e => IO.println e
    | .ok demoted =>
      match demoted.thread (fun f => entries.any (nm ["res", ·] == f)) with
      | .error e => IO.println e
      | .ok t =>
        IO.println t.stage.module
        IO.println s!"approximate: {t.stage.approximate}"
        match ToyCore.premised t.toCore with
        | .ok _ => IO.println "converts"
        | .error e => IO.println e

/--
info: module res {
  extern func @res.ext(%x.0 : base.Int) -> base.Int
  func @res.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %u.0 : base.Unit = const unit
      jump ^call.0()
    call.0():
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@res.ext, %x.0)
      ret(%y.0)
  }
}

approximate: true
converts
-/
#guard_msgs in
#eval threadRes (entries := ["main"]) "module res {
  extern func @res.ext(%x.0 : base.Int) -> base.Int
  func @res.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %u.0 : base.Unit = core.havocState
      jump ^call.0()
    call.0():
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@res.ext, %x.0)
      ret(%y.0)
  }
}"


-- A call bracket at a head is no computation of its items: `core.callState` ends the leading
-- instructions, so the fact that reads `core.atCall` stays where it is, and the bracket whole.
-- Promoted, the fact's region would read `core.atCall` without its `core.callState`, and the
-- conversion would read the head outside any bracket.  The twin, without the bracket, has its fact
-- made a loop invariant.  Both stop at the demotion, which refuses the head's cell.
private def bracketHead (bracket : Bool) : String :=
  let lead := if bracket then "      %begin.0 : base.Unit = core.callState
      %yes.0 : base.Bool = core.atCall[base.Bool](true)
" else "      %yes.0 : base.Bool = core.ge(1, 0)
"
  s!"module t \{
  func @t.main() -> base.Int \{
    entry.0():
      jump ^head.0()
    head.0():
{lead}      %check.0 : base.Unit = core.assertFault(%yes.0)
      %fact.0 : base.Unit = core.assumeFact(%yes.0)
      %cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      branch(false) ^head.0() ^out.0()
    out.0():
      ret(0)
  }
}"

/--
info: module t {
  func @t.main() -> base.Int {
    entry.0():
      jump ^head.0()
    head.0():
      %begin.0 : base.Unit = core.callState
      %yes.0 : base.Bool = core.atCall[base.Bool](true)
      %check.0 : base.Unit = core.assertFault(%yes.0)
      %fact.0 : base.Unit = core.assumeFact(%yes.0)
      %cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      branch(false) ^head.0() ^out.0()
    out.0():
      ret(0)
  }
}

monitored: false
.t.main: demote: .t.main: a reference of the function is not a private cell
-/
#guard_msgs in
#eval marked (bracketHead true) ["t", "main"] (arity := 0)

/--
info: module t {
  func @t.main() -> base.Int {
    entry.0():
      jump ^head.0()
    head.0():
      %check.0 : base.Unit = base.loopInvariant {
        inv.0():
          %yes.1 : base.Bool = core.ge(1, 0)
          ret(%yes.1)
      }
      %cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      branch(false) ^head.0() ^out.0()
    out.0():
      ret(0)
  }
}

monitored: true
.t.main: demote: .t.main: a reference of the function is not a private cell
-/
#guard_msgs in
#eval marked (bracketHead false) ["t", "main"] (arity := 0)

end Strata.Dyn.StagesTest
