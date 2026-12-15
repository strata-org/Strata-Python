/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.ToyCore
import StrataDynTest.Lower.Envs
import all StrataDyn.Lower.Pipeline
import StrataDyn.Lower.Fragment.Build
import StrataDyn.DSL
import all StrataDyn.Core.Policy
meta import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.Envs
meta import all StrataDyn.Lower.Pipeline
meta import StrataDyn.Lower.Fragment.Build
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A logical binder in a body, through case lowering, demotion and threading

A body over `CoreRes` whose join block states a bounded universal, `core.forallInt`, whose region
reads the join's parameter: case lowering keeps the binder's regions and lowers their control
(`casesUnder`), demotion leaves them and gives the parameter a cell read where the join starts,
under the name the region reads (`demoteUnder`), threading leaves them, which read no heap here,
and the conversion turns the binder into Core's quantifier.  The strict shape is mainline's and
refuses the binder (`CasesInput`); the stage's (`CasesInputUnder Core.keepsRegions`) admits it.
The universal over the strings, `core.forallStrTrigger`, takes the same chain to Core's
quantifier over `string`, with its trigger; so does its free form, `core.forallStrFree`, assumed.

What the chain's case lowering still refuses (`Pipeline.Reason.casesInput`): a terminator that is
neither the base's control nor a case, which a table may make, beside its twin that returns.  The universal is asserted, so the conversion's obligation is the quantifier.
-/

namespace Strata.Dyn.BinderTest

open Strata.Dyn.LowerTest

/-- A join whose parameter `%n` a universal's region reads, after the branch that passes it. -/
private meta def binder : String := "module binder {
  func @binder(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^one.0() ^two.0()
    one.0():
      %c.0 : base.Int = const 1
      jump ^join.0(%c.0)
    two.0():
      %c.1 : base.Int = const 2
      jump ^join.0(%c.1)
    join.0(%n.0 : base.Int):
      %all.0 : base.Bool = core.forallInt {
        body.0(%i.0 : base.Int):
          %zero.0 : base.Int = const 0
          %lo.0 : base.Bool = core.le(%zero.0, %i.0)
          %hi.0 : base.Bool = core.lt(%i.0, %n.0)
          %in.0 : base.Bool = core.boolAnd(%lo.0, %hi.0)
          branch(%in.0) ^inside.0() ^outside.0()
        inside.0():
          %three.0 : base.Int = const 3
          %small.0 : base.Bool = core.lt(%i.0, %three.0)
          ret(%small.0)
        outside.0():
          %t.0 : base.Bool = const true
          ret(%t.0)
      }
      %u.0 : base.Unit = core.assertProperty(%all.0)
      %r.0 : core.Value = core.integer(%n.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%r.0)
      ret(%ok.0)
  }
}"

/-- Read `text` over `CoreRes`; say whether the strict case lowering's shape admits it and
whether the binder's does; lower its cases and demote it, print the demoted module, thread and
convert it, and print the Core program. -/
private meta def run (text : String) : IO Unit := do
  match ← Module.read CoreRes.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    IO.println s!"strict: {decide (CasesInput m.raw)}, under binders: \
      {decide (CasesInputUnder Core.keepsRegions m.raw)}"
    match (do ((Lower.Stage.of (← ToyCore.sourced m)).cases >>= (·.demote)).mapError toString :
        Except String _) with
    | .error e => IO.println e
    | .ok demoted =>
      IO.println (toString demoted.module)
      match demoted.thread with
      | .error e => IO.println (toString e)
      | .ok t =>
        match ToyCore.audited t.toCore with
        | .error e => IO.println (toString e)
        | .ok c => IO.println (toString c.program)

/--
info: strict: false, under binders: true
module binder {
  func @binder(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      %n.cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^one.0() ^two.0()
    one.0():
      %set.0 : base.Unit = base.refSet[base.Int](%n.cell.0, 1)
      jump ^join.0()
    two.0():
      %set.1 : base.Unit = base.refSet[base.Int](%n.cell.0, 2)
      jump ^join.0()
    join.0():
      %n.0 : base.Int = base.refGet[base.Int](%n.cell.0)
      %all.0 : base.Bool = core.forallInt {
        body.0(%i.0 : base.Int):
          %lo.0 : base.Bool = core.le(0, %i.0)
          %hi.0 : base.Bool = core.lt(%i.0, %n.0)
          %in.0 : base.Bool = core.boolAnd(%lo.0, %hi.0)
          branch(%in.0) ^inside.0() ^outside.0()
        inside.0():
          %small.0 : base.Bool = core.lt(%i.0, 3)
          ret(%small.0)
        outside.0():
          ret(true)
      }
      %u.0 : base.Unit = core.assertProperty(%all.0)
      %r.0 : core.Value = core.integer(%n.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%r.0)
      ret(%ok.0)
  }
}

program Core;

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
procedure |.binder| (|.a#0| : $dyn.type.core.Value, |.b#0| : $dyn.type.core.Value, out result : $dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value)
opaque cfg |.binder!.entry#0| {
  |.binder!.entry#0|: {
    var |.n#0| : int;
    var |.all#0| : bool;
    var |.ok#0| : ($dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value);
    var |.n.cell#0| : int := 0;
    assert [|.binder!fault.x#0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.a#0|);
    var |.x#0| : int := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.a#0|);
    branch (int.gt(|.x#0|, 0)) goto |.binder!.one#0| else goto |.binder!.two#0|;
  }
  |.binder!.one#0|: {
    |.n.cell#0| := 1;
    goto |.binder!.join#0|;
  }
  |.binder!.two#0|: {
    |.n.cell#0| := 2;
    goto |.binder!.join#0|;
  }
  |.binder!.join#0|: {
    |.n#0| := |.n.cell#0|;
    |.all#0| := forall |.i#0| : int :: (if int.le(0, |.i#0|) && int.lt(|.i#0|, |.n#0|) then int.lt(|.i#0|, 3) else true);
    assert [|.binder!property.u#0|]: |.all#0|;
    |.ok#0| := $dyn.ctor.base.ok($dyn.ctor.core.integer(|.n#0|));
    result := |.ok#0|;
    return;
  }
};
-/
#guard_msgs in
#eval run binder

/-- The universal over the strings, `core.forallStrTrigger`, through the same chain: that every key
`%has` holds maps to a positive value of `%val`, true at a key it does not hold, triggered on
`%has`'s lookups.  Its variable is bound at Core's `string`, its trigger read at the variable. -/
private meta def keys : String := "module keys {
  func @keys(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int)) -> base.Except(core.Value, core.Value) {
    entry.0(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int)):
      %all.0 : base.Bool = core.forallStrTrigger[base.Bool] {
        body.0(%k.0 : base.String):
          %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.0)
          branch(%h.0) ^held.0() ^vacant.0()
        held.0():
          %v.0 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %k.0)
          %pos.0 : base.Bool = core.gt(%v.0, 0)
          ret(%pos.0)
        vacant.0():
          %t.0 : base.Bool = const true
          ret(%t.0)
      } {
        trigger.0(%k.1 : base.String):
          %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.1)
          ret(%h.1)
      }
      %u.0 : base.Unit = core.assertProperty(%all.0)
      %r.0 : core.Value = core.integer(0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%r.0)
      ret(%ok.0)
  }
}"

/--
info: strict: false, under binders: true
module keys {
  func @keys(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int)) -> base.Except(core.Value, core.Value) {
    entry.0(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int)):
      %all.0 : base.Bool = core.forallStrTrigger[base.Bool] {
        body.0(%k.0 : base.String):
          %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.0)
          branch(%h.0) ^held.0() ^vacant.0()
        held.0():
          %v.0 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %k.0)
          %pos.0 : base.Bool = core.gt(%v.0, 0)
          ret(%pos.0)
        vacant.0():
          ret(true)
      } {
        trigger.0(%k.1 : base.String):
          %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.1)
          ret(%h.1)
      }
      %u.0 : base.Unit = core.assertProperty(%all.0)
      %r.0 : core.Value = core.integer(0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%r.0)
      ret(%ok.0)
  }
}

program Core;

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
procedure |.keys| (|.has#0| : Map smtString bool, |.val#0| : Map smtString int, out result : $dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value)
opaque cfg |.keys!.entry#0| {
  |.keys!.entry#0|: {
    var |.all#0| : bool := forall |.k#0| : smtString ::  { |.has#0|[|.k#0|] }
      (if |.has#0|[|.k#0|] then int.gt(|.val#0|[|.k#0|], 0) else true);
    assert [|.keys!property.u#0|]: |.all#0|;
    var |.ok#0| : $dyn.type.base.Except $dyn.type.core.Value $dyn.type.core.Value := $dyn.ctor.base.ok($dyn.ctor.core.integer(0));
    result := |.ok#0|;
    return;
  }
};
-/
#guard_msgs in
#eval run keys

-- `keys` with its universal free, assumed rather than asserted: the lines of its Core program
-- that state it.
/--
info:     var |.all#0| : bool := forall |.k#0| : smtString ::  { |.has#0|[|.k#0|] }
      (if |.has#0|[|.k#0|] then int.gt(|.val#0|[|.k#0|], 0) else true);
    assume [|.keys!lowering.u#0|]: |.all#0|;
-/
#guard_msgs in
#eval show IO Unit from do
  let text := (keys.replace "core.forallStrTrigger" "core.forallStrFree").replace "core.assertProperty" "core.assumeLowering"
  match ← Module.read CoreRes.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match (do ((Lower.Stage.of (← ToyCore.sourced m)).cases >>= (·.demote)).mapError toString :
        Except String _) with
    | .error e => IO.println e
    | .ok demoted =>
      match demoted.thread with
      | .error e => IO.println (toString e)
      | .ok t =>
        match ToyCore.audited t.toCore with
        | .error e => IO.println (toString e)
        | .ok c =>
          -- From the quantifier's local to the assumption of it.
          let lines := (toString c.program).splitOn "\n"
          let from_ := lines.dropWhile (!·.contains "forall")
          for l in from_.take ((from_.findIdx? (·.contains "assume")).getD 0 + 1) do IO.println l

/-! ## What case lowering refuses -/

private environment More extends Core.Vocab where
  namespace toy
  pure terminal insn stop
  end toy

-- A target of a terminator of its own, which the generator does not make: written through the
-- seal (`Core.Target.Seal`), so that the terminator reaches case lowering.
private instance : Core.Target More.env := ⟨{ primitives := #[] }, ⟨⟩⟩

/-- Each terminator its own, of no type arguments: the test's `toy.stop` and the base's return. -/
private def stopTable : Lower.Table More.env More.env where
  type := pure
  insn := fun _ _ => .error (.uncovered .base)
  term := fun | .apply _ r _ args _ _ => Fragment.sameOp r.name #[] args.size

/--
info: ret(%n.0): accepted
toy.stop: refused, casesInput true
-/
#guard_msgs in
#eval show IO Unit from do
  for term in ["ret(%n.0)", "toy.stop"] do
    let input := "module t {\n  func @f(%n.0 : base.Int) -> base.Int {\n    entry.0(%n.0 : base.Int):\n      " ++
      term ++ "\n  }\n}"
    let m ← IO.ofExcept ((← Module.read More.env input "t.dyn").mapError toString)
    match Lower.Pipeline.run stopTable m with
    | .ok _ => IO.println s!"{term}: accepted"
    | .error e => IO.println s!"{term}: refused, casesInput {e.reason matches .casesInput}"

end Strata.Dyn.BinderTest
