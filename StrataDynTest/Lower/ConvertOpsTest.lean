/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# What each instruction becomes in Core

One toy module over `CoreToy` per kind of instruction the conversion accepts, each converted
(`Lower.toCore`), its Core program printed and pinned and read back to the same text (`check`);
then its functions run on Dyn's engine and on Core's interpreter, on inputs where the two must
be seen to do the same (`runBoth`).

* Integers: every arithmetic operator, read in place into one expression; `core.div` and
  `core.mod` as conditionals around Core's `Int.Div` and `Int.Mod`, Euclidean at every sign on
  both sides, and `0` and the dividend at a zero divisor; the six comparisons and the five
  boolean operations, which `cmp` checks against one another by assertions of kind property
  and returns the sign of `a - b` by.
* Strings: `strFromInt`, which is empty for a negative integer on both sides, `strConcat` and
  `strEq`.
* Values: the three constructors of `core.Value` and its testers; the guarded selector, an
  assertion of kind fault of the tester then the destructor; a cell, a local its `refNew`
  declares with the initial value and its `refGet` and `refSet` read and assign; and a call of a
  procedure, its result the `out` argument.
* Checks: an assertion of each kind, each labelled by its kind's word, failing on both sides
  under that kind; and an assumption under each justification, which blocks on both sides
  where it does not hold.
* Choices: `chooseInt` and `chooseBool` as locals declared without a value, run with the
  oracle that always draws `0`; a datatype's initial value as the constructor its rule
  returns, which an assertion reads on both sides.
* Collections: a constant map, `mapUpdate` and `mapSelect`; the sequence operations, the index
  of `seqSelect` and `seqUpdate` asserted in range under the kind fault.
* Control: `jump` as `goto`, `branch` as `condGoto`, `ret v` as `result := v` then `return`,
  and `unreachable` as an assertion of `false` of kind fault, labelled by its block.
* Gaps: `seqContains`, `same`, `choose` and `initial`, whose Dyn rules are gaps, printed only.
* Every type of the environment declared (`onlyUsedTypes := false`), for a function that uses
  none.  Otherwise only the types its values have, a value nothing uses included: a datatype that
  only an unused value of a quantifier's body has is declared, and not without the value.
* Operands: a site's traversal (`Sig.Args.map`) is its effectful one (`Sig.Args.mapM`) at `Id`,
  at every site, so that read counting and emission take the same operands.
-/

namespace Strata.Dyn.ConvertOpsTest

open Strata.Dyn.ToyCore
open Strata.Dyn.LowerTest

/-- `arith a b` is `-((a + b) * (a - b))`, `quot` and `rem` divide, and `cmp a b` is the sign of
`a - b`, each comparison and boolean operation checked against the others. -/
private def integers := "module toy {
  func @toy.arith(%a.0 : base.Int, %b.0 : base.Int) -> base.Int {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %s.0 : base.Int = core.add(%a.0, %b.0)
      %d.0 : base.Int = core.sub(%a.0, %b.0)
      %p.0 : base.Int = core.mul(%s.0, %d.0)
      %n.0 : base.Int = core.neg(%p.0)
      ret(%n.0)
  }
  func @toy.quot(%a.0 : base.Int, %b.0 : base.Int) -> base.Int {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %q.0 : base.Int = core.div(%a.0, %b.0)
      ret(%q.0)
  }
  func @toy.rem(%a.0 : base.Int, %b.0 : base.Int) -> base.Int {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %r.0 : base.Int = core.mod(%a.0, %b.0)
      ret(%r.0)
  }
  func @toy.cmp(%a.0 : base.Int, %b.0 : base.Int) -> base.Int {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %ge.0 : base.Bool = core.ge(%a.0, %b.0)
      %lt.0 : base.Bool = core.boolNot(%ge.0)
      %le.0 : base.Bool = core.le(%a.0, %b.0)
      %gt.0 : base.Bool = core.gt(%a.0, %b.0)
      %ngt.0 : base.Bool = core.boolNot(%gt.0)
      %eq.0 : base.Bool = core.boolAnd(%le.0, %ngt.0)
      %eq.1 : base.Bool = core.eq(%a.0, %b.0)
      %lt.1 : base.Bool = core.lt(%a.0, %b.0)
      %ltEq.0 : base.Bool = core.boolOr(%lt.1, %eq.1)
      %same.0 : base.Bool = core.boolEq(%ltEq.0, %le.0)
      %a.1 : base.Unit = core.assertProperty(%same.0)
      %ne.0 : base.Bool = core.ne(%a.0, %b.0)
      %imp.0 : base.Bool = core.boolImplies(%lt.1, %ne.0)
      %a.2 : base.Unit = core.assertProperty(%imp.0)
      branch(%lt.0) ^less.0() ^notLess.0()
    less.0():
      ret(-1)
    notLess.0():
      branch(%eq.0) ^equal.0() ^greater.0()
    equal.0():
      ret(0)
    greater.0():
      ret(1)
  }
}"

/-- The integers `a` and `b`, as inputs. -/
private def ints (a b : Int) : Array Input := #[.int a, .int b]

/--
info: program Core;

procedure |.toy.arith| (|.a#0| : int, |.b#0| : int, out result : int)
opaque cfg |.toy.arith!.entry#0| {
  |.toy.arith!.entry#0|: {
    result := int.neg(int.mul(int.add(|.a#0|, |.b#0|), int.sub(|.a#0|, |.b#0|)));
    return;
  }
};
procedure |.toy.quot| (|.a#0| : int, |.b#0| : int, out result : int)
opaque cfg |.toy.quot!.entry#0| {
  |.toy.quot!.entry#0|: {
    result := if |.b#0| == 0 then 0 else int.div(|.a#0|, |.b#0|);
    return;
  }
};
procedure |.toy.rem| (|.a#0| : int, |.b#0| : int, out result : int)
opaque cfg |.toy.rem!.entry#0| {
  |.toy.rem!.entry#0|: {
    result := if |.b#0| == 0 then |.a#0| else int.mod(|.a#0|, |.b#0|);
    return;
  }
};
procedure |.toy.cmp| (|.a#0| : int, |.b#0| : int, out result : int)
opaque cfg |.toy.cmp!.entry#0| {
  |.toy.cmp!.entry#0|: {
    var |.le#0| : bool := int.le(|.a#0|, |.b#0|);
    var |.eq#0| : bool := |.le#0| && !(int.gt(|.a#0|, |.b#0|));
    var |.lt#1| : bool := int.lt(|.a#0|, |.b#0|);
    assert [|.toy.cmp!property.a#1|]: (|.lt#1| || |.a#0| == |.b#0|) == |.le#0|;
    assert [|.toy.cmp!property.a#2|]: |.lt#1| ==> !(|.a#0| == |.b#0|);
    branch (!(int.ge(|.a#0|, |.b#0|))) goto |.toy.cmp!.less#0| else goto |.toy.cmp!.notLess#0|;
  }
  |.toy.cmp!.less#0|: {
    result := int.neg(1);
    return;
  }
  |.toy.cmp!.notLess#0|: {
    branch (|.eq#0|) goto |.toy.cmp!.equal#0| else goto |.toy.cmp!.greater#0|;
  }
  |.toy.cmp!.equal#0|: {
    result := 0;
    return;
  }
  |.toy.cmp!.greater#0|: {
    result := 1;
    return;
  }
};

round trip: same text
arith(3, 5): dyn returned 16, core returned 16
quot(7, 2): dyn returned 3, core returned 3
quot(int.neg(7), 2): dyn returned -4, core returned -4
quot(7, int.neg(2)): dyn returned -3, core returned -3
quot(int.neg(7), int.neg(2)): dyn returned 4, core returned 4
quot(7, 0): dyn returned 0, core returned 0
rem(7, 2): dyn returned 1, core returned 1
rem(int.neg(7), 2): dyn returned 1, core returned 1
rem(7, int.neg(2)): dyn returned 1, core returned 1
rem(int.neg(7), int.neg(2)): dyn returned 1, core returned 1
rem(7, 0): dyn returned 7, core returned 7
cmp(1, 2): dyn returned -1, core returned -1
cmp(2, 2): dyn returned 0, core returned 0
cmp(3, 2): dyn returned 1, core returned 1
-/
#guard_msgs in
#eval check integers ([("arith", ints 3 5)] ++
  (["quot", "rem"].flatMap fun f =>
    [ints 7 2, ints (-7) 2, ints 7 (-2), ints (-7) (-2), ints 7 0].map (f, ·)) ++
  [("cmp", ints 1 2), ("cmp", ints 2 2), ("cmp", ints 3 2)])

/-- `str n` is `1` if `n` printed and `!` appended is `12!`, `2` if it is `!`, else `0`. -/
private def strings := "module toy {
  func @toy.str(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %s.0 : base.String = core.strFromInt(%n.0)
      %t.0 : base.String = core.strConcat(%s.0, \"!\")
      %e.0 : base.Bool = core.strEq(%t.0, \"12!\")
      branch(%e.0) ^twelve.0() ^other.0()
    twelve.0():
      ret(1)
    other.0():
      %f.0 : base.Bool = core.strEq(%t.0, \"!\")
      branch(%f.0) ^empty.0() ^neither.0()
    empty.0():
      ret(2)
    neither.0():
      ret(0)
  }
}"

/--
info: program Core;

procedure |.toy.str| (|.n#0| : int, out result : int)
opaque cfg |.toy.str!.entry#0| {
  |.toy.str!.entry#0|: {
    var |.t#0| : smtString := str.concat(str.from_int(|.n#0|), "!");
    branch (|.t#0| == "12!") goto |.toy.str!.twelve#0| else goto |.toy.str!.other#0|;
  }
  |.toy.str!.twelve#0|: {
    result := 1;
    return;
  }
  |.toy.str!.other#0|: {
    branch (|.t#0| == "!") goto |.toy.str!.empty#0| else goto |.toy.str!.neither#0|;
  }
  |.toy.str!.empty#0|: {
    result := 2;
    return;
  }
  |.toy.str!.neither#0|: {
    result := 0;
    return;
  }
};

round trip: same text
str(12): dyn returned 1, core returned 1
str(int.neg(5)): dyn returned 2, core returned 2
str(7): dyn returned 0, core returned 0
-/
#guard_msgs in
#eval check strings [("str", #[.int 12]), ("str", #[.int (-5)]), ("str", #[.int 7])]

/-- `unbox v` is the integer `v` holds, `-1` for the exceptional value and `-2` for `unit`, which
it asserts; `value v` reads the integer by the guarded selector alone; `box n` puts `n`, the
exceptional value or `unit` in a cell, by the sign of `n`, and calls `unbox` on its contents. -/
private def values := "module toy {
  func @toy.unbox(%v.0 : core.Value) -> base.Int {
    entry.0(%v.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%v.0)
      branch(%i.0) ^int.0() ^other.0()
    int.0():
      %n.0 : base.Int = core.getInteger_value(%v.0)
      ret(%n.0)
    other.0():
      %e.0 : base.Bool = core.isExceptional(%v.0)
      branch(%e.0) ^exc.0() ^unit.0()
    exc.0():
      ret(-1)
    unit.0():
      %u.0 : base.Bool = core.isUnit(%v.0)
      %a.0 : base.Unit = core.assertFault(%u.0)
      ret(-2)
  }
  func @toy.value(%v.0 : core.Value) -> base.Int {
    entry.0(%v.0 : core.Value):
      %n.0 : base.Int = core.getInteger_value(%v.0)
      ret(%n.0)
  }
  func @toy.box(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %e.0 : core.Value = core.exceptional
      %c.0 : base.Ref(core.Value) = base.refNew[core.Value](%e.0)
      %p.0 : base.Bool = core.ge(%n.0, 0)
      branch(%p.0) ^int.0() ^small.0()
    int.0():
      %v.0 : core.Value = core.integer(%n.0)
      %s.0 : base.Unit = base.refSet[core.Value](%c.0, %v.0)
      jump ^call.0()
    small.0():
      %m.0 : base.Bool = core.lt(%n.0, -1)
      branch(%m.0) ^unit.0() ^call.0()
    unit.0():
      %w.0 : core.Value = core.unit
      %s.1 : base.Unit = base.refSet[core.Value](%c.0, %w.0)
      jump ^call.0()
    call.0():
      %x.0 : core.Value = base.refGet[core.Value](%c.0)
      %r.0 : base.Int = base.callCode[[core.Value], base.Int](@toy.unbox, %x.0)
      ret(%r.0)
  }
}"

/--
info: program Core;

datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.unbox| (|.v#0| : $dyn.type.core.Value, out result : int)
opaque cfg |.toy.unbox!.entry#0| {
  |.toy.unbox!.entry#0|: {
    var |.n#0| : int;
    branch ($dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|)) goto |.toy.unbox!.int#0| else goto |.toy.unbox!.other#0|;
  }
  |.toy.unbox!.int#0|: {
    assert [|.toy.unbox!fault.n#0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|);
    |.n#0| := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|);
    result := |.n#0|;
    return;
  }
  |.toy.unbox!.other#0|: {
    branch ($dyn.type.core.Value..is$dyn.ctor.core.exceptional(|.v#0|)) goto |.toy.unbox!.exc#0| else goto |.toy.unbox!.unit#0|;
  }
  |.toy.unbox!.exc#0|: {
    result := int.neg(1);
    return;
  }
  |.toy.unbox!.unit#0|: {
    assert [|.toy.unbox!fault.a#0|]: $dyn.type.core.Value..is$dyn.ctor.core.unit(|.v#0|);
    result := int.neg(2);
    return;
  }
};
procedure |.toy.value| (|.v#0| : $dyn.type.core.Value, out result : int)
opaque cfg |.toy.value!.entry#0| {
  |.toy.value!.entry#0|: {
    assert [|.toy.value!fault.n#0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|);
    var |.n#0| : int := $dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|);
    result := |.n#0|;
    return;
  }
};
procedure |.toy.box| (|.n#0| : int, out result : int)
opaque cfg |.toy.box!.entry#0| {
  |.toy.box!.entry#0|: {
    var |.r#0| : int;
    var |.c#0| : $dyn.type.core.Value := $dyn.ctor.core.exceptional;
    branch (int.ge(|.n#0|, 0)) goto |.toy.box!.int#0| else goto |.toy.box!.small#0|;
  }
  |.toy.box!.int#0|: {
    |.c#0| := $dyn.ctor.core.integer(|.n#0|);
    goto |.toy.box!.call#0|;
  }
  |.toy.box!.small#0|: {
    branch (int.lt(|.n#0|, int.neg(1))) goto |.toy.box!.unit#0| else goto |.toy.box!.call#0|;
  }
  |.toy.box!.unit#0|: {
    |.c#0| := $dyn.ctor.core.unit;
    goto |.toy.box!.call#0|;
  }
  |.toy.box!.call#0|: {
    call |.toy.unbox|(|.c#0|, out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
unbox($dyn.ctor.core.integer(5)): dyn returned 5, core returned 5
unbox($dyn.ctor.core.exceptional): dyn returned -1, core returned -1
unbox($dyn.ctor.core.unit): dyn returned -2, core returned -2
value($dyn.ctor.core.integer(7)): dyn returned 7, core returned 7
value($dyn.ctor.core.exceptional): dyn failed fault, core failed fault
box(3): dyn returned 3, core returned 3
box(int.neg(1)): dyn returned -1, core returned -1
box(int.neg(5)): dyn returned -2, core returned -2
-/
#guard_msgs in
#eval check values [("unbox", #[.value (.integer 5)]), ("unbox", #[.value .exceptional]),
  ("unbox", #[.value .unit]), ("value", #[.value (.integer 7)]), ("value", #[.value .exceptional]),
  ("box", #[.int 3]), ("box", #[.int (-1)]), ("box", #[.int (-5)])]

/-- `checks k` assumes `k ≥ 0` under each justification, then asserts `k ≠ 1` of kind property,
`k ≠ 2` of kind fault and `k ≠ 3` of kind unmodelled, and returns `k`. -/
private def checks := "module toy {
  func @toy.checks(%k.0 : base.Int) -> base.Int {
    entry.0(%k.0 : base.Int):
      %nn.0 : base.Bool = core.ge(%k.0, 0)
      %f.0 : base.Unit = core.assumeFact(%nn.0)
      %l.0 : base.Unit = core.assumeLowering(%nn.0)
      %s.0 : base.Unit = core.assumeSpecification(%nn.0)
      %d.0 : base.Unit = core.assumeDowncast(%nn.0)
      %p.0 : base.Bool = core.ne(%k.0, 1)
      %a.0 : base.Unit = core.assertProperty(%p.0)
      %p.1 : base.Bool = core.ne(%k.0, 2)
      %a.1 : base.Unit = core.assertFault(%p.1)
      %p.2 : base.Bool = core.ne(%k.0, 3)
      %a.2 : base.Unit = core.assertUnmodelled(%p.2)
      ret(%k.0)
  }
}"

/--
info: program Core;

procedure |.toy.checks| (|.k#0| : int, out result : int)
opaque cfg |.toy.checks!.entry#0| {
  |.toy.checks!.entry#0|: {
    var |.nn#0| : bool := int.ge(|.k#0|, 0);
    assume [|.toy.checks!fact.f#0|]: |.nn#0|;
    assume [|.toy.checks!lowering.l#0|]: |.nn#0|;
    assume [|.toy.checks!specification.s#0|]: |.nn#0|;
    assume [|.toy.checks!downcast.d#0|]: |.nn#0|;
    assert [|.toy.checks!property.a#0|]: !(|.k#0| == 1);
    assert [|.toy.checks!fault.a#1|]: !(|.k#0| == 2);
    assert [|.toy.checks!unmodelled.a#2|]: !(|.k#0| == 3);
    result := |.k#0|;
    return;
  }
};

round trip: same text
checks(0): dyn returned 0, core returned 0
checks(1): dyn failed property, core failed property
checks(2): dyn failed fault, core failed fault
checks(3): dyn failed unmodelled, core failed unmodelled
checks(int.neg(1)): dyn blocked, core blocked
-/
#guard_msgs in
#eval check checks ([0, 1, 2, 3, -1].map fun (k : Int) => ("checks", #[.int k]))

/-- `pick x` chooses an integer `n` and a boolean, makes the initial value of `core.Value`,
which its rule says is `exceptional`, asserts that it is, and returns `x + n` or `x - n` by the
boolean. -/
private def choices := "module toy {
  func @toy.pick(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %n.0 : base.Int = core.chooseInt
      %b.0 : base.Bool = core.chooseBool
      %v.0 : core.Value = core.initialValue
      %e.0 : base.Bool = core.isExceptional(%v.0)
      %a.0 : base.Unit = core.assertProperty(%e.0)
      branch(%b.0) ^up.0() ^down.0()
    up.0():
      %r.0 : base.Int = core.add(%x.0, %n.0)
      ret(%r.0)
    down.0():
      %r.1 : base.Int = core.sub(%x.0, %n.0)
      ret(%r.1)
  }
}"

/--
info: program Core;

datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.pick| (|.x#0| : int, out result : int)
opaque cfg |.toy.pick!.entry#0| {
  |.toy.pick!.entry#0|: {
    var |.n#0| : int;
    var |.b#0| : bool;
    assert [|.toy.pick!property.a#0|]: $dyn.type.core.Value..is$dyn.ctor.core.exceptional($dyn.ctor.core.exceptional);
    branch (|.b#0|) goto |.toy.pick!.up#0| else goto |.toy.pick!.down#0|;
  }
  |.toy.pick!.up#0|: {
    result := int.add(|.x#0|, |.n#0|);
    return;
  }
  |.toy.pick!.down#0|: {
    result := int.sub(|.x#0|, |.n#0|);
    return;
  }
};

round trip: same text
pick(10): dyn returned 10, core returned 10
-/
#guard_msgs in
#eval check choices [("pick", #[.int 10])]

-- The choices on another tape: each side draws the same numbers in the same order.
/--
info: pick(10): dyn returned 7, core returned 7
pick(10): dyn returned 7, core returned 7
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read choices | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  runBoth m c "pick" #[.int 10] (fun i => [5, 1][i]?.getD 0)
  runBoth m c "pick" #[.int 10] (fun i => [6, 0][i]?.getD 0)

/-- `marks x` marks `pos` in a map of strings to booleans where `x > 0` and reads `pos` and an
unmarked key; `seq i x` puts `x` at `i` of `[10, 20]` and returns the element at `1` plus the
length; `at i` reads `[10]` at `i`. -/
private def collections := "module toy {
  func @toy.marks(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %m.0 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %p.0 : base.Bool = core.gt(%x.0, 0)
      %m.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%m.0, \"pos\", %p.0)
      %a.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.1, \"pos\")
      %b.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.1, \"other\")
      %c.0 : base.Bool = core.boolOr(%a.0, %b.0)
      branch(%c.0) ^yes.0() ^no.0()
    yes.0():
      ret(1)
    no.0():
      ret(0)
  }
  func @toy.seq(%i.0 : base.Int, %x.0 : base.Int) -> base.Int {
    entry.0(%i.0 : base.Int, %x.0 : base.Int):
      %e.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%e.0, 10)
      %s.2 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.1, 20)
      %s.3 : base.Sequence(base.Int) = core.seqUpdate[base.Int](%s.2, %i.0, %x.0)
      %v.0 : base.Int = core.seqSelect[base.Int](%s.3, 1)
      %n.0 : base.Int = core.seqLength[base.Int](%s.3)
      %r.0 : base.Int = core.add(%v.0, %n.0)
      ret(%r.0)
  }
  func @toy.at(%i.0 : base.Int) -> base.Int {
    entry.0(%i.0 : base.Int):
      %e.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%e.0, 10)
      %v.0 : base.Int = core.seqSelect[base.Int](%s.1, %i.0)
      ret(%v.0)
  }
}"

/--
info: program Core;

procedure |.toy.marks| (|.x#0| : int, out result : int)
opaque cfg |.toy.marks!.entry#0| {
  |.toy.marks!.entry#0|: {
    var |.m#0| : Map smtString bool := mapConst<smtString>(false);
    var |.m#1| : Map smtString bool := |.m#0|["pos" := int.gt(|.x#0|, 0)];
    branch (|.m#1|["pos"] || |.m#1|["other"]) goto |.toy.marks!.yes#0| else goto |.toy.marks!.no#0|;
  }
  |.toy.marks!.yes#0|: {
    result := 1;
    return;
  }
  |.toy.marks!.no#0|: {
    result := 0;
    return;
  }
};
procedure |.toy.seq| (|.i#0| : int, |.x#0| : int, out result : int)
opaque cfg |.toy.seq!.entry#0| {
  |.toy.seq!.entry#0|: {
    var |.e#0| : Sequence int := Sequence.empty<int>();
    var |.s#2| : Sequence int := Sequence.build(Sequence.build(|.e#0|, 10), 20);
    assert [|.toy.seq!fault.s#3|]: int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#2|));
    var |.s#3| : Sequence int := Sequence.update!(|.s#2|, |.i#0|, |.x#0|);
    assert [|.toy.seq!fault.v#0|]: int.le(0, 1) && int.lt(1, Sequence.length(|.s#3|));
    var |.v#0| : int := Sequence.select!(|.s#3|, 1);
    result := int.add(|.v#0|, Sequence.length(|.s#3|));
    return;
  }
};
procedure |.toy.at| (|.i#0| : int, out result : int)
opaque cfg |.toy.at!.entry#0| {
  |.toy.at!.entry#0|: {
    var |.e#0| : Sequence int := Sequence.empty<int>();
    var |.s#1| : Sequence int := Sequence.build(|.e#0|, 10);
    assert [|.toy.at!fault.v#0|]: int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#1|));
    var |.v#0| : int := Sequence.select!(|.s#1|, |.i#0|);
    result := |.v#0|;
    return;
  }
};

round trip: same text
marks(3): dyn returned 1, core returned 1
marks(int.neg(3)): dyn returned 0, core returned 0
seq(0, 5): dyn returned 22, core returned 22
seq(1, 5): dyn returned 7, core returned 7
seq(2, 5): dyn failed fault, core failed fault
seq(int.neg(1), 5): dyn failed fault, core failed fault
at(0): dyn returned 10, core returned 10
at(1): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval check collections [("marks", #[.int 3]), ("marks", #[.int (-3)]), ("seq", ints 0 5),
  ("seq", ints 1 5), ("seq", ints 2 5), ("seq", ints (-1) 5), ("at", #[.int 0]), ("at", #[.int 1])]

/-- `order` writes `"b"` then `"a"` into one map and `"a"` then `"b"` into another, each `true`, and
returns `1` where the two are the same: Core's run keeps a map's writes in key order, strings by
their carrier and then their elements, so the two maps are one term to its equality (Dyn's engine
does not run `core.same`, a contract's operation). -/
private def stringKeys := "module toy {
  func @toy.order() -> base.Int {
    entry.0():
      %m.0 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %t.0 : base.Bool = const true
      %a.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%m.0, \"b\", %t.0)
      %a.2 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%a.1, \"a\", %t.0)
      %b.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%m.0, \"a\", %t.0)
      %b.2 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%b.1, \"b\", %t.0)
      %s.0 : base.Bool = core.same[core.Map(base.String, base.Bool)](%a.2, %b.2)
      branch(%s.0) ^yes.0() ^no.0()
    yes.0():
      ret(1)
    no.0():
      ret(0)
  }
}"

/-- info: order(): core returned 1 -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read stringKeys | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  match Convert.Exec.run c (nm ["toy", "order"]) [] with
  | .ok r => IO.println s!"order(): core {seenCore r}"
  | .error e => IO.println s!"order(): core {e}"

/-- `term x` jumps to a test of the sign of `x`, returns `x` where it is not negative, and is
unreachable elsewhere. -/
private def control := "module toy {
  func @toy.term(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      jump ^test.0()
    test.0():
      %p.0 : base.Bool = core.ge(%x.0, 0)
      branch(%p.0) ^pos.0() ^neg.0()
    pos.0():
      ret(%x.0)
    neg.0():
      unreachable
  }
}"

/--
info: program Core;

procedure |.toy.term| (|.x#0| : int, out result : int)
opaque cfg |.toy.term!.entry#0| {
  |.toy.term!.entry#0|: {
    goto |.toy.term!.test#0|;
  }
  |.toy.term!.test#0|: {
    branch (int.ge(|.x#0|, 0)) goto |.toy.term!.pos#0| else goto |.toy.term!.neg#0|;
  }
  |.toy.term!.pos#0|: {
    result := |.x#0|;
    return;
  }
  |.toy.term!.neg#0|: {
    assert [|.toy.term!fault^.neg#0|]: false;
    return;
  }
};

round trip: same text
term(4): dyn returned 4, core returned 4
term(int.neg(1)): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval check control [("term", #[.int 4]), ("term", #[.int (-1)])]

/-- `gaps x` asks whether `[x]` holds `3`, and whether a chosen value is the integer `x`, and
makes the initial integer. -/
private def gaps := "module toy {
  func @toy.gaps(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %e.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %s.0 : base.Sequence(base.Int) = core.seqBuild[base.Int](%e.0, %x.0)
      %h.0 : base.Bool = core.seqContains[base.Int](%s.0, 3)
      %v.0 : core.Value = core.choose[core.Value]
      %w.0 : core.Value = core.integer(%x.0)
      %q.0 : base.Bool = core.same[core.Value](%v.0, %w.0)
      %i.0 : base.Int = core.initial[base.Int]
      %b.0 : base.Bool = core.boolAnd(%h.0, %q.0)
      branch(%b.0) ^yes.0() ^no.0()
    yes.0():
      ret(1)
    no.0():
      ret(0)
  }
}"

/--
info: program Core;

datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.gaps| (|.x#0| : int, out result : int)
opaque cfg |.toy.gaps!.entry#0| {
  |.toy.gaps!.entry#0|: {
    var |.e#0| : Sequence int := Sequence.empty<int>();
    var |.h#0| : bool := Sequence.contains(Sequence.build(|.e#0|, |.x#0|), 3);
    var |.v#0| : $dyn.type.core.Value;
    var |.i#0| : int;
    branch (|.h#0| && |.v#0| == $dyn.ctor.core.integer(|.x#0|)) goto |.toy.gaps!.yes#0| else goto |.toy.gaps!.no#0|;
  }
  |.toy.gaps!.yes#0|: {
    result := 1;
    return;
  }
  |.toy.gaps!.no#0|: {
    result := 0;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check gaps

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
datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.zero| (out result : int)
opaque cfg |.toy.zero!.entry#0| {
  |.toy.zero!.entry#0|: {
    result := 0;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check "module toy {
  func @toy.zero() -> base.Int {
    entry.0():
      ret(0)
  }
}" (onlyUsedTypes := false)

/-- `f n`, every integer at least `n`, whose quantifier's body makes, if `unused`, a `core.Value`
it never uses. -/
private def unusedValue (unused : Bool) := s!"module toy \{
  func @toy.f(%n.0 : base.Int) -> base.Bool \{
    entry.0(%n.0 : base.Int):
      %all.0 : base.Bool = core.forallInt \{
        q.0(%i.0 : base.Int):
{if unused then "          %e.0 : core.Value = core.exceptional\n" else ""}          %ok.0 : base.Bool = core.ge(%i.0, %n.0)
          ret(%ok.0)
      }
      ret(%all.0)
  }
}"

-- Only the types used are declared, and a value that nothing uses counts: its datatype is
-- declared though no expression of the program names it; without the value it is not.
/--
info: program Core;

datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.f| (|.n#0| : int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.all#0| : bool := forall |.i#0| : int :: int.ge(|.i#0|, |.n#0|);
    result := |.all#0|;
    return;
  }
};

round trip: same text
program Core;

procedure |.toy.f| (|.n#0| : int, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.all#0| : bool := forall |.i#0| : int :: int.ge(|.i#0|, |.n#0|);
    result := |.all#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval do
  check (unusedValue true)
  check (unusedValue false)

-- A site's traversal is its effectful one at `Id`, at every site and every map.
example {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {β γ : Type} (f : β → γ)
    {sig : Convert.Sig} (x : sig.Args env β) :
    Convert.Sig.Args.map f x = Id.run (Convert.Sig.Args.mapM (pure ∘ f) x) := by
  have vec {n : Nat} (xs : Vector β n) : xs.map f = Id.run (xs.mapM (pure ∘ f)) := by
    apply Vector.toArray_inj.mp
    have h := congrArg Id.run (Vector.toArray_mapM (m := Id) (f := pure ∘ f) (xs := xs))
    simp only [Id.run_map, Array.idRun_mapM] at h
    rw [h]; rfl
  cases sig <;> simp [Convert.Sig.Args.map, Convert.Sig.Args.mapM, vec]

end Strata.Dyn.ConvertOpsTest
