/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Converting hand-written toys into Core programs, and running them

Each module is written over `CoreToy` as the stages before the conversion leave it: demoted, its
heap threaded into state variables.  Each is converted (`Lower.toCore`), its Core program printed
by Core's printer and pinned, read back by Core's parser to the same text, and checked to repeat
no assertion label within a procedure; then its functions run on Dyn's engine and on Core's
interpreter on the same inputs, and must be seen to do the same.

* The heap: a procedure takes the state variables it uses, an input if it only reads one,
  `inout` if it writes one; allocation is a read and a write of the counter and a write of each
  field's map at the new reference.
* A frame at a call: an extern whose `writes` frame names only its parameter's object writes the
  field maps and the counter, not the global; one without a frame writes the global too.
* A loop with its invariants: each `base.loopInvariant` at the head becomes an
  `@[loopInvariant]` of the head's block, in the catalog of invariants, a property if the source
  states it and a fault if the analysis does; Core's run checks each where the head is entered,
  and stops at the label of one that does not hold, which Dyn's engine skips.
* Contracts: `requires` and `ensures` as the procedure's `spec`, an extern's checked
  `requires` a property, a body's a fault, a `free ensures` a specification.
* A function offered as definable becomes a Core function with a definition, and its call an
  application after its domain's assertions; one that calls a function left a procedure, here by
  its reading the state, stays a procedure.
* A sequence read's index range is the antecedent of a free clause and a conjunct of a loop
  invariant, which the loop cut's checks on entry and at each latch carry.
-/

namespace Strata.Dyn.ConvertTest

open Strata.Dyn.ToyCore

/-! ## The heap -/

/-- `get` reads the field `value` of a cell, `put` writes it, and `main x` allocates a cell and a
list, writes `x` to the cell through `put`, reads it back through `get`, appends it to the list's
sequence, marks the list, counts in the global, and returns the element read back plus the
sequence's length plus the count. -/
public def heap := "module toy {
  func @toy.get(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
      ret(%v.0)
  }
  func @toy.put(%c.0 : core.Cell, %v.0 : base.Int) -> base.Unit {
    entry.0(%c.0 : core.Cell, %v.0 : base.Int):
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %m.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%m.0, %c.0, %v.0)
      %u.0 : base.Unit = core.varSet_Cell_value(%m.1)
      ret(%u.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %c.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.0 : base.Unit = core.varSet_next(%next.1)
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %m.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%m.0, %c.0, 0)
      %u.1 : base.Unit = core.varSet_Cell_value(%m.1)
      %next.2 : base.Int = core.varGet_next
      %l.0 : core.List = core.refList(%next.2)
      %next.3 : base.Int = core.add(%next.2, 1)
      %u.2 : base.Unit = core.varSet_next(%next.3)
      %es.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %empty.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %es.1 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%es.0, %l.0, %empty.0)
      %u.3 : base.Unit = core.varSet_List_elems(%es.1)
      %ms.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %none.0 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %ms.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%ms.0, %l.0, %none.0)
      %u.4 : base.Unit = core.varSet_List_marks(%ms.1)
      %u.5 : base.Unit = base.callCode[[core.Cell, base.Int], base.Unit](@toy.put, %c.0, %x.0)
      %y.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.get, %c.0)
      %es.2 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %s.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%es.2, %l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %y.0)
      %es.3 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%es.2, %l.0, %s.1)
      %u.6 : base.Unit = core.varSet_List_elems(%es.3)
      %ms.2 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %mk.0 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%ms.2, %l.0)
      %mk.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%mk.0, \"seen\", true)
      %ms.3 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%ms.2, %l.0, %mk.1)
      %u.7 : base.Unit = core.varSet_List_marks(%ms.3)
      %n.0 : base.Int = core.varGet_count
      %n.1 : base.Int = core.add(%n.0, 1)
      %u.8 : base.Unit = core.varSet_count(%n.1)
      %es.4 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %t.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%es.4, %l.0)
      %e.0 : base.Int = core.seqSelect[base.Int](%t.0, 0)
      %len.0 : base.Int = core.seqLength[base.Int](%t.0)
      %ms.4 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %mk.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%ms.4, %l.0)
      %seen.0 : base.Bool = core.mapSelect[base.String, base.Bool](%mk.2, \"seen\")
      %a.0 : base.Unit = core.assertFault(%seen.0)
      %count.0 : base.Int = core.varGet_count
      %r.0 : base.Int = core.add(%e.0, %len.0)
      %r.1 : base.Int = core.add(%r.0, %count.0)
      ret(%r.1)
  }
}"

/--
info: program Core;

datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.get| (|.c#0| : $dyn.type.core.Cell, $dyn.state.Cell_value : Map $dyn.type.core.Cell int, out result : int)
opaque cfg |.toy.get!.entry#0| {
  |.toy.get!.entry#0|: {
    result := $dyn.state.Cell_value[|.c#0|];
    return;
  }
};
procedure |.toy.put| (|.c#0| : $dyn.type.core.Cell, |.v#0| : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, out result : $dyn.type.base.Unit)
opaque cfg |.toy.put!.entry#0| {
  |.toy.put!.entry#0|: {
    $dyn.state.Cell_value[|.c#0|] := |.v#0|;
    var |.u#0| : $dyn.type.base.Unit := $dyn.ctor.base.unit;
    result := |.u#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#5| : $dyn.type.base.Unit;
    var |.y#0| : int;
    var |.next#0| : int := $dyn.state.next;
    var |.c#0| : $dyn.type.core.Cell := $dyn.ctor.core.refCell(|.next#0|);
    $dyn.state.next := int.add(|.next#0|, 1);
    $dyn.state.Cell_value[|.c#0|] := 0;
    var |.next#2| : int := $dyn.state.next;
    var |.l#0| : $dyn.type.core.List := $dyn.ctor.core.refList(|.next#2|);
    $dyn.state.next := int.add(|.next#2|, 1);
    var |.empty#0| : Sequence int := Sequence.empty<int>();
    $dyn.state.List_elems[|.l#0|] := |.empty#0|;
    var |.none#0| : Map smtString bool := mapConst<smtString>(false);
    $dyn.state.List_marks[|.l#0|] := |.none#0|;
    call |.toy.put|(|.c#0|, |.x#0|, inout $dyn.state.Cell_value, out |.u#5|);
    call |.toy.get|(|.c#0|, $dyn.state.Cell_value, out |.y#0|);
    var |.es#2| : Map $dyn.type.core.List (Sequence int) := $dyn.state.List_elems;
    $dyn.state.List_elems := |.es#2|[|.l#0| := Sequence.build(|.es#2|[|.l#0|], |.y#0|)];
    var |.ms#2| : Map $dyn.type.core.List (Map smtString bool) := $dyn.state.List_marks;
    $dyn.state.List_marks := |.ms#2|[|.l#0| := (|.ms#2|[|.l#0|])["seen" := true]];
    $dyn.state.count := int.add($dyn.state.count, 1);
    var |.t#0| : Sequence int := $dyn.state.List_elems[|.l#0|];
    assert [|.toy.main!fault.e#0|]: int.le(0, 0) && int.lt(0, Sequence.length(|.t#0|));
    var |.e#0| : int := Sequence.select!(|.t#0|, 0);
    assert [|.toy.main!fault.a#0|]: ($dyn.state.List_marks[|.l#0|])["seen"];
    result := int.add(int.add(|.e#0|, Sequence.length(|.t#0|)), $dyn.state.count);
    return;
  }
};

round trip: same text
main(3): dyn returned 5, core returned 5
main(int.neg(5)): dyn returned -3, core returned -3
-/
#guard_msgs in
#eval check heap [("main", #[.int 3]), ("main", #[.int (-5)])]

/-! ## A frame at a call -/

/-- `framed` writes only fields of the object its parameter holds; `unframed` has no frame.
`caller` calls each. -/
private def frames := "module toy {
  extern func @toy.framed(%c.0 : core.Cell) -> base.Unit
    writes({
      w.0():
        %l.0 : base.Loc = core.objLoc[core.Cell](%c.0)
        ret(%l.0)
    })
  extern func @toy.unframed(%c.0 : core.Cell) -> base.Unit
  func @toy.caller(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %u.0 : base.Unit = base.callCode[[core.Cell], base.Unit](@toy.framed, %c.0)
      %n.0 : base.Int = core.varGet_count
      %u.1 : base.Unit = base.callCode[[core.Cell], base.Unit](@toy.unframed, %c.0)
      ret(%n.0)
  }
}"

/--
info: program Core;

datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.framed| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), $dyn.state.count : int, out result : $dyn.type.base.Unit)
;
procedure |.toy.unframed| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : $dyn.type.base.Unit)
;
procedure |.toy.caller| (|.c#0| : $dyn.type.core.Cell, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.caller!.entry#0| {
  |.toy.caller!.entry#0|: {
    var |.u#0| : $dyn.type.base.Unit;
    var |.u#1| : $dyn.type.base.Unit;
    call |.toy.framed|(|.c#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, $dyn.state.count, out |.u#0|);
    assume [|$__externalAssume_.toy.caller!.u#0|]: true;
    var |.n#0| : int := $dyn.state.count;
    call |.toy.unframed|(|.c#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.u#1|);
    assume [|$__externalAssume_.toy.caller!.u#1|]: true;
    result := |.n#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check frames

/-! ## A loop with its invariants -/

/-- `count n` counts up from `0` to `n`; its head states that the counter is not negative, and
`belowTwo` that it is below `2`, which fails on the third visit of the head.  Each invariant
reads the counter's cell itself, as the head is entered. -/
public def loop (invariant : String) := s!"module toy \{
  func @toy.count(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %i.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      jump ^head.0()
    head.0():
{invariant}      %iv.0 : base.Int = base.refGet[base.Int](%i.0)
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

/-- The loop invariant `inv.k` that the counter compares with `bound` by `op`. -/
public def counterInvariant (op : String) (bound : Int) (k : Nat := 0) : String :=
  s!"      %inv.{k} : base.Unit = base.loopInvariant \{
        inv.{k}():
          %c.{k} : base.Int = base.refGet[base.Int](%i.0)
          %ok.{k} : base.Bool = core.{op}(%c.{k}, {bound})
          ret(%ok.{k})
      }
"

public def nonNegative := counterInvariant "ge" 0

public def belowTwo := counterInvariant "lt" 2

/--
info: program Core;

procedure |.toy.count| (|.n#0| : int, out result : int)
opaque cfg |.toy.count!.entry#0| {
  |.toy.count!.entry#0|: {
    var |.i#0| : int := 0;
    goto |.toy.count!.head#0|;
  }
  @[loopInvariant = ((int.ge(|.i#0|, 0)))] |.toy.count!.head#0|: {
    assert [|.toy.count!property.inv#0|]: int.ge(|.i#0|, 0);
    branch (int.lt(|.i#0|, |.n#0|)) goto |.toy.count!.body#0| else goto |.toy.count!.done#0|;
  }
  |.toy.count!.body#0|: {
    |.i#0| := int.add(|.i#0|, 1);
    goto |.toy.count!.head#0|;
  }
  |.toy.count!.done#0|: {
    result := |.i#0|;
    return;
  }
};

round trip: same text
count(3): dyn returned 3, core returned 3
count(int.neg(2)): dyn returned 0, core returned 0
-/
#guard_msgs in
#eval check (loop nonNegative) [("count", #[.int 3]), ("count", #[.int (-2)])]
/--
info: program Core;

procedure |.toy.count| (|.n#0| : int, out result : int)
opaque cfg |.toy.count!.entry#0| {
  |.toy.count!.entry#0|: {
    var |.i#0| : int := 0;
    goto |.toy.count!.head#0|;
  }
  @[loopInvariant = ((int.lt(|.i#0|, 2)))] |.toy.count!.head#0|: {
    assert [|.toy.count!property.inv#0|]: int.lt(|.i#0|, 2);
    branch (int.lt(|.i#0|, |.n#0|)) goto |.toy.count!.body#0| else goto |.toy.count!.done#0|;
  }
  |.toy.count!.body#0|: {
    |.i#0| := int.add(|.i#0|, 1);
    goto |.toy.count!.head#0|;
  }
  |.toy.count!.done#0|: {
    result := |.i#0|;
    return;
  }
};

round trip: same text
count(1): dyn returned 1, core returned 1
count(3): dyn returned 3, core stopped at the invariant .toy.count!property.inv#0 @.toy.count ^.head#0
-/
#guard_msgs in
#eval check (loop belowTwo) [("count", #[.int 1]), ("count", #[.int 3])]

-- A run's stop at an invariant names the head within its procedure only by the procedure's own
-- prefix; a head no conversion wrote, whose `!` names no procedure, is named as it is.
#guard Convert.Exec.invariantCheck ".toy.count" ".toy.count!.head#0" "i" ==
  "invariant i @.toy.count ^.head#0"
#guard Convert.Exec.invariantCheck "p" "phase!head" "i" == "invariant i @p ^phase!head"

-- The catalog of the loop's invariant: its procedure, head, position, label and supplier.  A
-- module read from text states only the source's; the chain's annotation states the analysis's.
/--
info: .toy.count	.toy.count!.head#0	0	.toy.count!property.inv#0	source
.toy.count	.toy.count!.head#0	0	.toy.count!fault.inv#0	fact
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read (loop nonNegative) | IO.println "unread"
  for suppliers in [[], [("inv.0", .fact)]] do
    match toCore m (suppliers := suppliers) with
    | .ok c => IO.print c.catalogText
    | .error e => IO.println e

/-- `count` beside `other`, whose assertion has the label `property.inv#0` of `count`'s invariant:
the run's check of the invariant says where it is, so a failure of the assertion is no stop at
the invariant. -/
private def aliased : String :=
  (loop belowTwo).replace "\n}" "
  func @toy.other(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      %inv.0 : base.Unit = core.assertProperty(%pos.0)
      ret(%x.0)
  }
}"

/--
info: count(3): dyn returned 3, core stopped at the invariant .toy.count!property.inv#0 @.toy.count ^.head#0
other(0): dyn failed property, core failed property
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read aliased | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  runBoth m c "count" #[.int 3]
  runBoth m c "other" #[.int 0]

/-- The source's invariants are each checked on their own, a generated one under the gaps
before it: `inv.0` (the source's, `i ≥ 0`), a gap's `inv.1` (`n ≥ 0`), the analysis's `inv.2`
(`i ≤ n`, under the gap) and the source's `inv.3` (`i < 2`, under nothing), which holds on entry
and fails at the third visit, where Core's run stops at its label. -/
public def mixed : String :=
  loop (counterInvariant "ge" 0 ++ "      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %nn.1 : base.Bool = core.ge(%n.0, 0)
          ret(%nn.1)
      }
      %inv.2 : base.Unit = base.loopInvariant {
        inv.2():
          %c.2 : base.Int = base.refGet[base.Int](%i.0)
          %le.2 : base.Bool = core.le(%c.2, %n.0)
          ret(%le.2)
      }
" ++ counterInvariant "lt" 2 3)

/--
info:   @[loopInvariant = ((int.ge(|.i#0|, 0))), loopInvariant = ((int.ge(|.n#0|, 0))), loopInvariant = ((int.ge(|.n#0|, 0) ==> int.le(|.i#0|, |.n#0|))), loopInvariant = ((int.lt(|.i#0|, 2)))] |.toy.count!.head#0|: {
.toy.count	.toy.count!.head#0	0	.toy.count!property.inv#0	source
.toy.count	.toy.count!.head#0	1	.toy.count!unmodelled.inv#1	gap
.toy.count	.toy.count!.head#0	2	.toy.count!fault.inv#2	fact
.toy.count	.toy.count!.head#0	3	.toy.count!property.inv#3	source
round trip: same text
table matches: true
count(1): dyn returned 1, core returned 1
count(3): dyn returned 3, core stopped at the invariant .toy.count!property.inv#3 @.toy.count ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read mixed | IO.println "unread"
  match toCore m (suppliers := [("inv.1", .gap), ("inv.2", .fact)]) with
  | .ok c =>
    let head := (toString c.program).splitOn "\n" |>.filter (·.endsWith "|.toy.count!.head#0|: {")
    IO.println ("\n".intercalate head)
    IO.print c.catalogText
    IO.println s!"round trip: {← roundTrip c.program}"
    IO.println s!"table matches: {tableStatements c == programStatements c.program}"
    for x in [1, 3] do runBoth m c "count" #[.int x]
  | .error e => IO.println e

/-! ## Contracts -/

/-- `half` is an extern that needs an even argument and is assumed to halve it; `quarter`, with
a body, needs a multiple of four, calls `half` twice and ensures its result is a quarter. -/
public def contracts := "module toy {
  extern func @toy.half(%n.0 : base.Int) -> base.Int
    requires \"n is even\" {
      pre.0():
        %r.0 : base.Int = core.mod(%n.0, 2)
        %z.0 : base.Bool = core.eq(%r.0, 0)
        ret(%z.0)
    }
    free ensures \"the half doubles back\" {
      post.0(%h.0 : base.Int):
        %d.0 : base.Int = core.mul(%h.0, 2)
        %e.0 : base.Bool = core.eq(%d.0, %n.0)
        ret(%e.0)
    }
  func @toy.quarter(%n.0 : base.Int) -> base.Int
    requires \"n is a multiple of four\" {
      pre.1():
        %r.1 : base.Int = core.mod(%n.0, 4)
        %z.1 : base.Bool = core.eq(%r.1, 0)
        ret(%z.1)
    }
    ensures \"the result is a quarter\" {
      post.0(%res.0 : base.Int):
        %d.1 : base.Int = core.mul(%res.0, 4)
        %e.1 : base.Bool = core.eq(%d.1, %n.0)
        ret(%e.1)
    } {
    entry.0(%n.0 : base.Int):
      %h.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.half, %n.0)
      %q.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.half, %h.0)
      ret(%q.0)
  }
}"

/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.half| (|.n#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  requires [|.toy.half!property$.toy.half$@requires.0: n is even|]: (if 2 == 0 then |.n#0| else int.mod(|.n#0|, 2)) == 0;
  free ensures [|.toy.half!specification@ensures.0: the half doubles back|]: int.mul(result, 2) == |.n#0|;
  } ;
procedure |.toy.quarter| (|.n#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  requires [|.toy.quarter!fault$.toy.quarter$@requires.0: n is a multiple of four|]: (if 4 == 0 then |.n#0| else int.mod(|.n#0|, 4)) == 0;
  ensures [|.toy.quarter!property@ensures.0: the result is a quarter|]: int.mul(result, 4) == |.n#0|;
  } opaque cfg |.toy.quarter!.entry#0| {
  |.toy.quarter!.entry#0|: {
    var |.h#0| : int;
    var |.q#0| : int;
    call |.toy.half|(|.n#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.h#0|);
    assume [|$__externalAssume_.toy.quarter!.h#0|]: true;
    call |.toy.half|(|.h#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.q#0|);
    assume [|$__externalAssume_.toy.quarter!.q#0|]: true;
    result := |.q#0|;
    assert [|.toy.quarter!property@ensures.0^.entry#0: the result is a quarter|]: int.mul(result, 4) == |.n#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check contracts

/-- `main` calls the model `pick`, which returns a positive integer, then chooses an integer, and
returns their sum.  A run of Core's runs `pick` as its contract: it chooses from the tape each
integer `pick` may write, the state variables `next` and `count` (it has no frame), then its
result, numbered as Dyn's engine numbers a choice (`0, -1, 1, -2, 2`, …), then the program's
choice; and it stops as infeasible where the result is not positive.  Dyn's engine runs no
model. -/
private def picked := "module toy {
  extern func @toy.pick() -> base.Int
    free ensures \"positive\" {
      post.0(%r.0 : base.Int):
        %z.0 : base.Bool = core.gt(%r.0, 0)
        ret(%z.0)
    }
  func @toy.main() -> base.Int {
    entry.0():
      %x.0 : base.Int = base.callCode[[], base.Int](@toy.pick)
      %y.0 : base.Int = core.chooseInt
      %s.0 : base.Int = core.add(%x.0, %y.0)
      ret(%s.0)
  }
}"

/--
info: tape 0, 0, 4, 6: returned 5
tape 0, 0, 0, 6: blocked
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read picked | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  for tape in [[0, 0, 4, 6], [0, 0, 0, 6]] do
    match Convert.Exec.run c (nm ["toy", "main"]) [] (oracle := fun i => tape[i]?.getD 0) with
    | .ok r => IO.println s!"tape {", ".intercalate (tape.map toString)}: {seenCore r}"
    | .error why => IO.println why

-- Each call of the model `half` is marked after it, so its precondition is checked before; and
-- no label but a marker's starts with Strata's reserved prefix.
/--
info: .toy.quarter [$__externalAssume_.toy.quarter!.h#0] marks the call of a model
.toy.quarter [$__externalAssume_.toy.quarter!.q#0] marks the call of a model
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read contracts | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  for st in c.statements do
    if st.role == .marks then IO.println s!"{st.procedure} [{st.label}] marks the call of a model"
    else if st.label.startsWith "$" then IO.println s!"{st.label} has the reserved prefix"

/-! ## Quantifiers and the state at the call

A `requires` clause with a universal quantifier over the integers, its body a branch, is one
Core expression; an `ensures` clause reads the global at the call, between `core.callState` and
`core.atCall`, as Core's `old`.  The run decides the quantifier by its instances in the range
that guards it.  Dyn's engine runs no contract, so only a call that meets the premise runs on
both sides. -/

/-- `bump` is an extern assumed to add one to the count, which its `ensures` clause reads at the
call, and `bumped` calls it.  Dyn's engine runs no extern, so neither runs. -/
public def oldState := "module toy {
  extern func @toy.bump() -> base.Unit
    free ensures \"the count grows by one\" {
      post.0(%u.0 : base.Unit):
        %now.0 : base.Int = core.varGet_count
        %cs.0 : base.Unit = core.callState
        %was.0 : base.Int = core.varGet_count
        %was.1 : base.Int = core.atCall[base.Int](%was.0)
        %one.0 : base.Int = core.add(%was.1, 1)
        %ok.0 : base.Bool = core.eq(%now.0, %one.0)
        ret(%ok.0)
    }
  func @toy.bumped(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %u.1 : base.Unit = base.callCode[[], base.Unit](@toy.bump)
      %n.0 : base.Int = core.varGet_count
      ret(%n.0)
  }
}"

/--
info: program Core;

datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.bump| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : $dyn.type.base.Unit)
spec {
  free ensures [|.toy.bump!specification@ensures.0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
  } ;
procedure |.toy.bumped| (|.x#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.bumped!.entry#0| {
  |.toy.bumped!.entry#0|: {
    var |.u#1| : $dyn.type.base.Unit;
    call |.toy.bump|(inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.u#1|);
    assume [|$__externalAssume_.toy.bumped!.u#1|]: true;
    result := $dyn.state.count;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check oldState

/-- `firstOf s` needs every element of `s` not negative and returns the first; `main x` calls it
on `[x]`. -/
public def quantified := "module toy {
  func @toy.firstOf(%s.0 : base.Sequence(base.Int)) -> base.Int
    requires \"every element is not negative\" {
      pre.0():
        %q.0 : base.Bool = core.forallInt {
          every.0(%i.0 : base.Int):
            %len.0 : base.Int = core.seqLength[base.Int](%s.0)
            %lo.0 : base.Bool = core.le(0, %i.0)
            %hi.0 : base.Bool = core.lt(%i.0, %len.0)
            %in.0 : base.Bool = core.boolAnd(%lo.0, %hi.0)
            branch(%in.0) ^inside.0() ^outside.0()
          inside.0():
            %e.0 : base.Int = core.seqSelect[base.Int](%s.0, %i.0)
            %nn.0 : base.Bool = core.ge(%e.0, 0)
            ret(%nn.0)
          outside.0():
            ret(true)
        }
        ret(%q.0)
    } {
    entry.0(%s.0 : base.Sequence(base.Int)):
      %e.1 : base.Int = core.seqSelect[base.Int](%s.0, 0)
      ret(%e.1)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %s.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %x.0)
      %r.0 : base.Int = base.callCode[[base.Sequence(base.Int)], base.Int](@toy.firstOf, %s.1)
      ret(%r.0)
  }
}"

/--
info: program Core;

procedure |.toy.firstOf| (|.s#0| : Sequence int, out result : int)
spec {
  requires [|.toy.firstOf!fault$.toy.firstOf$@requires.0: every element is not negative|]: forall |.i#0| : int :: (if int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#0|)) then int.ge(Sequence.select!(|.s#0|, |.i#0|), 0) else true);
  } opaque cfg |.toy.firstOf!.entry#0| {
  |.toy.firstOf!.entry#0|: {
    assert [|.toy.firstOf!fault.e#1|]: int.le(0, 0) && int.lt(0, Sequence.length(|.s#0|));
    var |.e#1| : int := Sequence.select!(|.s#0|, 0);
    result := |.e#1|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#0| : int;
    var |.s#0| : Sequence int := Sequence.empty<int>();
    call |.toy.firstOf|(Sequence.build(|.s#0|, |.x#0|), out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
main(3): dyn returned 3, core returned 3
-/
#guard_msgs in
#eval check quantified [("main", #[.int 3])]

-- On Core's side alone, the run decides the quantifier at the call, on the range that guards it:
-- `[-1]` does not meet the premise, which fails at `firstOf`'s call.
/--
info: failed fault
.toy.firstOf!fault$.toy.firstOf$@requires.0: every element is not negative
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read quantified | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  IO.println (seenCore <$> Convert.Exec.run c (nm ["toy", "main"]) [(Input.int (-1)).core] |>.map toString |> fun
    | .ok s => s
    | .error e => e)
  match Convert.Exec.run c (nm ["toy", "main"]) [(Input.int (-1)).core] with
  | .ok (.assertionFailed label) => IO.println label
  | _ => IO.println "no failed assertion"

/-! ## A function with a definition -/

/-- `first` reads the first element of a sequence, which must have one; offered as definable, it
is a Core function without a precondition, and `main`'s call of it is an application after the
assertion of its domain. -/
private def definable := "module toy {
  func @toy.first(%s.0 : base.Sequence(base.Int)) -> base.Int {
    entry.0(%s.0 : base.Sequence(base.Int)):
      %e.0 : base.Int = core.seqSelect[base.Int](%s.0, 0)
      ret(%e.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %s.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %x.0)
      %e.0 : base.Int = base.callCode[[base.Sequence(base.Int)], base.Int](@toy.first, %s.1)
      ret(%e.0)
  }
}"

/--
info: program Core;

function |.toy.first| (|.s#0| : Sequence int) : int {
  Sequence.select!(|.s#0|, 0)
}
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.s#0| : Sequence int := Sequence.empty<int>();
    var |.s#1| : Sequence int := Sequence.build(|.s#0|, |.x#0|);
    assert [|.toy.main!fault.e#0|]: int.le(0, 0) && int.lt(0, Sequence.length(|.s#1|));
    var |.e#0| : int := |.toy.first|(|.s#1|);
    result := |.e#0|;
    return;
  }
};

round trip: same text
main(7): dyn returned 7, core returned 7
-/
#guard_msgs in
#eval check definable [("main", #[.int 7])] (definable := ["first"])

/-- `clamp` joins two paths with a value, which its demoted body keeps in a cell: offered as
definable, it does not qualify, and stays a procedure that `main` calls. -/
private def joined := "module toy {
  func @toy.clamp(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)
      %p.0 : base.Bool = core.lt(%x.0, 0)
      branch(%p.0) ^neg.0() ^join.0()
    neg.0():
      %s.0 : base.Unit = base.refSet[base.Int](%c.0, 0)
      jump ^join.0()
    join.0():
      %r.0 : base.Int = base.refGet[base.Int](%c.0)
      ret(%r.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %e.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.clamp, %x.0)
      ret(%e.0)
  }
}"

/--
info: program Core;

procedure |.toy.clamp| (|.x#0| : int, out result : int)
opaque cfg |.toy.clamp!.entry#0| {
  |.toy.clamp!.entry#0|: {
    var |.c#0| : int := |.x#0|;
    branch (int.lt(|.x#0|, 0)) goto |.toy.clamp!.neg#0| else goto |.toy.clamp!.join#0|;
  }
  |.toy.clamp!.neg#0|: {
    |.c#0| := 0;
    goto |.toy.clamp!.join#0|;
  }
  |.toy.clamp!.join#0|: {
    result := |.c#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.e#0| : int;
    call |.toy.clamp|(|.x#0|, out |.e#0|);
    result := |.e#0|;
    return;
  }
};

round trip: same text
main(int.neg(3)): dyn returned 0, core returned 0
main(4): dyn returned 4, core returned 4
-/
#guard_msgs in
#eval check joined [("main", #[.int (-3)]), ("main", #[.int 4])] (definable := ["clamp"])

/-- `make x` allocates a cell holding `x`; `main x` calls it in its entry block and reads the
cell back: the call's result, a reference, has no initial value, so its local is declared ahead
of the entry, and a run gives it the reference type's placeholder (`Core.placeholders`), which
the call overwrites. -/
private def madeInEntry := "module toy {
  func @toy.make(%x.0 : base.Int) -> core.Cell {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %c.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.0 : base.Unit = core.varSet_next(%next.1)
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %m.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%m.0, %c.0, %x.0)
      %u.1 : base.Unit = core.varSet_Cell_value(%m.1)
      ret(%c.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = base.callCode[[base.Int], core.Cell](@toy.make, %x.0)
      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%m.0, %c.0)
      ret(%v.0)
  }
}"

/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
procedure |.toy.make| (|.x#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, out result : $dyn.type.core.Cell)
opaque cfg |.toy.make!.entry#0| {
  |.toy.make!.entry#0|: {
    var |.next#0| : int := $dyn.state.next;
    var |.c#0| : $dyn.type.core.Cell := $dyn.ctor.core.refCell(|.next#0|);
    $dyn.state.next := int.add(|.next#0|, 1);
    $dyn.state.Cell_value[|.c#0|] := |.x#0|;
    result := |.c#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.c#0| : $dyn.type.core.Cell;
    call |.toy.make|(|.x#0|, inout $dyn.state.next, inout $dyn.state.Cell_value, out |.c#0|);
    result := $dyn.state.Cell_value[|.c#0|];
    return;
  }
};

round trip: same text
main(5): dyn returned 5, core returned 5
-/
#guard_msgs in
#eval check madeInEntry [("main", #[.int 5])]

/-- `b x` is `x + 1` and `a x` is `b x * 2`, both offered as definable, `a` declared first where
`callerFirst`; `main` applies `a` to the counter, and `run` calls `main`. -/
public def twoDefinitions (callerFirst : Bool) : String :=
  let b := "  func @toy.b(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = core.add(%x.0, 1)
      ret(%y.0)
  }
"
  let a := "  func @toy.a(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.b, %x.0)
      %z.0 : base.Int = core.mul(%y.0, 2)
      ret(%z.0)
  }
"
  s!"module toy \{
{if callerFirst then a ++ b else b ++ a}  func @toy.main() -> base.Int \{
    entry.0():
      %n.0 : base.Int = core.varGet_count
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.a, %n.0)
      ret(%r.0)
  }
  func @toy.run() -> base.Int \{
    entry.0():
      %r.0 : base.Int = base.callCode[[], base.Int](@toy.main)
      ret(%r.0)
  }
}"

-- A definition that applies another comes after it, in either order of the module, and the
-- certificates are seen to refuse an order that puts it first, a function picked twice, and a
-- state use in which `run` does not read what `main`, which it calls, reads.
/--
info: program Core;

function |.toy.b| (|.x#0| : int) : int {
  int.add(|.x#0|, 1)
}
function |.toy.a| (|.x#0| : int) : int {
  int.mul(|.toy.b|(|.x#0|), 2)
}
procedure |.toy.main| ($dyn.state.count : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#0| : int := |.toy.a|($dyn.state.count);
    result := |.r#0|;
    return;
  }
};
procedure |.toy.run| ($dyn.state.count : int, out result : int)
opaque cfg |.toy.run!.entry#0| {
  |.toy.run!.entry#0|: {
    var |.r#0| : int;
    call |.toy.main|($dyn.state.count, out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
run(): dyn returned 2, core returned 2
a declared first: the same program
definitions in the program's order: .toy.b, .toy.a
state use closed: true
run reading nothing, closed: false
-/
#guard_msgs in
#eval show IO Unit from do
  check (twoDefinitions false) [("run", #[])] (definable := ["a", "b"])
  let program (callerFirst : Bool) : IO String := do
    let .ok m ← read (twoDefinitions callerFirst) | return "unread"
    return match toCore m (definable := offered ["a", "b"]) with
      | .ok c => toString c.program
      | .error e => e
  IO.println s!"a declared first: {if (← program true) == (← program false) then "the same program"
    else "another program"}"
  let .ok m ← read (twoDefinitions true) | IO.println "unread"
  let .ok c := toCore m (definable := offered ["a", "b"]) | IO.println "refused"
  let defined := c.program.decls.filterMap fun
    | .func fn _ => if fn.body.isSome then some fn.name.name else none
    | _ => none
  IO.println s!"definitions in the program's order: {", ".intercalate defined}"
  let .ok uses := Lower.stateUse m.raw | IO.println "no state use"
  IO.println s!"state use closed: {uses.closed m.raw}"
  let dropped := { uses with reads := uses.reads.insert (nm ["toy", "run"]) #[] }
  IO.println s!"run reading nothing, closed: {dropped.closed m.raw}"

/-- `b x` is `x` plus the counter, and `a x` is `b x * 2`, both offered as definable; `run`
applies `a` to `3`. -/
public def keptCallee : String := "module toy {
  func @toy.b(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %n.0 : base.Int = core.varGet_count
      %y.0 : base.Int = core.add(%x.0, %n.0)
      ret(%y.0)
  }
  func @toy.a(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.b, %x.0)
      %z.0 : base.Int = core.mul(%y.0, 2)
      ret(%z.0)
  }
  func @toy.run() -> base.Int {
    entry.0():
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.a, 3)
      ret(%r.0)
  }
}"

-- `b` reads the state, so it stays a procedure by its own shape, and `a`, which calls it, stays one
-- too, though offered as definable and otherwise of a definition's shape: only a function whose
-- callees all have definitions has one (`twoDefinitions`, where `b` is `x + 1`).
/--
info: program Core;

procedure |.toy.b| (|.x#0| : int, $dyn.state.count : int, out result : int)
opaque cfg |.toy.b!.entry#0| {
  |.toy.b!.entry#0|: {
    result := int.add(|.x#0|, $dyn.state.count);
    return;
  }
};
procedure |.toy.a| (|.x#0| : int, $dyn.state.count : int, out result : int)
opaque cfg |.toy.a!.entry#0| {
  |.toy.a!.entry#0|: {
    var |.y#0| : int;
    call |.toy.b|(|.x#0|, $dyn.state.count, out |.y#0|);
    result := int.mul(|.y#0|, 2);
    return;
  }
};
procedure |.toy.run| ($dyn.state.count : int, out result : int)
opaque cfg |.toy.run!.entry#0| {
  |.toy.run!.entry#0|: {
    var |.r#0| : int;
    call |.toy.a|(3, $dyn.state.count, out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
run(): dyn returned 6, core returned 6
-/
#guard_msgs in
#eval check keptCallee [("run", #[])] (definable := ["a", "b"])

/-! ## A program for verification only

A stage an approximating fragment went into converts, and its program says so; a run refuses it. -/

/-- info: approximate: not executed -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read definable | IO.println "unread"
  let .ok c := toCore m (approximate := true) | IO.println "unconverted"
  match Convert.Exec.run c (nm ["toy", "main"]) [(Input.int 7).core] with
  | .error e => IO.println e
  | .ok _ => IO.println "ran"

/-! ## What the program states, and where each statement comes from

The conversion returns, beside the program, every assertion and assumption it states, each with
the annotation of what it came from (`Converted.statements`); `check` compares the table's
commands, clauses and loop invariants with the program's own for each toy it converts, and the
toys here print the table itself.  `give` is an extern whose
`free ensures` clause guards a downcast before it reads the integer, its receipt a path condition
of the clause; `unboxed` trusts one as a command; `main` asserts, and ends a block in `unreachable`. -/

public def trusting := "module toy {
  extern func @toy.give(%x.0 : base.Int) -> core.Value
    free ensures \"an integer, not negative\" {
      post.0(%v.0 : core.Value):
        %b.0 : base.Bool = core.isInteger(%v.0)
        %d.0 : base.Unit = core.assumeDowncast(%b.0)
        %n.0 : base.Int = core.getInteger_value(%v.0)
        %ok.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ok.0)
    }
  func @toy.unboxed(%v.0 : core.Value) -> base.Int {
    entry.0(%v.0 : core.Value):
      %b.0 : base.Bool = core.isInteger(%v.0)
      %d.0 : base.Unit = core.assumeDowncast(%b.0)
      %n.0 : base.Int = core.getInteger_value(%v.0)
      ret(%n.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %v.0 : core.Value = base.callCode[[base.Int], core.Value](@toy.give, %x.0)
      %n.0 : base.Int = base.callCode[[core.Value], base.Int](@toy.unboxed, %v.0)
      %p.0 : base.Bool = core.ge(%n.0, 0)
      %a.0 : base.Unit = core.assertProperty(%p.0)
      %q.0 : base.Bool = core.eq(%n.0, 1)
      branch(%q.0) ^one.0() ^other.0()
    one.0():
      unreachable
    other.0():
      ret(%n.0)
  }
}"

/--

info: .toy.give [.toy.give!specification@ensures.0: an integer, not negative] receipt of downcast, path condition in the postcondition: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.give [.toy.give!specification@ensures.0: an integer, not negative] assumes specification, postcondition: post.0(%v.0 : core.Value):
.toy.unboxed [.toy.unboxed!downcast.d#0] assumes downcast, command: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.unboxed [.toy.unboxed!fault.n#0] asserts fault, command: %n.0 : base.Int = core.getInteger_value(%v.0)
.toy.main [$__externalAssume_.toy.main!.v#0] marks the call of a model, command: %v.0 : core.Value = base.callCode[[base.Int], core.Value](@toy.give, %x.0)
.toy.main [.toy.main!property.a#0] asserts property, command: %a.0 : base.Unit = core.assertProperty(%p.0)
.toy.main [.toy.main!fault^.one#0] asserts fault, command: unreachable
-/
#guard_msgs in
#eval statements trusting

/--

info: .toy.unboxed [.toy.unboxed] assumes downcast, path condition in the definition: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.give [.toy.give!specification@ensures.0: an integer, not negative] receipt of downcast, path condition in the postcondition: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.give [.toy.give!specification@ensures.0: an integer, not negative] assumes specification, postcondition: post.0(%v.0 : core.Value):
.toy.main [$__externalAssume_.toy.main!.v#0] marks the call of a model, command: %v.0 : core.Value = base.callCode[[base.Int], core.Value](@toy.give, %x.0)
.toy.main [.toy.main!property.a#0] asserts property, command: %a.0 : base.Unit = core.assertProperty(%p.0)
.toy.main [.toy.main!fault^.one#0] asserts fault, command: unreachable
-/
#guard_msgs in
#eval statements trusting (definable := ["unboxed"])

/--
info: .toy.count [.toy.count!property.inv#0] asserts property, invariant of source: %inv.0 : base.Unit = base.loopInvariant {
.toy.count [.toy.count!property.inv#0] asserts property, command: %inv.0 : base.Unit = base.loopInvariant {
-/
#guard_msgs in
#eval statements (loop nonNegative)

/--
info: .toy.count [.toy.count!fault.inv#0] asserts fault, invariant of fact: %inv.0 : base.Unit = base.loopInvariant {
.toy.count [.toy.count!fault.inv#0] asserts fault, command: %inv.0 : base.Unit = base.loopInvariant {
-/
#guard_msgs in
#eval statements (loop nonNegative) (suppliers := [("inv.0", .fact)])

/--
info: .toy.firstOf [.toy.firstOf!fault$.toy.firstOf$@requires.0: every element is not negative] asserts fault, precondition: pre.0():
.toy.firstOf [.toy.firstOf!fault.e#1] asserts fault, command: %e.1 : base.Int = core.seqSelect[base.Int](%s.0, 0)
-/
#guard_msgs in
#eval statements quantified

/-- The quantifier that a downcast is under: `%all.k` over `pred.k`. -/
private def downcastAll (k : Nat) (indent : String) : String :=
  s!"{indent}%all.{k} : base.Bool = core.forallInt \{
{indent}  pred.{k}(%i.{k} : base.Int):
{indent}    %b.{k} : base.Bool = core.isInteger(%v.0)
{indent}    %d.{k} : base.Unit = core.assumeDowncast(%b.{k})
{indent}    %n.{k} : base.Int = core.getInteger_value(%v.0)
{indent}    %ok.{k} : base.Bool = core.eq(%n.{k}, %i.{k})
{indent}    ret(%ok.{k})
{indent}}
"

/-- `f` uses a downcast under a quantifier at a loop head, in the head's invariant, which the
analysis states, and, with `use` `%all.0`, after the loop; `h` asserts `x ≥ 0` under its own
`requires x ≥ 0`, and `pos`, offered as definable and called by nobody, has a domain. -/
private def trustedAtHead (use : String) (extra : String := "") := s!"module toy \{
  func @toy.f(%v.0 : core.Value, %flag.0 : base.Bool) -> base.Int \{
    entry.0(%v.0 : core.Value, %flag.0 : base.Bool):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
{downcastAll 1 "          "}          ret(%all.1)
      }
{extra}{if use == "%all.0" then downcastAll 0 "      " else ""}      branch(%flag.0) ^head.0() ^exit.0()
    exit.0():
      %a.0 : base.Unit = core.assertProperty({use})
      ret(0)
  }
  func @toy.h(%x.0 : base.Int) -> base.Int
    requires \{
      rq.0():
        %nn.0 : base.Bool = core.ge(%x.0, 0)
        ret(%nn.0)
    } \{
    entry.0(%x.0 : base.Int):
      %a.0 : base.Bool = core.ge(%x.0, 0)
      %b.0 : base.Unit = core.assertProperty(%a.0)
      ret(%x.0)
  }
  func @toy.pos(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %nn.0 : base.Bool = core.ge(%x.0, 0)
      %ok.0 : base.Unit = core.assertProperty(%nn.0)
      ret(%x.0)
  }
}"

/--
info: .toy.f [.all#0] receipt of downcast, path condition in the command: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.f [.toy.f!fault.all#0] asserts fault, command: %all.0 : base.Bool = core.forallInt {
.toy.f [.toy.f!fault.inv#0] asserts fault, invariant of fact: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!fault.inv#0] receipt of downcast, path condition in the invariant of fact: %d.1 : base.Unit = core.assumeDowncast(%b.1)
.toy.f [.toy.f!fault.inv#0] asserts fault, command: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.a#0] asserts property, command: %a.0 : base.Unit = core.assertProperty(%all.0)
.toy.h [.toy.h!fault$.toy.h$@requires.0] asserts fault, precondition: rq.0():
.toy.h [.toy.h!property.b#0] asserts property, command: %b.0 : base.Unit = core.assertProperty(%a.0)
-/
#guard_msgs in
#eval statements (trustedAtHead "%all.0") (definable := ["pos"]) (suppliers := [("inv.0", .fact)])

/--
info: .toy.f [.toy.f!fault.inv#0] asserts fault, invariant of fact: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!fault.inv#0] receipt of downcast, path condition in the invariant of fact: %d.1 : base.Unit = core.assumeDowncast(%b.1)
.toy.f [.toy.f!fault.inv#0] asserts fault, command: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.a#0] asserts property, command: %a.0 : base.Unit = core.assertProperty(true)
.toy.h [.toy.h!fault$.toy.h$@requires.0] asserts fault, precondition: rq.0():
.toy.h [.toy.h!property.b#0] asserts property, command: %b.0 : base.Unit = core.assertProperty(%a.0)
-/
#guard_msgs in
#eval statements (trustedAtHead "true") (definable := ["pos"]) (suppliers := [("inv.0", .fact)])

-- A second invariant, `true`, reads none of the quantifier's downcasts, so it has no receipt.
/--
info: .toy.f [.all#0] receipt of downcast, path condition in the command: %d.0 : base.Unit = core.assumeDowncast(%b.0)
.toy.f [.toy.f!fault.all#0] asserts fault, command: %all.0 : base.Bool = core.forallInt {
.toy.f [.toy.f!fault.inv#0] asserts fault, invariant of fact: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!fault.inv#0] receipt of downcast, path condition in the invariant of fact: %d.1 : base.Unit = core.assumeDowncast(%b.1)
.toy.f [.toy.f!fault.inv#0] asserts fault, command: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!fault.inv#1] asserts fault, invariant of fact: %inv.1 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!fault.inv#1] asserts fault, command: %inv.1 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.a#0] asserts property, command: %a.0 : base.Unit = core.assertProperty(%all.0)
.toy.h [.toy.h!fault$.toy.h$@requires.0] asserts fault, precondition: rq.0():
.toy.h [.toy.h!property.b#0] asserts property, command: %b.0 : base.Unit = core.assertProperty(%a.0)
-/
#guard_msgs in
#eval statements (trustedAtHead "%all.0" "      %inv.1 : base.Unit = base.loopInvariant {\n        inv.1():\n          ret(true)\n      }\n")
  (definable := ["pos"]) (suppliers := [("inv.0", .fact), ("inv.1", .fact)])

/-! ## What a definition cannot say

A helper that assumes what no assertion before it checks blocks a run where the assumption
fails, which an expression cannot: offered as definable, it stays a procedure, and both runs
block.  A helper whose one block branches straight out of the function returns on both arms,
and is a function with a definition. -/

/-- `main` calls `stuck`, which assumes `false` and returns `17`. -/
private def blocking := "module toy {
  func @toy.stuck() -> base.Int {
    entry.0():
      %a.0 : base.Unit = core.assumeSpecification(false)
      ret(17)
  }
  func @toy.main() -> base.Int {
    entry.0():
      %v.0 : base.Int = base.callCode[[], base.Int](@toy.stuck)
      ret(%v.0)
  }
}"

/-- Whether the program of `c` defines the function `.toy.f`. -/
private def defines {α : Type} (c : Converted α) (f : String) : Bool :=
  c.program.decls.any fun
    | .func fn _ => fn.name.name == Convert.procedureName (nm ["toy", f])
    | _ => false

/-- Convert `text` with `definable` offered, say whether `f` became a definition, and run `main`
on `inputs` on both sides. -/
private def definedAndRun (text : String) (definable : List String) (f : String)
    (inputs : Array Input) : IO Unit := do
  let .ok m ← read text | IO.println "unread"
  match toCore m (definable := offered definable) with
  | .error e => IO.println e
  | .ok c =>
    IO.println s!"{f} defined: {defines c f}"
    runBoth m c "main" inputs

/--
info: stuck defined: false
main(): dyn blocked, core blocked
stuck defined: false
main(): dyn blocked, core blocked
-/
#guard_msgs in
#eval do
  definedAndRun blocking [] "stuck" #[]
  definedAndRun blocking ["stuck"] "stuck" #[]

/-- `pick` returns `1` or `0` by one branch out of the function; `main` calls it. -/
private def picking := "module toy {
  func @toy.pick(%p.0 : base.Bool) -> base.Int {
    entry.0(%p.0 : base.Bool):
      branch(%p.0) ^_(1) ^_(0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %p.0 : base.Bool = core.ge(%x.0, 0)
      %v.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.pick, %p.0)
      ret(%v.0)
  }
}"

/--
info: pick defined: true
main(3): dyn returned 1, core returned 1
-/
#guard_msgs in
#eval definedAndRun picking ["pick"] "pick" #[.int 3]

/-! ## Whose precondition a run fails

A run names the procedure of a model's precondition it fails, since two models' first unnamed
preconditions share a label. -/

/-- `main x` calls `half x`, which needs `x` even, then `third x`, which needs a multiple of
three. -/
private def models := "module toy {
  extern func @toy.half(%n.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %r.0 : base.Int = core.mod(%n.0, 2)
        %z.0 : base.Bool = core.eq(%r.0, 0)
        ret(%z.0)
    }
  extern func @toy.third(%n.0 : base.Int) -> base.Int
    requires {
      pre.1():
        %r.1 : base.Int = core.mod(%n.0, 3)
        %z.1 : base.Bool = core.eq(%r.1, 0)
        ret(%z.1)
    }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %h.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.half, %x.0)
      %t.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.third, %x.0)
      ret(%t.0)
  }
}"

/--
info: main(3): .toy.half!property$.toy.half$@requires.0
main(2): .toy.third!property$.toy.third$@requires.0
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read models | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  for x in [3, 2] do
    match Convert.Exec.run c (nm ["toy", "main"]) [.intConst Convert.execLoc x] with
    | .ok (.assertionFailed label) => IO.println s!"main({x}): {label}"
    | .ok r => IO.println s!"main({x}): {seenCore r}"
    | .error why => IO.println why

/-! ## The state at the call across a branch

An `ensures` clause may open the state at the call on each arm of a branch and close it after
the arms join, or open it before the branch and close it on each arm: the join reads in the
state both arms reach it in, at the call or after it, and an `inout` counter read there is
`old` exactly when that state is the call's. -/

/-- `bump`'s clause reads the counter at the call, opened `where` (`arms`, `before`), and
compares it with the result. -/
private def bump (opened : String) : String :=
  let (before, arm) := if opened == "arms" then ("", "%open.0 : base.Unit = core.callState\n        ")
    else ("%cs.0 : base.Unit = core.callState\n        ", "")
  let arm₂ := arm.replace "%open.0" "%open.1"
  s!"module toy \{
  extern func @toy.bump(%flag.0 : base.Bool) -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        {before}branch(%flag.0) ^left.0() ^right.0()
      left.0():
        {arm}jump ^both.0()
      right.0():
        {arm₂}jump ^both.0()
      both.0():
        %was.0 : base.Int = core.varGet_count
        %n.0 : base.Int = core.atCall[base.Int](%was.0)
        %ok.0 : base.Bool = core.eq(%n.0, %r.0)
        ret(%ok.0)
    }
}"

/-- `bump`'s clause opens the state at the call before the branch and closes it on each arm,
so the join reads the counter after the call. -/
private def bumpClosed := "module toy {
  extern func @toy.bump(%flag.0 : base.Bool) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %cs.0 : base.Unit = core.callState
        branch(%flag.0) ^left.0() ^right.0()
      left.0():
        %close.0 : base.Int = core.atCall[base.Int](0)
        jump ^both.0()
      right.0():
        %close.1 : base.Int = core.atCall[base.Int](0)
        jump ^both.0()
      both.0():
        %now.0 : base.Int = core.varGet_count
        %ok.0 : base.Bool = core.eq(%now.0, %r.0)
        ret(%ok.0)
    }
}"

/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
function |.toy.bump$ensures.0$.both#0$value| ($dyn.state.count$atCall : int, |.r#0| : int) : bool {
  $dyn.state.count$atCall == |.r#0|
}
procedure |.toy.bump| (|.flag#0| : bool, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.bump!specification@ensures.0|]: |.toy.bump$ensures.0$.both#0$value|(old $dyn.state.count, result);
  } ;

round trip: same text
-/
#guard_msgs in
#eval check (bump "arms")

/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
function |.toy.bump$ensures.0$.both#0$value| ($dyn.state.count$atCall : int, |.r#0| : int) : bool {
  $dyn.state.count$atCall == |.r#0|
}
procedure |.toy.bump| (|.flag#0| : bool, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.bump!specification@ensures.0|]: |.toy.bump$ensures.0$.both#0$value|(old $dyn.state.count, result);
  } ;

round trip: same text
-/
#guard_msgs in
#eval check (bump "before")

/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
function |.toy.bump$ensures.0$.both#0$value| ($dyn.state.count : int, |.r#0| : int) : bool {
  $dyn.state.count == |.r#0|
}
procedure |.toy.bump| (|.flag#0| : bool, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.bump!specification@ensures.0|]: |.toy.bump$ensures.0$.both#0$value|($dyn.state.count, result);
  } ;

round trip: same text
-/
#guard_msgs in
#eval check bumpClosed

/-! ## Reads in place, chained

A value used once, later in its block, is read in place there, with the values read in place
into it before; it keeps its local where a command between its definition and its use writes a
local its expression reads, here the cell's, through the value read in place into it. -/

/-- `f` reads the cell into `v`, adds one into `w`, then, with `write`, sets the cell, and
returns `w`. -/
public def chained (write : Bool) : String :=
  let set := if write then "%u.0 : base.Unit = base.refSet[base.Int](%c.0, 0)\n      " else ""
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %c.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)
      %v.0 : base.Int = base.refGet[base.Int](%c.0)
      %w.0 : base.Int = core.add(%v.0, 1)
      {set}ret(%w.0)
  }
}"

-- Without the write, `v` is read in place into `w`, and `w` into the return; with it, `w`
-- keeps its local, which `v` is read in place into.
/--
info: program Core;

procedure |.toy.f| (|.x#0| : int, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.c#0| : int := |.x#0|;
    result := int.add(|.c#0|, 1);
    return;
  }
};

round trip: same text
f(4): dyn returned 5, core returned 5
program Core;

procedure |.toy.f| (|.x#0| : int, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    var |.c#0| : int := |.x#0|;
    var |.w#0| : int := int.add(|.c#0|, 1);
    |.c#0| := 0;
    result := |.w#0|;
    return;
  }
};

round trip: same text
f(4): dyn returned 5, core returned 5
-/
#guard_msgs in
#eval show IO Unit from do
  check (chained false) [("f", #[.int 4])]
  check (chained true) [("f", #[.int 4])]

/-! ## A loop head's invariants, as assertions

Each item of a head's invariants is also a leading assertion of the head's block, so a run that
visits the head raises it.  A downcast, a bare fact or a binder's guard in the region is a guard,
part of where the region is defined, so a visit where one fails violates the invariant.  A
restated fact's assertion fails first, and so does the head.  A false head stops Core's run, as
Dyn's goes on: the runs differ only there. -/

/-- `f` enters a loop whose head's invariant is `region`, leaves it at once and returns `0`, its
exit first asserting `false` when `fails`. -/
public def headed (region : String) (fails : Bool) : String :=
  let exit := if fails then "      %no.1 : base.Bool = const false
      %u.0 : base.Unit = core.assertProperty(%no.1)\n" else ""
  s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
{region}
      }
      %c.0 : base.Bool = const false
      branch(%c.0) ^body.0() ^done.0()
    body.0():
      jump ^head.0()
    done.0():
{exit}      ret(0)
  }
}"

/-- The head regions: `false`; a downcast, a bare fact and a binder that guard; and a fact that
restates an assertion before it, which fails first. -/
public def headRegions : List (String × String) := [
  ("false", "          %no.0 : base.Bool = const false
          ret(%no.0)"),
  ("downcast", "          %no.0 : base.Bool = const false
          %d.0 : base.Unit = core.assumeDowncast(%no.0)
          ret(%no.0)"),
  ("fact", "          %no.0 : base.Bool = const false
          %d.0 : base.Unit = core.assumeFact(%no.0)
          ret(true)"),
  ("binder", "          %all.0 : base.Bool = core.forallInt {
            idx.0(%i.0 : base.Int):
              %z.0 : base.Bool = core.eq(%i.0, 0)
              branch(%z.0) ^zero.0() ^other.0()
            zero.0():
              %no.2 : base.Bool = const false
              %d.0 : base.Unit = core.assumeDowncast(%no.2)
              ret(true)
            other.0():
              %no.3 : base.Bool = const false
              %a.1 : base.Unit = core.assertFault(%no.3)
              ret(true)
          }
          ret(%all.0)"),
  ("restated", "          %no.0 : base.Bool = const false
          %a.0 : base.Unit = core.assertFault(%no.0)
          %d.0 : base.Unit = core.assumeFact(%no.0)
          ret(true)")]

/--
info: -- false
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn returned 0, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- false, the exit failing
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    assert [|.toy.f!property.u#0|]: false;
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn failed property, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- downcast
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn returned 0, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- downcast, the exit failing
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    assert [|.toy.f!property.u#0|]: false;
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn failed property, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- fact
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn returned 0, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- fact, the exit failing
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    assert [|.toy.f!property.u#0|]: false;
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn failed property, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- binder
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = (((forall |.i#0| : int :: false) && (forall |.i#0| : int :: true)))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: (forall |.i#0| : int :: false) && (forall |.i#0| : int :: true);
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn returned 0, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- binder, the exit failing
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = (((forall |.i#0| : int :: false) && (forall |.i#0| : int :: true)))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: (forall |.i#0| : int :: false) && (forall |.i#0| : int :: true);
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    assert [|.toy.f!property.u#0|]: false;
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn failed property, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- restated
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn returned 0, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-- restated, the exit failing
program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.f!.head#0|: {
    assert [|.toy.f!property.inv#0|]: false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    assert [|.toy.f!property.u#0|]: false;
    result := 0;
    return;
  }
};

round trip: same text
f(): dyn failed property, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, region) in headRegions do
    for fails in [false, true] do
      IO.println s!"-- {name}{if fails then ", the exit failing" else ""}"
      check (headed region fails) [("f", #[])]

-- A head's downcast and its bare fact are each a guard of the invariant's region; the downcast's
-- receipt is a path condition of the invariant, and the fact, which the item checks, has none.
/--

info: .toy.f [.toy.f!property.inv#0] asserts property, invariant of source: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.inv#0] receipt of downcast, path condition in the invariant of source: %d.0 : base.Unit = core.assumeDowncast(%no.0)
.toy.f [.toy.f!property.inv#0] asserts property, command: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.inv#0] asserts property, invariant of source: %inv.0 : base.Unit = base.loopInvariant {
.toy.f [.toy.f!property.inv#0] asserts property, command: %inv.0 : base.Unit = base.loopInvariant {
-/
#guard_msgs in
#eval show IO Unit from do
  for name in ["downcast", "fact"] do
    if let some (_, region) := headRegions.find? (·.1 == name) then statements (headed region false)

/-- `f n v` enters a loop whose head has a gap's invariant, `v` an integer not negative under the
downcast `n ≥ 0`, its domain that `v` is an integer, then a fact's, `n ≥ 0`, then leaves the loop
and returns `0`. -/
public def gapHead := "module toy {
  func @toy.f(%n.0 : base.Int, %v.0 : core.Value) -> base.Int {
    entry.0(%n.0 : base.Int, %v.0 : core.Value):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %c.0 : base.Bool = core.ge(%n.0, 0)
          %d.0 : base.Unit = core.assumeDowncast(%c.0)
          %x.0 : base.Int = core.getInteger_value(%v.0)
          %p.0 : base.Bool = core.ge(%x.0, 0)
          ret(%p.0)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %q.0 : base.Bool = core.ge(%n.0, 0)
          ret(%q.0)
      }
      %k.0 : base.Bool = const false
      branch(%k.0) ^body.0() ^done.0()
    body.0():
      jump ^head.0()
    done.0():
      ret(0)
  }
}"

-- The gap is two items, its domain then its value, and the fact holds where the gap does: the
-- gap's domain, its guard `n ≥ 0` and that `v` is an integer, fails at `n < 0` and where `v` is no
-- integer, and its value where `v` is negative.
/--
info: program Core;

datatype $dyn.type.core.Value {
  $dyn.ctor.core.integer($dyn.field.core.integer.value : int),
  $dyn.ctor.core.exceptional(),
  $dyn.ctor.core.unit()
};
procedure |.toy.f| (|.n#0| : int, |.v#0| : $dyn.type.core.Value, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|))), loopInvariant = ((int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|) ==> int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|), 0))), loopInvariant = ((int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|) && int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|), 0) ==> int.ge(|.n#0|, 0)))] |.toy.f!.head#0|: {
    assert [|.toy.f!fault.inv#0|]: int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|);
    assert [|.toy.f!unmodelled.inv#0|]: int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|) ==> int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|), 0);
    assert [|.toy.f!fault.inv#1|]: int.ge(|.n#0|, 0) && $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|) && int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|), 0) ==> int.ge(|.n#0|, 0);
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(int.neg(1), $dyn.ctor.core.exceptional): dyn returned 0, core stopped at the invariant .toy.f!fault.inv#0 @.toy.f ^.head#0
f(5, $dyn.ctor.core.integer(3)): dyn returned 0, core returned 0
f(5, $dyn.ctor.core.exceptional): dyn returned 0, core stopped at the invariant .toy.f!fault.inv#0 @.toy.f ^.head#0
f(5, $dyn.ctor.core.integer(int.neg(2))): dyn returned 0, core stopped at the invariant .toy.f!unmodelled.inv#0 @.toy.f ^.head#0
.toy.f	.toy.f!.head#0	0	.toy.f!fault.inv#0	lowering
.toy.f	.toy.f!.head#0	1	.toy.f!unmodelled.inv#0	gap
.toy.f	.toy.f!.head#0	2	.toy.f!fault.inv#1	fact
-/
#guard_msgs in
#eval show IO Unit from do
  check gapHead [("f", #[.int (-1), .value .exceptional]), ("f", #[.int 5, .value (.integer 3)]),
      ("f", #[.int 5, .value .exceptional]), ("f", #[.int 5, .value (.integer (-2))])]
    (suppliers := [("inv.0", .gap), ("inv.1", .fact)])
  let .ok m ← read gapHead | IO.println "unread"
  let .ok c := toCore m (suppliers := [("inv.0", .gap), ("inv.1", .fact)]) | IO.println "unconverted"
  IO.print c.catalogText

/-- `f n` enters a loop whose head has a gap's invariant, `true` under the downcast `n ≥ 0`, then
a fact's, which states a quantifier of downcasts it does not need and returns `false`. -/
public def gapFirst := "module toy {
  func @toy.f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %c.0 : base.Bool = core.ge(%n.0, 0)
          %d.0 : base.Unit = core.assumeDowncast(%c.0)
          ret(true)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %all.0 : base.Bool = core.forallInt {
            k.0(%k.0 : base.Int):
              %kk.0 : base.Int = core.mul(%k.0, %k.0)
              %nn.0 : base.Bool = core.ge(%kk.0, 0)
              %e.0 : base.Unit = core.assumeDowncast(%nn.0)
              ret(true)
          }
          ret(false)
      }
      %b.0 : base.Bool = const false
      branch(%b.0) ^body.0() ^done.0()
    body.0():
      jump ^head.0()
    done.0():
      ret(0)
  }
}"

-- The gaps before an item guard it first: the gap's domain is its guard `n ≥ 0`, which fails at
-- `n < 0`; under the gap the fact's item is `false`, whatever its binder's guards.
/--
info: program Core;

procedure |.toy.f| (|.n#0| : int, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    goto |.toy.f!.head#0|;
  }
  @[loopInvariant = ((int.ge(|.n#0|, 0))), loopInvariant = ((true)), loopInvariant = ((int.ge(|.n#0|, 0) ==> false))] |.toy.f!.head#0|: {
    assert [|.toy.f!fault.inv#0|]: int.ge(|.n#0|, 0);
    assert [|.toy.f!unmodelled.inv#0|]: true;
    assert [|.toy.f!fault.inv#1|]: int.ge(|.n#0|, 0) ==> false;
    branch (false) goto |.toy.f!.body#0| else goto |.toy.f!.done#0|;
  }
  |.toy.f!.body#0|: {
    goto |.toy.f!.head#0|;
  }
  |.toy.f!.done#0|: {
    result := 0;
    return;
  }
};

round trip: same text
f(int.neg(1)): dyn returned 0, core stopped at the invariant .toy.f!fault.inv#0 @.toy.f ^.head#0
-/
#guard_msgs in
#eval check gapFirst [("f", #[.int (-1)])] (suppliers := [("inv.0", .gap), ("inv.1", .fact)])

/-! ## Checked `ensures` at each exit

Core's semantics raises no event where a body finishes, so each exit of a function with a body
asserts each of its checked `ensures` clauses after the output is assigned, the postcondition's
own expression, `old` of an `inout` state variable included; the postcondition stays in the
specification for callers.  A run of the program checks it there, so where the clause is false
Core's run stops at the exit's assertion and Dyn's engine, which runs no contract, returns. -/

/-- `step x` adds one to the count on both of its exits and ensures it, the count at the call
read as Core's `old`; with `bad`, its second exit adds nothing.  `once` adds four, then calls
`step`, and ensures the count grew by five: its own `old`, of the variable `step` takes `inout`
too, is the count at its own entry, not at `step`'s. -/
public def exitChecks (bad : Bool) : String :=
  let add := if bad then "" else "%u.1 : base.Unit = core.varSet_count(%m.0)\n      "
  s!"module toy \{
  func @toy.step(%x.0 : base.Int) -> base.Int
    ensures \"the count grows by one\" \{
      post.0(%r.0 : base.Int):
        %now.0 : base.Int = core.varGet_count
        %cs.0 : base.Unit = core.callState
        %was.0 : base.Int = core.varGet_count
        %was.1 : base.Int = core.atCall[base.Int](%was.0)
        %one.0 : base.Int = core.add(%was.1, 1)
        %ok.0 : base.Bool = core.eq(%now.0, %one.0)
        ret(%ok.0)
    } \{
    entry.0(%x.0 : base.Int):
      %n.0 : base.Int = core.varGet_count
      %m.0 : base.Int = core.add(%n.0, 1)
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^up.0() ^down.0()
    up.0():
      %u.0 : base.Unit = core.varSet_count(%m.0)
      ret(1)
    down.0():
      {add}ret(2)
  }
  func @toy.once(%x.0 : base.Int) -> base.Int
    ensures \"step grows the count by one after four\" \{
      post.0(%r.0 : base.Int):
        %now.0 : base.Int = core.varGet_count
        %cs.0 : base.Unit = core.callState
        %was.0 : base.Int = core.varGet_count
        %was.1 : base.Int = core.atCall[base.Int](%was.0)
        %one.0 : base.Int = core.add(%was.1, 5)
        %ok.0 : base.Bool = core.eq(%now.0, %one.0)
        ret(%ok.0)
    } \{
    entry.0(%x.0 : base.Int):
      %c.0 : base.Int = core.varGet_count
      %c.1 : base.Int = core.add(%c.0, 4)
      %u.2 : base.Unit = core.varSet_count(%c.1)
      %r.1 : base.Int = base.callCode[[base.Int], base.Int](@toy.step, %x.0)
      ret(%r.1)
  }
}"

/--
info: program Core;

procedure |.toy.step| (|.x#0| : int, inout $dyn.state.count : int, out result : int)
spec {
  ensures [|.toy.step!property@ensures.0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
  } opaque cfg |.toy.step!.entry#0| {
  |.toy.step!.entry#0|: {
    var |.m#0| : int := int.add($dyn.state.count, 1);
    branch (int.gt(|.x#0|, 0)) goto |.toy.step!.up#0| else goto |.toy.step!.down#0|;
  }
  |.toy.step!.up#0|: {
    $dyn.state.count := |.m#0|;
    result := 1;
    assert [|.toy.step!property@ensures.0^.up#0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
    return;
  }
  |.toy.step!.down#0|: {
    $dyn.state.count := |.m#0|;
    result := 2;
    assert [|.toy.step!property@ensures.0^.down#0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
    return;
  }
};
procedure |.toy.once| (|.x#0| : int, inout $dyn.state.count : int, out result : int)
spec {
  ensures [|.toy.once!property@ensures.0: step grows the count by one after four|]: $dyn.state.count == int.add(old $dyn.state.count, 5);
  } opaque cfg |.toy.once!.entry#0| {
  |.toy.once!.entry#0|: {
    var |.r#1| : int;
    $dyn.state.count := int.add($dyn.state.count, 4);
    call |.toy.step|(|.x#0|, inout $dyn.state.count, out |.r#1|);
    result := |.r#1|;
    assert [|.toy.once!property@ensures.0^.entry#0: step grows the count by one after four|]: $dyn.state.count == int.add(old $dyn.state.count, 5);
    return;
  }
};

round trip: same text
step(1): dyn returned 1, core returned 1
step(0): dyn returned 2, core returned 2
once(0): dyn returned 2, core returned 2
-/
#guard_msgs in
#eval check (exitChecks false) [("step", #[.int 1]), ("step", #[.int 0]), ("once", #[.int 0])]

-- With `bad`, the second exit's assertion is false: Core's run stops there, in `step` and in
-- `once`, which runs `step`'s body, where Dyn's engine, which runs no contract, returns.
/--
info: program Core;

procedure |.toy.step| (|.x#0| : int, inout $dyn.state.count : int, out result : int)
spec {
  ensures [|.toy.step!property@ensures.0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
  } opaque cfg |.toy.step!.entry#0| {
  |.toy.step!.entry#0|: {
    var |.m#0| : int := int.add($dyn.state.count, 1);
    branch (int.gt(|.x#0|, 0)) goto |.toy.step!.up#0| else goto |.toy.step!.down#0|;
  }
  |.toy.step!.up#0|: {
    $dyn.state.count := |.m#0|;
    result := 1;
    assert [|.toy.step!property@ensures.0^.up#0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
    return;
  }
  |.toy.step!.down#0|: {
    result := 2;
    assert [|.toy.step!property@ensures.0^.down#0: the count grows by one|]: $dyn.state.count == int.add(old $dyn.state.count, 1);
    return;
  }
};
procedure |.toy.once| (|.x#0| : int, inout $dyn.state.count : int, out result : int)
spec {
  ensures [|.toy.once!property@ensures.0: step grows the count by one after four|]: $dyn.state.count == int.add(old $dyn.state.count, 5);
  } opaque cfg |.toy.once!.entry#0| {
  |.toy.once!.entry#0|: {
    var |.r#1| : int;
    $dyn.state.count := int.add($dyn.state.count, 4);
    call |.toy.step|(|.x#0|, inout $dyn.state.count, out |.r#1|);
    result := |.r#1|;
    assert [|.toy.once!property@ensures.0^.entry#0: step grows the count by one after four|]: $dyn.state.count == int.add(old $dyn.state.count, 5);
    return;
  }
};

round trip: same text
step(1): dyn returned 1, core returned 1
step(0): dyn returned 2, core failed property DIFFER
once(0): dyn returned 2, core failed property DIFFER
-/
#guard_msgs in
#eval check (exitChecks true) [("step", #[.int 1]), ("step", #[.int 0]), ("once", #[.int 0])]

/-- `main` calls `three`, a function with a body and three `requires` clauses, of which `1`
meets the first and the third but not the second: a call raises each in order, under the
callee's labels, so Core's run fails at the second, after the first holds, where Dyn's engine,
which runs no contract, returns. -/
public def middleRequires := "module toy {
  func @toy.three(%x.0 : base.Int) -> base.Int
    requires \"not negative\" {
      pre.0():
        %a.0 : base.Bool = core.ge(%x.0, 0)
        ret(%a.0)
    }
    requires \"above five\" {
      pre.1():
        %b.0 : base.Bool = core.gt(%x.0, 5)
        ret(%b.0)
    }
    requires \"below a hundred\" {
      pre.2():
        %c.0 : base.Bool = core.lt(%x.0, 100)
        ret(%c.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.three, %x.0)
      ret(%r.0)
  }
}"

/--
info: program Core;

procedure |.toy.three| (|.x#0| : int, out result : int)
spec {
  requires [|.toy.three!fault$.toy.three$@requires.0: not negative|]: int.ge(|.x#0|, 0);
  requires [|.toy.three!fault$.toy.three$@requires.1: above five|]: int.gt(|.x#0|, 5);
  requires [|.toy.three!fault$.toy.three$@requires.2: below a hundred|]: int.lt(|.x#0|, 100);
  } opaque cfg |.toy.three!.entry#0| {
  |.toy.three!.entry#0|: {
    result := |.x#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#0| : int;
    call |.toy.three|(|.x#0|, out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
main(1): dyn returned 1, core failed fault DIFFER
main(7): dyn returned 7, core returned 7
main(1) stops at .toy.three!fault$.toy.three$@requires.1: above five
-/
#guard_msgs in
#eval show IO Unit from do
  check middleRequires [("main", #[.int 1]), ("main", #[.int 7])]
  let .ok m ← read middleRequires | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  match Convert.Exec.run c (nm ["toy", "main"]) [(Input.int 1).core] with
  | .ok (.assertionFailed label) => IO.println s!"main(1) stops at {label}"
  | _ => IO.println "main(1) does not stop at an assertion"

/-- `main` calls `three` twice, at `x` and at `x + 10`: each call raises `three`'s clauses under
the clauses' labels, the same at both calls. -/
public def twoCalls : String :=
  (middleRequires.replace "      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.three, %x.0)
      ret(%r.0)" "      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.three, %x.0)
      %y.0 : base.Int = core.add(%x.0, 10)
      %r.1 : base.Int = base.callCode[[base.Int], base.Int](@toy.three, %y.0)
      %s.0 : base.Int = core.add(%r.0, %r.1)
      ret(%s.0)")

/--
info: program Core;

procedure |.toy.three| (|.x#0| : int, out result : int)
spec {
  requires [|.toy.three!fault$.toy.three$@requires.0: not negative|]: int.ge(|.x#0|, 0);
  requires [|.toy.three!fault$.toy.three$@requires.1: above five|]: int.gt(|.x#0|, 5);
  requires [|.toy.three!fault$.toy.three$@requires.2: below a hundred|]: int.lt(|.x#0|, 100);
  } opaque cfg |.toy.three!.entry#0| {
  |.toy.three!.entry#0|: {
    result := |.x#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#0| : int;
    var |.r#1| : int;
    call |.toy.three|(|.x#0|, out |.r#0|);
    call |.toy.three|(int.add(|.x#0|, 10), out |.r#1|);
    result := int.add(|.r#0|, |.r#1|);
    return;
  }
};

round trip: same text
main(7): dyn returned 24, core returned 24
-/
#guard_msgs in
#eval check twoCalls [("main", #[.int 7])]

/-! ## Several assertions at one site

A quantifier's body that asserts under two kinds is two assertions at its site, one per kind, of
which a run makes the one false that its input falsifies; and what a call asserts depends on
whether the callee is a definition: its domain at the call, or the callee's own assertion.  A
callee whose domain would have parts of two kinds stays a procedure, which fails first where
its body does. -/

/-- `f b` asserts, under a quantifier, `b` as a property and `!b` as a fault. -/
public def twoKinds := "module toy {
  func @toy.f(%b.0 : base.Bool) -> base.Bool {
    entry.0(%b.0 : base.Bool):
      %q.0 : base.Bool = core.forallInt {
        q.0(%i.0 : base.Int):
          %a.0 : base.Unit = core.assertProperty(%b.0)
          %nb.0 : base.Bool = core.boolNot(%b.0)
          %a.1 : base.Unit = core.assertFault(%nb.0)
          ret(true)
      }
      ret(%q.0)
  }
}"

/-- `first s` reads the first element of `s`; `main` calls it on `[x]`, and on the empty sequence. -/
public def extraction := "module toy {
  func @toy.first(%s.0 : base.Sequence(base.Int)) -> base.Int {
    entry.0(%s.0 : base.Sequence(base.Int)):
      %h.0 : base.Int = core.seqSelect[base.Int](%s.0, 0)
      ret(%h.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %e.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %h.1 : base.Int = base.callCode[[base.Sequence(base.Int)], base.Int](@toy.first, %e.0)
      ret(%h.1)
  }
}"

-- With `first` a definition, `main` asserts its domain at the call; with `first` a procedure,
-- `first` asserts the read's guard itself: either way a run of `main` fails as a fault.  Core's
-- run of `f` makes false the assertion its input falsifies, the fault at `true`, the property at
-- `false`; Dyn's engine runs no quantifier, a gap of its own.
/--
info: program Core;

procedure |.toy.f| (|.b#0| : bool, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!property.q#0|]: forall |.i#0| : int :: |.b#0|;
    assert [|.toy.f!fault.q#0|]: forall |.i#0| : int :: !|.b#0|;
    var |.q#0| : bool := forall |.i#0| : int :: true;
    result := |.q#0|;
    return;
  }
};

round trip: same text
f(true): dyn other: Strata.Dyn.Exec.Fault.gap "core.forallInt: a logical formula does not execute", core failed fault DIFFER
f(false): dyn other: Strata.Dyn.Exec.Fault.gap "core.forallInt: a logical formula does not execute", core failed property DIFFER
program Core;

function |.toy.first| (|.s#0| : Sequence int) : int {
  Sequence.select!(|.s#0|, 0)
}
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.e#0| : Sequence int := Sequence.empty<int>();
    assert [|.toy.main!fault.h#1|]: int.le(0, 0) && int.lt(0, Sequence.length(|.e#0|));
    var |.h#1| : int := |.toy.first|(|.e#0|);
    result := |.h#1|;
    return;
  }
};

round trip: same text
main(0): dyn failed fault, core failed fault
program Core;

procedure |.toy.first| (|.s#0| : Sequence int, out result : int)
opaque cfg |.toy.first!.entry#0| {
  |.toy.first!.entry#0|: {
    assert [|.toy.first!fault.h#0|]: int.le(0, 0) && int.lt(0, Sequence.length(|.s#0|));
    var |.h#0| : int := Sequence.select!(|.s#0|, 0);
    result := |.h#0|;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.h#1| : int;
    var |.e#0| : Sequence int := Sequence.empty<int>();
    call |.toy.first|(|.e#0|, out |.h#1|);
    result := |.h#1|;
    return;
  }
};

round trip: same text
main(0): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval show IO Unit from do
  check twoKinds [("f", #[.bool true]), ("f", #[.bool false])]
  check extraction [("main", #[.int 0])] (definable := ["first"])
  check extraction [("main", #[.int 0])]

/-- `f b` asserts `b` as unmodelled, then as a property, and returns `0`; `main x` calls it at
whether `x` is positive. -/
public def unmodelledFirst := "module toy {
  func @toy.f(%b.0 : base.Bool) -> base.Int {
    entry.0(%b.0 : base.Bool):
      %a.0 : base.Unit = core.assertUnmodelled(%b.0)
      %a.1 : base.Unit = core.assertProperty(%b.0)
      ret(0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      %r.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.f, %pos.0)
      ret(%r.0)
  }
}"

-- Offered as definable, `f` stays a procedure: as a definition its domain would have a part of
-- each kind, which a use asserts in the order of the kinds, the property first, where the body
-- fails as unmodelled first.  Its twin, not offered, is the same program.
/--
info: program Core;

procedure |.toy.f| (|.b#0| : bool, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!unmodelled.a#0|]: |.b#0|;
    assert [|.toy.f!property.a#1|]: |.b#0|;
    result := 0;
    return;
  }
};
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#0| : int;
    call |.toy.f|(int.gt(|.x#0|, 0), out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
main(0): dyn failed unmodelled, core failed unmodelled
main(1): dyn returned 0, core returned 0
the twin: the same program
-/
#guard_msgs in
#eval show IO Unit from do
  check unmodelledFirst [("main", #[.int 0]), ("main", #[.int 1])] (definable := ["f"])
  let .ok m ← read unmodelledFirst | IO.println "unread"
  match toCore m (definable := offered ["f"]), toCore m with
  | .ok offeredAs, .ok twin =>
    IO.println s!"the twin: {if toString offeredAs.program == toString twin.program
      then "the same program" else "another program"}"
  | _, _ => IO.println "the twin: unconverted"

/-! ## Edge cases of the boundary

A clause's label and a body's assertion named like it differ (`clauseSite`); a clause may read
the `base.Unit` result of a statement in it; a function offered as definable whose every path
ends in `unreachable` stays a procedure; a run's input may itself be a quantifier, which the run
decides as it decides one in a procedure. -/

private def clauseNamed := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int
    ensures {
      post.0(%r.0 : base.Int):
        ret(true)
    } {
    entry.0(%x.0 : base.Int):
      %ensures.0 : base.Unit = core.assertProperty(true)
      ret(%x.0)
  }
}"

private def unitRead := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %a.0 : base.Unit = core.assertFault(true)
        %p.0 : base.Bool = core.same[base.Unit](%a.0, unit)
        ret(%p.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

private def dead := "module toy {
  func @toy.f() -> base.Int {
    entry.0():
      unreachable
  }
}"

/--
info: program Core;

procedure |.toy.f| (|.x#0| : int, out result : int)
spec {
  ensures [|.toy.f!property@ensures.0|]: true;
  } opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!property.ensures#0|]: true;
    result := |.x#0|;
    assert [|.toy.f!property@ensures.0^.entry#0|]: true;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check clauseNamed

/--
info: program Core;

datatype $dyn.type.base.Unit {
  $dyn.ctor.base.unit()
};
procedure |.toy.f| (|.x#0| : int, out result : int)
spec {
  requires [|.toy.f!fault$.toy.f$@requires.0|]: $dyn.ctor.base.unit == $dyn.ctor.base.unit;
  } opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    result := |.x#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check unitRead

/--
info: program Core;

procedure |.toy.f| (out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!fault^.entry#0|]: false;
    return;
  }
};

round trip: same text
f(): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval check dead [("f", #[])] (definable := ["f"])

private def quantifiedInput := "module toy {
  func @toy.boolToInt(%p.0 : base.Bool) -> base.Int {
    entry.0(%p.0 : base.Bool):
      branch(%p.0) ^yes.0() ^no.0()
    yes.0():
      ret(1)
    no.0():
      ret(0)
  }
}"

/--
info: boolToInt(∀ i, i < 0 ∨ i ≥ 0): returned 1
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read quantifiedInput | IO.println "unread"
  let .ok c := toCore m | IO.println "unconverted"
  let e := Convert.execLoc
  let app (n : String) (a b : Core.Expression.Expr) : Core.Expression.Expr :=
    .app e (.app e (.op e ⟨n, ()⟩ none) a) b
  let i : Core.Expression.Expr := .bvar e 0
  let q : Core.Expression.Expr := .quant e .all "i" (some .int) (Lambda.LExpr.noTrigger e)
    (app "Bool.Or" (app "Int.Lt" i (.intConst e 0)) (app "Int.Ge" i (.intConst e 0)))
  match Convert.Exec.run c (nm ["toy", "boolToInt"]) [q] with
  | .ok r => IO.println s!"boolToInt(∀ i, i < 0 ∨ i ≥ 0): {seenCore r}"
  | .error why => IO.println why

/-! ## Runs that do not end

A loop that never leaves and a recursion that never returns: each runs out of fuel on both
sides, Dyn's after its steps and Core's after its steps or its nested calls, `idle`'s loop that
records no event included.  (Where Core's run stops at an expression, the run tries again with
twice the fuel, and a stop the larger fuel gets past is reported as running out: `Exec.run`.)  The
stage declares that the module's functions count their depth, so that `down`, which calls itself,
converts: the declaration is false of `down`, and the comparison of runs that do not end does not
rest on it. -/

/-- `spin x` loops while `x` is not negative, asserting `true` each time, and `idle x` without
asserting anything; `down x` calls itself. -/
private def diverging := "module toy {
  func @toy.spin(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      jump ^loop.0()
    loop.0():
      %a.0 : base.Unit = core.assertFault(true)
      %p.0 : base.Bool = core.ge(%x.0, 0)
      branch(%p.0) ^loop.0() ^done.0()
    done.0():
      ret(%x.0)
  }
  func @toy.idle(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      jump ^loop.0()
    loop.0():
      %p.0 : base.Bool = core.ge(%x.0, 0)
      branch(%p.0) ^loop.0() ^done.0()
    done.0():
      ret(%x.0)
  }
  func @toy.down(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.down, %x.0)
      ret(%r.0)
  }
}"

/--
info: program Core;

procedure |.toy.spin| (|.x#0| : int, out result : int)
opaque cfg |.toy.spin!.entry#0| {
  |.toy.spin!.entry#0|: {
    goto |.toy.spin!.loop#0|;
  }
  |.toy.spin!.loop#0|: {
    assert [|.toy.spin!fault.a#0|]: true;
    branch (int.ge(|.x#0|, 0)) goto |.toy.spin!.loop#0| else goto |.toy.spin!.done#0|;
  }
  |.toy.spin!.done#0|: {
    result := |.x#0|;
    return;
  }
};
procedure |.toy.idle| (|.x#0| : int, out result : int)
opaque cfg |.toy.idle!.entry#0| {
  |.toy.idle!.entry#0|: {
    goto |.toy.idle!.loop#0|;
  }
  |.toy.idle!.loop#0|: {
    branch (int.ge(|.x#0|, 0)) goto |.toy.idle!.loop#0| else goto |.toy.idle!.done#0|;
  }
  |.toy.idle!.done#0|: {
    result := |.x#0|;
    return;
  }
};
procedure |.toy.down| (|.x#0| : int, out result : int)
opaque cfg |.toy.down!.entry#0| {
  |.toy.down!.entry#0|: {
    var |.r#0| : int;
    call |.toy.down|(|.x#0|, out |.r#0|);
    result := |.r#0|;
    return;
  }
};

round trip: same text
spin(1): dyn exhausted, core exhausted
spin(int.neg(1)): dyn returned -1, core returned -1
idle(1): dyn exhausted, core exhausted
down(1): dyn exhausted, core exhausted
-/
#guard_msgs in
#eval check diverging
  [("spin", #[.int 1]), ("spin", #[.int (-1)]), ("idle", #[.int 1]), ("down", #[.int 1])]
  (countsDepth := true)


/-! ## Idle procedures -/

/-- `idle` is an extern with no clause that nothing calls, `framed` the same with a `writes` frame,
`called` one that `main` calls and `clause` one with a `free ensures`: the program leaves out the
first two, idle procedures, and keeps the others. -/
def idleExterns := "module toy {
  extern func @toy.idle(%x.0 : base.Int) -> base.Int
  extern func @toy.framed(%x.0 : base.Int) -> base.Int
    writes({
      w.0():
        %l.0 : base.Loc = core.noLoc
        ret(%l.0)
    })
  extern func @toy.called(%x.0 : base.Int) -> base.Int
  extern func @toy.clause(%x.0 : base.Int) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %t.0 : base.Bool = const true
        ret(%t.0)
    }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.called, %x.0)
      ret(%y.0)
  }
}"

/--

info: [.toy.called, .toy.clause, .toy.main]
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read idleExterns | throw (.userError "does not read")
  let .ok c := toCore m | throw (.userError "refused")
  IO.println (c.program.decls.filterMap fun | .proc p _ => some p.header.name.name | _ => none)


/-! ## A definition's domain, owed by its callers -/

/-- `f`, offered as definable, asserts `x ≥ 0` unmodelled; `main` calls it. -/
def owedDomain := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %z.0 : base.Int = const 0
      %p.0 : base.Bool = core.ge(%x.0, %z.0)
      %t.0 : base.Unit = core.assertUnmodelled(%p.0)
      ret(%x.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.f, %x.0)
      ret(%y.0)
  }
}"

-- The definition declares no precondition, and its caller still asserts its unmodelled domain,
-- under that kind, before it applies it.
/-- info: .toy.main [.toy.main!unmodelled.y#0] asserts unmodelled, command: %y.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.f, %x.0)
program Core;

function |.toy.f| (|.x#0| : int) : int {
  |.x#0|
}
procedure |.toy.main| (|.x#0| : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    assert [|.toy.main!unmodelled.y#0|]: int.ge(|.x#0|, 0);
    var |.y#0| : int := |.toy.f|(|.x#0|);
    result := |.y#0|;
    return;
  }
};

round trip: same text
main(1): dyn returned 1, core returned 1
main(int.neg(1)): dyn failed unmodelled, core failed unmodelled -/
#guard_msgs in
#eval do
  statements owedDomain (definable := ["f"])
  check owedDomain [("main", #[.int 1]), ("main", #[.int (-1)])] (definable := ["f"])

/-! ## A sequence read's range in a free clause and in a loop invariant

Strata's total sequence forms carry no check of their own: a read's range is the conversion's.
In a free clause it is the antecedent, so the clause assumes nothing where the read is out of
range; in a loop invariant it is a conjunct, which the loop cut asserts on entry and at each latch
(`StrataPythonTestExtra/DynCoreVerifyTest.lean`, `seqInvariant`). -/

/-- `peek s i`, an extern that assumes its result is at most the element of `s` at `i`. -/
def freeRead := "module toy {
  extern func @toy.peek(%s.0 : base.Sequence(base.Int), %i.0 : base.Int) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %v.0 : base.Int = core.seqSelect[base.Int](%s.0, %i.0)
        %ok.0 : base.Bool = core.ge(%v.0, %r.0)
        ret(%ok.0)
    }
}"

/-- `scan s n` counts from `0` to `n`; its head reads `s` at the counter, an invariant whose only
condition is that the counter is in range (the element is at least itself). -/
public def seqInvariant := "module toy {
  func @toy.scan(%s.0 : base.Sequence(base.Int), %n.0 : base.Int) -> base.Int {
    entry.0(%s.0 : base.Sequence(base.Int), %n.0 : base.Int):
      %i.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %c.0 : base.Int = base.refGet[base.Int](%i.0)
          %v.0 : base.Int = core.seqSelect[base.Int](%s.0, %c.0)
          %ok.0 : base.Bool = core.ge(%v.0, %v.0)
          ret(%ok.0)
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

-- The free clause's read range is its antecedent; the invariant's, its first conjunct.
/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.peek| (|.s#0| : Sequence int, |.i#0| : int, inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.peek!specification@ensures.0|]: int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#0|)) ==> int.ge(Sequence.select!(|.s#0|, |.i#0|), result);
  } ;

round trip: same text
program Core;

function |.toy.scan$.inv#0$.inv#0$2$value| (|.v#0| : int) : bool {
  int.ge(|.v#0|, |.v#0|)
}
procedure |.toy.scan| (|.s#0| : Sequence int, |.n#0| : int, out result : int)
opaque cfg |.toy.scan!.entry#0| {
  |.toy.scan!.entry#0|: {
    var |.i#0| : int := 0;
    goto |.toy.scan!.head#0|;
  }
  @[loopInvariant = ((int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#0|)) && |.toy.scan$.inv#0$.inv#0$2$value|(Sequence.select!(|.s#0|, |.i#0|))))] |.toy.scan!.head#0|: {
    assert [|.toy.scan!property.inv#0|]: int.le(0, |.i#0|) && int.lt(|.i#0|, Sequence.length(|.s#0|)) && |.toy.scan$.inv#0$.inv#0$2$value|(Sequence.select!(|.s#0|, |.i#0|));
    branch (int.lt(|.i#0|, |.n#0|)) goto |.toy.scan!.body#0| else goto |.toy.scan!.done#0|;
  }
  |.toy.scan!.body#0|: {
    |.i#0| := int.add(|.i#0|, 1);
    goto |.toy.scan!.head#0|;
  }
  |.toy.scan!.done#0|: {
    result := |.i#0|;
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval do
  check freeRead
  check seqInvariant

end Strata.Dyn.ConvertTest
