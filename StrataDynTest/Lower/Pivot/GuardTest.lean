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
# A guard in a contract region is part of its domain

A guard, a downcast taken as known or a bare assumed fact, in a clause, a loop invariant or a
binder's body: where it blocks, the region is not defined.  A checked clause then fails, a free one
assumes nothing, a strict binder is not defined and a loop head is violated.
Each case below is printed as Core and run on Core's interpreter, or its clauses and receipts are
printed.  A run's `DIFFER` is Dyn's engine, which ignores contracts (`docs/Dyn.md`, §5), against
Core's run, which checks them.
-/

namespace Strata.Dyn.GuardTest

open Strata.Dyn.ToyCore

/-- `g` requires `guard false; true` and `main` calls it, then asserts `last`: `main` fails at the
call, by `g`'s `requires` 0, whatever `last` is. -/
def toy (last : String) := s!"module toy \{
  func @toy.g() -> base.Int
    requires \{
      pre.0():
        %f.0 : base.Bool = const false
        %d.0 : base.Unit = core.assumeDowncast(%f.0)
        %t.0 : base.Bool = const true
        ret(%t.0)
    } \{
    entry.0():
      ret(0)
  }
  func @toy.main() -> base.Int \{
    entry.0():
      %u.1 : base.Int = base.callCode[[], base.Int](@toy.g)
      %b.0 : base.Bool = const {last}
      %a.0 : base.Unit = core.assertProperty(%b.0)
      ret(%u.1)
  }
}"

/--
info: program Core;

procedure |.toy.g| (out result : int)
spec {
  requires [|.toy.g!fault$.toy.g$@requires.0|]: false;
  } opaque cfg |.toy.g!.entry#0| {
  |.toy.g!.entry#0|: {
    result := 0;
    return;
  }
};
procedure |.toy.main| (out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(out |.u#1|);
    assert [|.toy.main!property.a#0|]: true;
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn returned 0, core failed fault DIFFER
-/
#guard_msgs in
#eval check (toy "true") [("main", #[])]

/--
info: program Core;

procedure |.toy.g| (out result : int)
spec {
  requires [|.toy.g!fault$.toy.g$@requires.0|]: false;
  } opaque cfg |.toy.g!.entry#0| {
  |.toy.g!.entry#0|: {
    result := 0;
    return;
  }
};
procedure |.toy.main| (out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(out |.u#1|);
    assert [|.toy.main!property.a#0|]: false;
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn failed property, core failed fault DIFFER
-/
#guard_msgs in
#eval check (toy "false") [("main", #[])]

/-- The free twin: a model whose `free ensures` is `guard false; false` assumes nothing, so the
assertion of `false` after its call fails. -/
def freeTwin := "module toy {
  extern func @toy.g() -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %f.0 : base.Bool = const false
        %d.0 : base.Unit = core.assumeDowncast(%f.0)
        ret(%f.0)
    }
  func @toy.main() -> base.Int {
    entry.0():
      %r.1 : base.Int = base.callCode[[], base.Int](@toy.g)
      %b.0 : base.Bool = const false
      %a.0 : base.Unit = core.assertProperty(%b.0)
      ret(%r.1)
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
procedure |.toy.g| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.g!specification@ensures.0|]: true;
  } ;
procedure |.toy.main| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.r#1| : int;
    call |.toy.g|(inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.r#1|);
    assume [|$__externalAssume_.toy.main!.r#1|]: true;
    assert [|.toy.main!property.a#0|]: false;
    result := |.r#1|;
    return;
  }
};

round trip: same text
main(): dyn other: does not prepare: Strata.Dyn.Exec.Fault.invalid "toy.g: an extern function does not run yet", core failed property DIFFER
-/
#guard_msgs in
#eval check freeTwin [("main", #[])]

/-- A binder `binder` over the integers whose body guards `i ≥ 0` and returns `value`, in `g`'s
`requires` (`clause`) or `free ensures`, which `main` calls. -/
def binder (binder clause value : String) := s!"module toy \{
  {if clause == "requires" then "func" else "extern func"} @toy.g() -> base.Int
    {clause} \{
      c.0({if clause == "requires" then "" else "%r.0 : base.Int"}):
        %q.0 : base.Bool = {binder} \{
            b.0(%i.0 : base.Int):
              %z.0 : base.Int = const 0
              %ok.0 : base.Bool = core.ge(%i.0, %z.0)
              %d.0 : base.Unit = core.assumeDowncast(%ok.0)
              %v.0 : base.Bool = {value}
              ret(%v.0)
          }
        ret(%q.0)
    }{if clause == "requires" then " {\n    entry.0():\n      ret(0)\n  }" else ""}
  func @toy.main() -> base.Int \{
    entry.0():
      %u.1 : base.Int = base.callCode[[], base.Int](@toy.g)
      ret(%u.1)
  }
}"

-- A strict binder owes its body's domain at every index: the `requires` fails at the call, with
-- `true` or `false` as the body's value.
/--
info: program Core;

procedure |.toy.g| (out result : int)
spec {
  requires [|.toy.g!fault$.toy.g$@requires.0|]: (forall |.i#0| : int :: int.ge(|.i#0|, 0)) && (forall |.i#0| : int :: true);
  } opaque cfg |.toy.g!.entry#0| {
  |.toy.g!.entry#0|: {
    result := 0;
    return;
  }
};
procedure |.toy.main| (out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(out |.u#1|);
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn returned 0, core failed fault DIFFER
program Core;

procedure |.toy.g| (out result : int)
spec {
  requires [|.toy.g!fault$.toy.g$@requires.0|]: (forall |.i#0| : int :: int.ge(|.i#0|, 0)) && (forall |.i#0| : int :: false);
  } opaque cfg |.toy.g!.entry#0| {
  |.toy.g!.entry#0|: {
    result := 0;
    return;
  }
};
procedure |.toy.main| (out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(out |.u#1|);
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn returned 0, core failed fault DIFFER
-/
#guard_msgs in
#eval do
  check (binder "core.forallInt" "requires" "const true") [("main", #[])]
  check (binder "core.forallInt" "requires" "const false") [("main", #[])]

-- A tolerant binder skips the indices where its body is not defined: with `i ≥ 0` as its value
-- it excludes nothing (`i ≥ 0 ==> i ≥ 0`, which Core's builders print `true`); with `false` it is
-- defined and false, so its clause excludes every reply.
/--
info: program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.g| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.g!specification@ensures.0|]: forall |.i#0| : int :: true;
  } ;
procedure |.toy.main| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.u#1|);
    assume [|$__externalAssume_.toy.main!.u#1|]: true;
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn other: does not prepare: Strata.Dyn.Exec.Fault.invalid "toy.g: an extern function does not run yet", core returned 0 DIFFER
program Core;

datatype $dyn.type.core.Cell {
  $dyn.ctor.core.refCell($dyn.field.core.refCell.addr : int)
};
datatype $dyn.type.core.List {
  $dyn.ctor.core.refList($dyn.field.core.refList.addr : int)
};
procedure |.toy.g| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
spec {
  free ensures [|.toy.g!specification@ensures.0|]: forall |.i#0| : int :: int.ge(|.i#0|, 0) ==> false;
  } ;
procedure |.toy.main| (inout $dyn.state.next : int, inout $dyn.state.Cell_value : Map $dyn.type.core.Cell int, inout $dyn.state.List_elems : Map $dyn.type.core.List (Sequence int), inout $dyn.state.List_marks : Map $dyn.type.core.List (Map smtString bool), inout $dyn.state.count : int, out result : int)
opaque cfg |.toy.main!.entry#0| {
  |.toy.main!.entry#0|: {
    var |.u#1| : int;
    call |.toy.g|(inout $dyn.state.next, inout $dyn.state.Cell_value, inout $dyn.state.List_elems, inout $dyn.state.List_marks, inout $dyn.state.count, out |.u#1|);
    assume [|$__externalAssume_.toy.main!.u#1|]: true;
    result := |.u#1|;
    return;
  }
};

round trip: same text
main(): dyn other: does not prepare: Strata.Dyn.Exec.Fault.invalid "toy.g: an extern function does not run yet", core blocked DIFFER
-/
#guard_msgs in
#eval do
  check (binder "core.forallIntFree" "free ensures" "core.ge(%i.0, %z.0)") [("main", #[])]
  check (binder "core.forallIntFree" "free ensures" "const false") [("main", #[])]

/-- A strict binder as a command of a body, guarding `i ≥ 0`: it asserts `∀ i, i ≥ 0` where it
stands, though its value is not used. -/
def commandBinder := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %q.0 : base.Bool = core.forallInt {
          b.0(%i.0 : base.Int):
            %z.0 : base.Int = const 0
            %ok.0 : base.Bool = core.ge(%i.0, %z.0)
            %d.0 : base.Unit = core.assumeDowncast(%ok.0)
            %t.0 : base.Bool = const true
            ret(%t.0)
        }
      ret(%x.0)
  }
}"

/--
info: program Core;

procedure |.toy.f| (|.x#0| : int, out result : int)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    assert [|.toy.f!fault.q#0|]: forall |.i#0| : int :: int.ge(|.i#0|, 0);
    var |.q#0| : bool := forall |.i#0| : int :: true;
    result := |.x#0|;
    return;
  }
};

round trip: same text
f(1): dyn other: Strata.Dyn.Exec.Fault.gap "core.forallInt: a logical formula does not execute", core failed fault DIFFER
-/
#guard_msgs in
#eval check commandBinder [("f", #[.int 1])]

/-- A source loop invariant `assumeFact(false); true`: the head's visit violates it. -/
def factHead := "module toy {
  func @toy.count(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %f.0 : base.Bool = const false
          %a.0 : base.Unit = core.assumeFact(%f.0)
          %t.0 : base.Bool = const true
          ret(%t.0)
      }
      %b.0 : base.Bool = core.eq(%n.0, 0)
      branch(%b.0) ^done.0() ^head.0()
    done.0():
      ret(%n.0)
  }
}"

/--
info: program Core;

procedure |.toy.count| (|.n#0| : int, out result : int)
opaque cfg |.toy.count!.entry#0| {
  |.toy.count!.entry#0|: {
    goto |.toy.count!.head#0|;
  }
  @[loopInvariant = ((false))] |.toy.count!.head#0|: {
    assert [|.toy.count!property.inv#0|]: false;
    branch (|.n#0| == 0) goto |.toy.count!.done#0| else goto |.toy.count!.head#0|;
  }
  |.toy.count!.done#0|: {
    result := |.n#0|;
    return;
  }
};

round trip: same text
count(0): dyn returned 0, core stopped at the invariant .toy.count!property.inv#0 @.toy.count ^.head#0
-/
#guard_msgs in
#eval check factHead [("count", #[.int 0])]

/-- The clauses of `text`'s procedures as Core prints them, then the table's receipts, each with
its justification, its statement's label and the line it came from. -/
def clauses (text : String) : IO Unit := do
  match ← read text with
  | .error e => IO.println e
  | .ok m => match toCore m with
    | .error e => IO.println e
    | .ok c =>
      for l in (toString c.program).splitOn "\n" do
        let t := l.trimAscii.toString
        if ["requires", "ensures", "free ensures"].any (t.startsWith ·) then IO.println t
      for st in c.statements do
        if let .receipt why := st.role then
          IO.println s!"receipt of {why.word} in {st.label}: {originText text st.origin}"

/-- `half` requires its parameter to be an integer, by a downcast with no test before it, and
above `0`: the downcast is part of the domain (the page's second example). -/
def half := "module toy {
  func @toy.half(%x.0 : core.Value) -> base.Int
    requires {
      pre.0():
        %b.0 : base.Bool = core.isInteger(%x.0)
        %d.0 : base.Unit = core.assumeDowncast(%b.0)
        %n.0 : base.Int = core.getInteger_value(%x.0)
        %ok.0 : base.Bool = core.gt(%n.0, 0)
        ret(%ok.0)
    } {
    entry.0(%x.0 : core.Value):
      ret(0)
  }
}"

/--

info: requires [|.toy.half!fault$.toy.half$@requires.0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(|.x#0|) && int.gt($dyn.type.core.Value..$dyn.field.core.integer.value!(|.x#0|), 0);
receipt of downcast in .toy.half!fault$.toy.half$@requires.0: %d.0 : base.Unit = core.assumeDowncast(%b.0)
-/
#guard_msgs in
#eval clauses half

/-- `half` with its downcast restating the assertion of the same condition just before it: the
assertion checks the class, and the cast's receipt stays, for what the class does not establish. -/
def halfRestated := half.replace "        %d.0 : base.Unit = core.assumeDowncast(%b.0)\n"
  ("        %a.0 : base.Unit = core.assertFault(%b.0)\n" ++
   "        %d.0 : base.Unit = core.assumeDowncast(%b.0)\n")

/--

info: requires [|.toy.half!fault$.toy.half$@requires.0|]: |.toy.half$requires.0$.pre#0$1$value|(|.x#0|, $dyn.type.core.Value..is$dyn.ctor.core.integer(|.x#0|));
receipt of downcast in .toy.half!fault$.toy.half$@requires.0: %d.0 : base.Unit = core.assumeDowncast(%b.0)
-/
#guard_msgs in
#eval clauses halfRestated

/-- A model whose `free ensures` downcasts its reply to read it, on the true arm of the reply's own
test when `tested` (the page's third example), the test decides the guard and the receipt stays;
without the test, the guard is the clause's condition. -/
def give (tested : Bool) := s!"module toy \{
  extern func @toy.give() -> core.Value
    free ensures \{
      post.0(%v.0 : core.Value):
{if tested then "        %b.0 : base.Bool = core.isInteger(%v.0)
        branch(%b.0) ^yes.0() ^no.0()
      yes.0():\n" else ""}        %c.0 : base.Bool = core.isInteger(%v.0)
        %d.0 : base.Unit = core.assumeDowncast(%c.0)
        %n.0 : base.Int = core.getInteger_value(%v.0)
        %ok.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ok.0){if tested then "
      no.0():
        %t.0 : base.Bool = const true
        ret(%t.0)" else ""}
    }
}"

/--

info: free ensures [|.toy.give!specification@ensures.0|]: if $dyn.type.core.Value..is$dyn.ctor.core.integer(result) then int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(result), 0) else true;
receipt of downcast in .toy.give!specification@ensures.0: %d.0 : base.Unit = core.assumeDowncast(%c.0)
free ensures [|.toy.give!specification@ensures.0|]: $dyn.type.core.Value..is$dyn.ctor.core.integer(result) ==> int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(result), 0);
receipt of downcast in .toy.give!specification@ensures.0: %d.0 : base.Unit = core.assumeDowncast(%c.0)
-/
#guard_msgs in
#eval do clauses (give true); clauses (give false)

/-- A checked `requires` that guards `v` an integer on one arm only, where `x ≥ 0`. -/
def oneArm := "module toy {
  func @toy.f(%x.0 : base.Int, %v.0 : core.Value) -> base.Int
    requires {
      pre.0():
        %c.0 : base.Bool = core.ge(%x.0, 0)
        branch(%c.0) ^yes.0() ^no.0()
      yes.0():
        %b.0 : base.Bool = core.isInteger(%v.0)
        %d.0 : base.Unit = core.assumeDowncast(%b.0)
        %n.0 : base.Int = core.getInteger_value(%v.0)
        %ok.0 : base.Bool = core.ge(%n.0, 0)
        ret(%ok.0)
      no.0():
        %t.0 : base.Bool = const true
        ret(%t.0)
    } {
    entry.0(%x.0 : base.Int, %v.0 : core.Value):
      ret(0)
  }
}"

/--

info: requires [|.toy.f!fault$.toy.f$@requires.0|]: (!(int.ge(|.x#0|, 0)) || $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|)) && (if int.ge(|.x#0|, 0) then int.ge($dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|), 0) else true);
receipt of downcast in .toy.f!fault$.toy.f$@requires.0: %d.0 : base.Unit = core.assumeDowncast(%b.0)
-/
#guard_msgs in
#eval clauses oneArm

/-- A checked `ensures` of value `true` whose guard is read in the state at the call: the clause, and
its assertion at the exit, are that the count was not negative. -/
def atCall := "module toy {
  func @toy.bump() -> base.Int
    ensures {
      post.0(%r.0 : base.Int):
        %cs.0 : base.Unit = core.callState
        %was.0 : base.Int = core.varGet_count
        %c.0 : base.Bool = core.ge(%was.0, 0)
        %d.0 : base.Unit = core.assumeDowncast(%c.0)
        %w.0 : base.Bool = core.atCall[base.Bool](%c.0)
        %t.0 : base.Bool = const true
        ret(%t.0)
    } {
    entry.0():
      %n.0 : base.Int = core.varGet_count
      %m.0 : base.Int = core.add(%n.0, 1)
      %s.0 : base.Unit = core.varSet_count(%m.0)
      ret(0)
  }
}"

/--
info: program Core;

procedure |.toy.bump| (inout $dyn.state.count : int, out result : int)
spec {
  ensures [|.toy.bump!property@ensures.0|]: int.ge(old $dyn.state.count, 0);
  } opaque cfg |.toy.bump!.entry#0| {
  |.toy.bump!.entry#0|: {
    $dyn.state.count := int.add($dyn.state.count, 1);
    result := 0;
    assert [|.toy.bump!property@ensures.0^.entry#0|]: int.ge(old $dyn.state.count, 0);
    return;
  }
};

round trip: same text
-/
#guard_msgs in
#eval check atCall

/-- A model's `free ensures` of one binder `outer` whose body is another, `inner`, which guards its
index not negative and returns `value`. -/
def nested (outer inner value : String) := s!"module toy \{
  extern func @toy.g() -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %q.0 : base.Bool = {outer} \{
            b.0(%i.0 : base.Int):
              %p.0 : base.Bool = {inner} \{
                  c.0(%j.0 : base.Int):
                    %z.0 : base.Int = const 0
                    %ok.0 : base.Bool = core.ge(%j.0, %z.0)
                    %d.0 : base.Unit = core.assumeDowncast(%ok.0)
                    %v.0 : base.Bool = const {value}
                    ret(%v.0)
                }
              ret(%p.0)
          }
        ret(%q.0)
    }
}"

-- A strict binder in a tolerant one is not defined at an outer index where its body is not, so the
-- tolerant one skips that index; a tolerant binder in a strict one gives it a defined value.
/--

info: free ensures [|.toy.g!specification@ensures.0|]: forall |.i#0| : int :: (forall |.j#0| : int :: int.ge(|.j#0|, 0)) ==> (forall |.j#0| : int :: true);
receipt of downcast in .toy.g!specification@ensures.0: %d.0 : base.Unit = core.assumeDowncast(%ok.0)
free ensures [|.toy.g!specification@ensures.0|]: forall |.i#0| : int :: forall |.j#0| : int :: int.ge(|.j#0|, 0) ==> false;
receipt of downcast in .toy.g!specification@ensures.0: %d.0 : base.Unit = core.assumeDowncast(%ok.0)
-/
#guard_msgs in
#eval do
  clauses (nested "core.forallIntFree" "core.forallInt" "true")
  clauses (nested "core.forallInt" "core.forallIntFree" "false")

/-- A checked `requires` whose arm on `v` an integer reads `v`'s number twice, so the rest is a
helper read from no path: its second downcast is not decided there, so the domain calls the
helper's fault function, which the arm's test implies. -/
def behindCut := "module toy {
  func @toy.f(%v.0 : core.Value) -> base.Int
    requires {
      pre.0():
        %b.0 : base.Bool = core.isInteger(%v.0)
        branch(%b.0) ^yes.0() ^no.0()
      yes.0():
        %c.0 : base.Bool = core.isInteger(%v.0)
        %d.0 : base.Unit = core.assumeDowncast(%c.0)
        %n.0 : base.Int = core.getInteger_value(%v.0)
        %m.0 : base.Int = core.add(%n.0, %n.0)
        %c.1 : base.Bool = core.isInteger(%v.0)
        %e.0 : base.Unit = core.assumeDowncast(%c.1)
        %k.0 : base.Int = core.getInteger_value(%v.0)
        %ok.0 : base.Bool = core.ge(%m.0, %k.0)
        ret(%ok.0)
      no.0():
        %t.0 : base.Bool = const true
        ret(%t.0)
    } {
    entry.0(%v.0 : core.Value):
      ret(0)
  }
}"

/--

info: requires [|.toy.f!fault$.toy.f$@requires.0|]: (!($dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|)) || |.toy.f$requires.0$.yes#0$3$fault|(|.v#0|, $dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|))) && (if $dyn.type.core.Value..is$dyn.ctor.core.integer(|.v#0|) then |.toy.f$requires.0$.yes#0$3$value|(|.v#0|, $dyn.type.core.Value..$dyn.field.core.integer.value!(|.v#0|)) else true);
receipt of downcast in .toy.f!fault$.toy.f$@requires.0: %d.0 : base.Unit = core.assumeDowncast(%c.0)
receipt of downcast in .toy.f!fault$.toy.f$@requires.0: %e.0 : base.Unit = core.assumeDowncast(%c.1)
-/
#guard_msgs in
#eval clauses behindCut

/-- A binder whose trigger is `j ≥ 0` and a tolerant binder guarding `false`: a trigger and what is
inside it take their assumptions as known, so that binder is `∀ k, false`. -/
def inTrigger := "module toy {
  extern func @toy.g() -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %q.0 : base.Bool = core.forallIntTrigger[base.Bool] {
            b.0(%i.0 : base.Int):
              %t.0 : base.Bool = const true
              ret(%t.0)
          } {
            t.0(%j.0 : base.Int):
              %z.0 : base.Int = const 0
              %p.0 : base.Bool = core.ge(%j.0, %z.0)
              %all.0 : base.Bool = core.forallIntFree {
                  k.0(%k.0 : base.Int):
                    %f.0 : base.Bool = const false
                    %d.0 : base.Unit = core.assumeDowncast(%f.0)
                    ret(%f.0)
                }
              %both.0 : base.Bool = core.boolAnd(%p.0, %all.0)
              ret(%both.0)
          }
        ret(%q.0)
    }
}"

/--

info: free ensures [|.toy.g!specification@ensures.0|]: forall |.i#0| : int ::  { int.ge(|.i#0|, 0) && (forall |.k#0| : int :: false) }
-/
#guard_msgs in
#eval clauses inTrigger

end Strata.Dyn.GuardTest
