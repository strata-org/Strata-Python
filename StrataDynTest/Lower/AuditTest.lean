/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore

set_option autoImplicit false

/-!
# The statements table, against the program it describes

A toy calling a model with a precondition and a free postcondition is converted, and its table
checked against its program (`Lower.Audit.check`): as converted, they agree.  A table with a
row's label changed, its role turned from an assertion into an assumption, a row twice, a row
gone, a clause's row gone or made a marker disagrees, and so does a program whose precondition
is made free, or whose marker assumes `false`, against the table it came with or with the
markers' rows ordinary assumptions: each by its mismatch.  So does a table with a row of a role
the conversion gives no row of its place, though the program does not count it: the free
postcondition's assumed as a downcast's, an extra receipt as a command, an extra invariant
assumed.

Then the premises (`Lower.Audit.checkPremises`): each kind the threading of the heap states is
printed with what discharges it.  A gap's assumption after its own check passes, and fails with
the check gone; an assumption on the lowering's word named after a kind of the registry passes,
and one named after no kind fails, as does one named after a kind of the specification's, one
whose kind is part of a segment and one with a second number.  A table whose word for a command
is not its label's fails both checks.
-/

namespace Strata.Dyn.AuditTest

open Strata.Dyn.ToyCore

/-- `main` calls the model `half` at an even `n`, `odd` at `3`, against its precondition. -/
private meta def modelCalls := "module toy {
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
  func @toy.odd() -> base.Int {
    entry.0():
      %t.0 : base.Int = const 3
      %h.1 : base.Int = base.callCode[[base.Int], base.Int](@toy.half, %t.0)
      ret(%h.1)
  }
  func @toy.main(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %r.1 : base.Int = core.mod(%n.0, 2)
      %even.0 : base.Bool = core.eq(%r.1, 0)
      branch(%even.0) ^call.0() ^skip.0()
    call.0():
      %h.2 : base.Int = base.callCode[[base.Int], base.Int](@toy.half, %n.0)
      %nn.0 : base.Bool = core.ge(%h.2, 0)
      %a.0 : base.Unit = core.assertProperty(%nn.0)
      ret(%h.2)
    skip.0():
      ret(0)
  }
}"

/-- `program` with each procedure changed by `f`. -/
private meta def procs (f : _root_.Core.Procedure → _root_.Core.Procedure) (program : _root_.Core.Program) :
    _root_.Core.Program :=
  let decl : _root_.Core.Decl → _root_.Core.Decl := fun
    | .proc p md => .proc (f p) md
    | d => d
  { program with decls := program.decls.map decl }

/-- `p` with each precondition free. -/
private meta def freePreconditions (p : _root_.Core.Procedure) : _root_.Core.Procedure :=
  let free : String × _root_.Core.Procedure.Check → String × _root_.Core.Procedure.Check :=
    fun (l, ch) => (l, { ch with attr := .Free })
  { p with spec := { p.spec with preconditions := p.spec.preconditions.map free } }

/-- `p` with each marker of its body assuming `false`. -/
private meta def falseMarkers (p : _root_.Core.Procedure) : _root_.Core.Procedure :=
  let cmd : _root_.Core.Command → _root_.Core.Command := fun
    | .cmd (.assume l e md) =>
      if l.startsWith _root_.Core.externalAssumePrefix then .cmd (.assume l (.boolConst e.metadata false) md)
      else .cmd (.assume l e md)
    | c => c
  match p.body with
  | .cfg g o =>
    let block := fun (l, b) => (l, { b with cmds := b.cmds.map cmd })
    { p with body := .cfg { g with blocks := g.blocks.map block } o }
  | _ => p

/-- info: as converted: ok
a label changed: missing assertion .toy.main .toy.main!property.a#0x
an assertion's row an assumption's: the statements table gives the command .toy.main!property.a#0 of .toy.main the word downcast, which its label is not written for
a row twice: missing assertion .toy.main .toy.main!property.a#0
a row gone: extra assertion .toy.main .toy.main!property.a#0
a clause's row gone: extra precondition .toy.half .toy.half!property$.toy.half$@requires.0: n is even
a clause's row a marker: role precondition .toy.half .toy.half!property$.toy.half$@requires.0: n is even
a precondition made free: missing precondition .toy.half .toy.half!property$.toy.half$@requires.0: n is even
a marker assuming false: marker condition .toy.odd $__externalAssume_.toy.odd!.h#1
a marker assuming false, its rows assumptions: marker condition .toy.odd $__externalAssume_.toy.odd!.h#1
markers' rows assumptions: the statements table gives the command $__externalAssume_.toy.odd!.h#1 of .toy.odd the word specification, which its label is not written for
a free postcondition's row a downcast's: role postcondition .toy.half .toy.half!specification@ensures.0: the half doubles back
a receipt as a command: role command .toy.main .toy.main!property.a#0
an invariant's row assumed: role invariant of the source .toy.main .toy.main!property.a#0
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read modelCalls | throw (IO.userError "unread")
  let c ← IO.ofExcept (toCore m)
  let text (r : Except Lower.Audit.Mismatch Unit) : String := match r with
    | .ok () => "ok"
    | .error (.missing p k l) => s!"missing {k.word} {p} {l}"
    | .error (.extra p k l) => s!"extra {k.word} {p} {l}"
    | .error (.role p c l) => s!"role {c.word} {p} {l}"
    | .error (.markerCondition p l) => s!"marker condition {p} {l}"
    | .error e => toString e
  let sts := c.statements.map fun st => { st with origin := () }
  let check (sts : Array (Convert.Statement Unit)) (program := c.program) :=
    text (Lower.Audit.check program sts)
  IO.println s!"as converted: {check sts}"
  let assertion (st : Convert.Statement Unit) : Bool := match st.place, st.role with
    | .command, .asserts _ => true
    | _, _ => false
  let some i := sts.findIdx? assertion | throw (IO.userError "no assertion")
  let some row := sts[i]? | throw (IO.userError "no assertion")
  IO.println s!"a label changed: {check (sts.modify i fun st => { st with label := st.label ++ "x" })}"
  IO.println s!"an assertion's row an assumption's: \
    {check (sts.modify i fun st => { st with role := .assumes .downcast })}"
  IO.println s!"a row twice: {check (sts.push row)}"
  IO.println s!"a row gone: {check (sts.eraseIdx! i)}"
  let some j := sts.findIdx? (·.place == .precondition) | throw (IO.userError "no precondition")
  IO.println s!"a clause's row gone: {check (sts.eraseIdx! j)}"
  IO.println s!"a clause's row a marker: {check (sts.modify j fun st => { st with role := .marks })}"
  IO.println s!"a precondition made free: {check sts (procs freePreconditions c.program)}"
  IO.println s!"a marker assuming false: {check sts (procs falseMarkers c.program)}"
  -- A marker's label reserves it for a marker, whatever row the table gives it: one assuming
  -- false is refused with its rows ordinary assumptions too, and one assuming true with such
  -- rows is refused for them, since its label is written for no justification.
  let assumptions := sts.map fun st =>
    if st.role == .marks then { st with role := .assumes .specification } else st
  IO.println s!"a marker assuming false, its rows assumptions: \
    {check assumptions (procs falseMarkers c.program)}"
  IO.println s!"markers' rows assumptions: {check assumptions}"
  let some e := sts.findIdx? (·.place == .postcondition) | throw (IO.userError "no postcondition")
  IO.println s!"a free postcondition's row a downcast's: \
    {check (sts.modify e fun st => { st with role := .assumes .downcast })}"
  IO.println s!"a receipt as a command: {check (sts.push { row with role := .receipt .downcast })}"
  IO.println s!"an invariant's row assumed: \
    {check (sts.push { row with place := .invariant .source, role := .assumes .fact })}"

/-! ## The premises -/

/--
info: lowering.start: at an entry, the counter is not negative and each reference a parameter holds is allocated under it; owed: a proof that the Core image of a typed start, and of every frame a call builds, satisfies the threading's invariant
specification.reply: after a call of a function without a body, the counter did not go down and each reference the result holds is allocated under it; owed: a proof that the Core image of any reply such that a reply changes only the object store, keeps every older object and returns fresh plain data, and an error reply is an exception has the counter grown and the result's objects allocated; root: for an SDK model, the SDK's replies are such replies, and the model's contract and declared frame are true of the SDK; for a summary of a built-in, the built-in summary's contract is true of the built-in; for an extern the lowering generates, nothing upstream: the law is a premise of the lowering's own, of comprehensions, owed
specification.frozen: after a call of a function without a body, every object allocated before it keeps each frozen field; owed: the choice of whoever writes the policy to freeze only fields that no extern writes at an object that the extern did not make; root: for an SDK model, the policy freezes no field that the SDK writes at an object it did not make; for a summary of a built-in, the policy freezes no field that the built-in writes at an object it did not make; for an extern the lowering generates, nothing upstream: the law is a premise of the lowering's own, of comprehensions, owed
specification.frame: after a call of a function without a body, every object allocated before it keeps each field its declared frame leaves alone, and so does each global where the frame's tests hold; upstream: for an SDK model, the SDK model's declared frame is true of the SDK; for a summary of a built-in, the built-in summary's contract is true of the built-in; for an extern the lowering generates, nothing upstream: the law is a premise of the lowering's own, of comprehensions, owed
lowering.havoc: after `core.havocState`, the counter did not go down and every object allocated before keeps each frozen field; owed: a proof that the counter never decreases along a typed run's image, and that no step of it writes a frozen field of an object allocated before
lowering.call: after a call of a function with a body, the counter did not go down; owed: a proof that the threading keeps the counter monotone across a call of a function with a body
specification.kept: after a call of a function with a body whose writes frame is written empty, every object allocated before it keeps every field, and each global that is not frozen is kept, as each exit of the callee asserts; owed: a proof that a checked clause assumed at a call, such as a checked ensures clause of a function with a body, is justified by the callee's exit assertions
lowering.keptFrozen: after a call of a function with a body and no frame that may raise the counter and whose exits check the frozen fields, every object allocated before it keeps each frozen field; owed: a proof that what a body's exits assert of the frozen fields, checked in its own procedure, holds of the state after each call of it
-/
#guard_msgs in
#eval Lower.Premise.threading.forM fun p => IO.println p.text

/-- `f` checks that `n` is even as a gap does and then assumes it, and assumes it again under the
name `named`, on the lowering's word. -/
private meta def lowered (named : String) := "module toy {
  func @toy.f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %r.0 : base.Int = core.mod(%n.0, 2)
      %even.0 : base.Bool = core.eq(%r.0, 0)
      %even.1 : base.Unit = core.assertUnmodelled(%even.0)
      %even.2 : base.Unit = core.assumeLowering(%even.0)
      %" ++ named ++ " : base.Unit = core.assumeLowering(%even.0)
      ret(%n.0)
  }
}"

/-- `p` without the assertions of its body. -/
private meta def noAssertions (p : _root_.Core.Procedure) : _root_.Core.Procedure :=
  match p.body with
  | .cfg g o =>
    let block := fun (l, b) => (l, { b with cmds := b.cmds.filter fun
      | .cmd (.assert ..) => false
      | _ => true })
    { p with body := .cfg { g with blocks := g.blocks.map block } o }
  | _ => p

/-- The premise check's verdict, as text. -/
private meta def verdict (r : Except Lower.Audit.Unbacked Unit) : String := match r with
  | .ok () => "ok"
  | .error e => toString e

/-- `lowered named`, converted. -/
private meta def converted (named : String) : IO (Converted Info) := do
  let .ok m ← read (lowered named) | throw (IO.userError "unread")
  IO.ofExcept (toCore m)

/--
info: a gap, a call's premise: ok
the gap's check gone: the assumption .toy.f!lowering.even#2 of .toy.f rests on the lowering's word, follows no check of its own and names no premise
a gap, an entry's premise: ok
a gap, no premise: the assumption .toy.f!lowering.counter#0 of .toy.f rests on the lowering's word, follows no check of its own and names no premise
a gap, a premise of the specification's: the assumption .toy.f!lowering.next.reply#0 of .toy.f rests on the lowering's word, follows no check of its own and names no premise
-/
#guard_msgs in
#eval show IO Unit from do
  let c ← converted "next.call.0"
  IO.println s!"a gap, a call's premise: {verdict (Lower.Audit.checkPremises c.program c.statements)}"
  let unchecked := c.statements.filter fun st => !(st.place == .command && st.role matches .asserts _)
  IO.println s!"the gap's check gone: \
    {verdict (Lower.Audit.checkPremises (procs noAssertions c.program) unchecked)}"
  for (name, named) in [("an entry's premise", "allocated.start.0"), ("no premise", "counter.0"),
      ("a premise of the specification's", "next.reply.0")] do
    let c ← converted named
    IO.println s!"a gap, {name}: {verdict (Lower.Audit.checkPremises c.program c.statements)}"

/-- `lowered` with its value `%plain.0` named `named`, a name the reader cannot spell, converted. -/
private meta def renamed (named : Name) : IO (Converted Info) := do
  let .ok m ← read (lowered "plain.0") | throw (IO.userError "unread")
  let some fn := m.raw.funcs[0]? | throw (IO.userError "no function")
  let names := fn.names.map fun n => if n == .num (nm ["plain"]) 0 then named else n
  let m ← IO.ofExcept <| ({ m.raw with funcs := #[{ fn with names }] } :
    Module.Raw LowerTest.CoreToy.env Info).check.mapError fun _ => "not well formed"
  IO.ofExcept (toCore m)

-- A label names a premise by the segments of its value's name: one segment that holds the kind
-- after a `.`, and a name with a second number after the kind, name none; the kind below a
-- subject does, whatever the subject, one the label escapes too (`a%b`, `a|b`), and one whose
-- name escapes a `.` in it as well (`a.b%c`).  And the table's word for a command must be its label's:
-- the call's premise listed as the specification's is refused by both checks.
/--
info: one segment holding .start: the assumption .toy.f!lowering.alien'.start#0 of .toy.f rests on the lowering's word, follows no check of its own and names no premise
a second number: the assumption .toy.f!lowering.alien.call#0#7 of .toy.f rests on the lowering's word, follows no check of its own and names no premise
the kind start below alien: ok
the kind call below a%b: ok
the kind call below a|b: ok
the kind call below a.b%c: ok
the call's premise listed as the specification's: the table: the statements table gives the command .toy.f!lowering.next.call#0 of .toy.f the word specification, which its label is not written for; the premises: the statements table gives the command .toy.f!lowering.next.call#0 of .toy.f the word specification, which its label is not written for
-/
#guard_msgs in
#eval show IO Unit from do
  let premises (c : Converted Info) := verdict (Lower.Audit.checkPremises c.program c.statements)
  IO.println s!"one segment holding .start: {premises (← renamed (.num (.str .base "alien.start") 0))}"
  IO.println s!"a second number: {premises (← converted "alien.call.0.7")}"
  IO.println s!"the kind start below alien: {premises (← converted "alien.start.0")}"
  for subject in ["a%b", "a|b", "a.b%c"] do
    let c ← renamed (.num (.str (.str .base subject) "call") 0)
    IO.println s!"the kind call below {subject}: {premises c}"
  let c ← converted "next.call.0"
  let listed := c.statements.map fun st =>
    if st.label == ".toy.f!lowering.next.call#0" then { st with role := .assumes .specification }
    else st
  let table := match Lower.Audit.check c.program listed with
    | .ok () => "ok"
    | .error e => toString e
  IO.println s!"the call's premise listed as the specification's: the table: {table}; \
    the premises: {verdict (Lower.Audit.checkPremises c.program listed)}"

-- The label's site is read with its escapes undone once: `a%b` is written `a%25b`.  The twins: a
-- bare `%`, and a character escaped that the label writes as it is, name none.
#guard (Lower.Audit.kindOf? ".toy.f!lowering.a%25b.call#0").map (·.2) == some "call"
#guard (Lower.Audit.kindOf? ".toy.f!lowering.a%b.call#0").isNone
#guard (Lower.Audit.kindOf? ".toy.f!lowering.%61.call#0").isNone
#guard (Lower.Audit.kindOf? ".toy.f!lowering.a.call#0").map (·.2) == some "call"

end Strata.Dyn.AuditTest
