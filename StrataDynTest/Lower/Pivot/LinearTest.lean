/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Pivot.Families
meta import StrataDynTest.Lower.Pivot.Families
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The conversion is linear in its input and its output

Each family of `Families.lean` is converted at a size `n` and at `4n`.  The conversion must accept
both.  From `n` to `4n`, the heartbeats of `Lower.emitWith` must grow less than 6 times, where
linear work grows about 4 times and quadratic work 16.  So must Core's bytes beyond the family's
module at `n = 0`, so that the work is not paid for by a larger program.

Three gates are different:

* `sharedJoin`'s helper takes every value its join reads, so Core grows with the join, linearly.
  Its heartbeats per byte must also grow less than 1.5 times.
* `nested` is gated at a fixed depth of binders, its innermost body's reads growing.  A value read
  `d` binders deep is listed at every binder, a bound stated with the linearity claim.
* `elided`'s joins each take every value a later block reads, so Core grows with the helpers'
  parameters at each call, the bound the linearity claim states.  Its bytes per byte of the
  module and of the parameters, declared or passed to a helper, must grow less than 1.5 times,
  and so its heartbeats per byte of Core.

Heartbeats count small allocations, so they do not depend on the machine or its load, and the
gates hold in a build.  They do not see an array copied.

Then two checks of the program itself:

* **The diamonds mean the same on both sides.**  Dyn's engine and Core's interpreter agree on
  them, and on the write barriers.
* **No expression is copied** (branching diamonds at 8).
  * A non-constant argument of a helper is passed at most once to each projection of that
    helper, in any one function's body or clause.
  * A clause's check applies one value function, which applies its fault function itself.
  * Each join's comparison is stated once.
-/

namespace Strata.Dyn.LinearTest

open Strata.Dyn.ToyCore Strata.Dyn.LowerTest Strata.Dyn.Families

/-- The costs of `f` at `0` and at `n` and `4n`. -/
def costs (f : Nat → String) (n : Nat) : IO (Cost × Cost × Cost) :=
  return (← cost (f 0), ← cost (f n), ← cost (f (4 * n)))

/-- Whether `f` converts at `n` and `4n`, and Core's bytes beyond `f 0`'s and the conversion's
heartbeats grow less than 6 times from `n` to `4n`: its line, and whether it passes. -/
def linear (what : String) (f : Nat → String) (n : Nat) : IO (String × Bool) := do
  let (c₀, c, c') ← costs f n
  let b := c.bytes - c₀.bytes; let b' := c'.bytes - c₀.bytes
  if b' ≥ 6 * max b 1 then
    return (s!"{what}: Core grows from {b} to {b'} bytes from {n} to {4 * n}", false)
  if c'.beats ≥ 6 * max c.beats 1 then
    return (s!"{what}: the conversion grows from {c.beats} to {c'.beats} heartbeats from {n} to {4 * n}", false)
  return (s!"{what}: linear from {n} to {4 * n}", true)

/-- Whether `f` converts at `n` and `4n`, Core's bytes beyond `f 0`'s grow less than 6 times from
`n` to `4n` (`perArg`: per byte of the module and of the parameters, declared or passed, less
than 1.5 times), and its heartbeats per byte of Core less than 1.5 times: its line, and whether it passes. -/
def perByte (what : String) (f : Nat → String) (n : Nat) (perArg : Bool := false) :
    IO (String × Bool) := do
  let (c₀, c, c') ← costs f n
  let b := c.bytes - c₀.bytes; let b' := c'.bytes - c₀.bytes
  let u := (f n).length + c.params; let u' := (f (4 * n)).length + c'.params
  if perArg && 2 * b' * u ≥ 3 * b * u' then
    return (s!"{what}: Core grows from {b} to {b'} bytes from {n} to {4 * n}, the module and the \
      parameters from {u} to {u'}", false)
  if !perArg && b' ≥ 6 * max b 1 then
    return (s!"{what}: Core grows from {b} to {b'} bytes from {n} to {4 * n}", false)
  if 2 * c'.beats * c.bytes ≥ 3 * c.beats * c'.bytes then
    return (s!"{what}: from {n} to {4 * n} the heartbeats grow from {c.beats} to {c'.beats} \
      and Core from {c.bytes} to {c'.bytes} bytes", false)
  return (s!"{what}: heartbeats per byte bounded from {n} to {4 * n}", true)

/--
info: diamonds: linear from 16 to 64
branching diamonds: linear from 16 to 64
a chain of joins: linear from 25 to 100
a long block: linear from 1000 to 4000
a binder's captures: linear from 16 to 64
transit captures: linear from 25 to 100
transit captures, each hop binding: linear from 25 to 100
a conjunction of parameters: linear from 100 to 400
guards decided by their path: linear from 100 to 400
binders three deep: linear from 25 to 100
repeated uses: linear from 16 to 64
write barriers: linear from 16 to 64
a shared wide join: heartbeats per byte bounded from 25 to 100
a chain of elided diamonds: heartbeats per byte bounded from 25 to 100
-/
#guard_msgs in
#eval show IO Unit from do
  let gates ← [linear "diamonds" (diamonds false) 16,
    linear "branching diamonds" (diamonds true) 16,
    linear "a chain of joins" joinChain 25,
    linear "a long block" longBlock 1000,
    linear "a binder's captures" captures 16,
    linear "transit captures" (fun n => transit n n) 25,
    linear "transit captures, each hop binding" (fun n => transitBinding n n) 25,
    linear "a conjunction of parameters" conjunction 100,
    linear "guards decided by their path" guards 100,
    linear "binders three deep" (nested 3) 25,
    linear "repeated uses" repeated 16,
    linear "write barriers" (fun n => barriers (n + 1)) 16,
    perByte "a shared wide join" sharedJoin 25,
    perByte "a chain of elided diamonds" (fun n => elided n n) 25 (perArg := true)].mapM id
  for (line, _) in gates do IO.println line
  let failed := gates.filter (!·.2)
  unless failed.isEmpty do throw (.userError s!"{failed.length} families are not linear")

/-! ## What the families mean, on both sides -/

/--
info: main($dyn.ctor.core.integer(3), 0): dyn returned 0, core returned 0
main($dyn.ctor.core.exceptional, 0): dyn returned 0, core returned 0
main($dyn.ctor.core.integer(3), 0): dyn returned 0, core returned 0
main($dyn.ctor.core.exceptional, 0): dyn returned 0, core returned 0
f(5): dyn returned 5, core returned 5
f(int.neg(2)): dyn returned -2, core returned -2
-/
#guard_msgs in
#eval show IO Unit from do
  for text in [diamonds false 4, diamonds true 4, barriers 3] do
    let .ok m ← read text | throw (.userError "does not read")
    let .ok c := toCore m | throw (.userError "refused")
    let runs : List (String × Array Input) :=
      if text == barriers 3 then [("f", #[.int 5]), ("f", #[.int (-2)])]
      else [("main", #[.value (.integer 3), .int 0]), ("main", #[.value .exceptional, .int 0])]
    for (f, inputs) in runs do runBoth m c f inputs

/-! ## No expression is copied -/

/-- Whether an expression is a variable or a literal. -/
meta def atomic : Core.Expression.Expr → Bool
  | .fvar .. | .bvar .. | .const .. => true
  | .op _ _ _ => true
  | _ => false

/-- How many times `pattern` occurs in `s`. -/
meta def occurrences (s pattern : String) : Nat := (s.splitOn pattern).length - 1

/--
info: branching diamonds at 8: no argument passed twice to one projection
branching diamonds at 8: its one clause's check applies one value function
branching diamonds at 8: each join's comparison stated once
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read (diamonds true 8) | throw (.userError "does not read")
  let .ok c := toCore m | throw (.userError "refused")
  let (helpers, bodies, clauses) := placed c.program
  let mut copied : Array String := #[]
  for (place, e) in bodies ++ clauses do
    let calls := (helperCalls helpers e).flatMap fun (b, p, args) =>
      (args.filter (!atomic ·)).map fun a => s!"{b} {p} {Std.format a}"
    for key in calls.eraseDups do
      let k := (calls.filter (· == key)).length
      if k > 1 then copied := copied.push s!"{place}: {k} times {key}"
  -- The fixture states one clause; its check is the application of one value function.
  let valueCheck := match clauses with
    | [(_, e)] => match spine e with
      | (.op _ o _, _) => helpers.contains o.name && (helperParts o.name).2 == "value"
      | _ => false
    | _ => false
  let text := toString c.program
  let restated := (List.range 8).filter fun k =>
    occurrences text s!"int.lt(int.add(|.j#{k}|, |.t#{k}|), int.add(|.j#{k}|, |.s#{k}|))" != 1
  let lines := [
    if copied.isEmpty then "no argument passed twice to one projection"
    else s!"{copied.size} arguments passed twice to one projection, as {copied.toList.take 1}",
    if valueCheck then "its one clause's check applies one value function"
    else s!"its {clauses.length} clauses are not one check applying one value function",
    if restated.isEmpty then "each join's comparison stated once"
    else s!"the comparisons of {restated.length} of 8 joins stated more than once"]
  for l in lines do IO.println s!"branching diamonds at 8: {l}"
  unless copied.isEmpty && valueCheck && restated.isEmpty do
    throw (.userError "an expression is copied")

/-- A `requires` clause whose cut at `pre`'s second instruction and whose join, named `pre%1`, are
each a helper. -/
def namedLikeCut := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires {
      pre():
        %v.0 : base.Int = core.add(%x.0, %x.0)
        %u.0 : base.Int = core.add(%v.0, %v.0)
        %c.0 : base.Bool = core.lt(%x.0, 0)
        branch(%c.0) ^a.0() ^b.0()
      a.0():
        jump ^|pre%1|()
      b.0():
        jump ^|pre%1|()
      |pre%1|():
        %g.0 : base.Bool = core.gt(%u.0, %x.0)
        ret(%g.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- info: a block named like a cut: converts -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read namedLikeCut | throw (.userError "does not read")
  IO.println s!"a block named like a cut: {if (toCore m).isOk then "converts" else "refused"}"

/-- A `requires` clause of `n` divisions in a chain, each by the one before: `y₀ = x + 1`,
`yₖ₊₁ = 7 / yₖ`, and `yₙ = x`. -/
def divisions (n : Nat) : String :=
  let step (k : Nat) := s!"
        %y.{k + 1} : base.Int = core.div(7, %y.{k})"
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %y.0 : base.Int = core.add(%x.0, 1){String.join ((List.range n).map step)}
        %e.0 : base.Bool = core.eq(%y.{n}, %x.0)
        ret(%e.0)
    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- info: divisions: the program at 8 is at most twice and a half the program at 4 -/
#guard_msgs in
#eval show IO Unit from do
  let size (n : Nat) : IO Nat := do
    let .ok m ← read (divisions n) | throw (.userError "does not read")
    let .ok c := toCore m | throw (.userError "refused")
    return (toString c.program).length
  let (a, b) := (← size 4, ← size 8)
  IO.println s!"divisions: the program at 8 is {if 2 * b ≤ 5 * a then "at most" else "more than"} twice and a half the program at 4"

/-- A function offered as definable whose arms join at `j`, which asserts `x ≥ 0` of the `kind`:
the join is a helper, declared, like the definition, without a precondition. -/
def joinedDefinition (kind : String := "Fault") := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %c.0 : base.Bool = core.lt(%x.0, 5)
      branch(%c.0) ^a.0() ^b.0()
    a.0():
      jump ^j.0()
    b.0():
      jump ^j.0()
    j.0():
      %z.0 : base.Int = const 0
      %p.0 : base.Bool = core.ge(%x.0, %z.0)
      %t.0 : base.Unit = core.assert{kind}(%p.0)
      %y.0 : base.Int = core.add(%x.0, 1)
      ret(%y.0)
  }
}"

/-- A `requires` clause one of whose arms fails before the join both enter, which downcasts; if
`bothDead`, the other fails there too. -/
def deadFirstArm (bothDead : Bool := false) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %c.0 : base.Bool = core.lt(%x.0, 1)
        branch(%c.0) ^dead.0() ^live.0()
      dead.0():
        %f.0 : base.Bool = const false
        %a.0 : base.Unit = core.assertFault(%f.0)
        jump ^j.0()
      live.0():
{if bothDead then "        %g.0 : base.Bool = const false
        %h.0 : base.Unit = core.assertFault(%g.0)\n" else ""}        jump ^j.0()
      j.0():
        %b.0 : base.Bool = core.lt(%x.0, 10)
        %d.0 : base.Unit = core.assumeDowncast(%b.0)
        ret(%b.0)
    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- info: a definition's join: the table lists each precondition: true
a definition's unmodelled join: a function declares a precondition: false; its helper owes [unmodelled]
a dead first arm: downcast receipts 1
both arms dead: downcast receipts 0 -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read (joinedDefinition) | throw (.userError "does not read")
  let .ok c := toCore m (definable := offered ["f"]) | throw (.userError "refused")
  IO.println s!"a definition's join: the table lists each precondition: {tableStatements c == programStatements c.program}"
  let .ok m ← read (joinedDefinition "Unmodelled") | throw (.userError "does not read")
  let .ok c := toCore m (definable := offered ["f"]) | throw (.userError "refused")
  let pre := c.program.decls.any fun | .func f _ => !f.preconditions.isEmpty | _ => false
  -- The helper's owed part, by kind, is a projection its uses assert: `f$.j#0$unmodelled`.
  let owed := c.program.decls.filterMap fun
    | .func f _ => match f.name.name.splitOn "$" with
      | [_, _, kind] => if kind == "value" then none else some kind
      | _ => none
    | _ => none
  IO.println s!"a definition's unmodelled join: a function declares a precondition: {pre}; its helper owes {owed}"
  for (bothDead, what) in [(false, "a dead first arm"), (true, "both arms dead")] do
    let .ok m ← read (deadFirstArm bothDead) | throw (.userError "does not read")
    let .ok c := toCore m | throw (.userError "refused")
    IO.println s!"{what}: downcast receipts {(c.statements.filter (·.role == .receipt .downcast)).size}"

/-- A `requires` clause whose arm on `p` asserts `p` unmodelled behind a cut (`z` reads `y` twice)
or a join: decided by the branch the helper's call is under, though the helper reads from no path. -/
def underTest (join : Bool) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %p.0 : base.Bool = core.lt(%x.0, 0)
        branch(%p.0) ^yes.0() ^no.0()
      yes.0():
{if join then "        %c.0 : base.Bool = core.lt(%x.0, -5)
        branch(%c.0) ^a.0() ^b.0()
      a.0():
        jump ^j.0()
      b.0():
        jump ^j.0()
      j.0():
" else "        %y.0 : base.Int = core.add(%x.0, 1)
        %z.0 : base.Int = core.add(%y.0, %y.0)
"}        %u.0 : base.Unit = core.assertUnmodelled(%p.0)
        %t.0 : base.Bool = const true
        ret(%t.0)
      no.0():
        %f.0 : base.Bool = const true
        ret(%f.0)
    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- A diamond on `x < 2` meeting at `j`, which asserts `p` unmodelled and goes on with `rest`, at
the indentation `pad`. -/
def joinAsserting (pad rest : String) : String := s!"{pad}  %c.0 : base.Bool = core.lt(%x.0, 2)
{pad}  branch(%c.0) ^a.0() ^b.0()
{pad}a.0():
{pad}  jump ^j.0()
{pad}b.0():
{pad}  jump ^j.0()
{pad}j.0():
{pad}  %u.0 : base.Unit = core.assertUnmodelled(%p.0)
{rest}"

/-- A clause whose binder bounds its index by `n`, the sequence's length, and selects below it: the
binder reads `n` as its expression, in the tree, so the select's own bound check sees that `n` is
the length. -/
def boundedBinder := "module toy {
  func @toy.f(%s.0 : base.Sequence(base.Int)) -> base.Int
    requires {
      pre.0():
        %n.0 : base.Int = core.seqLength[base.Int](%s.0)
        %q.0 : base.Bool = core.forallInt {
            b.0(%i.0 : base.Int):
              %z.0 : base.Int = const 0
              %lo.0 : base.Bool = core.le(%z.0, %i.0)
              branch(%lo.0) ^lo.0() ^out.0()
            lo.0():
              %hi.0 : base.Bool = core.lt(%i.0, %n.0)
              branch(%hi.0) ^in.0() ^out.0()
            in.0():
              %v.0 : base.Int = core.seqSelect[base.Int](%s.0, %i.0)
              %ok.0 : base.Bool = core.ge(%v.0, %z.0)
              ret(%ok.0)
            out.0():
              %t.0 : base.Bool = const true
              ret(%t.0)
          }
        ret(%q.0)
    } {
    entry.0(%s.0 : base.Sequence(base.Int)):
      %r.0 : base.Int = const 0
      ret(%r.0)
  }
}"

/-- info: a binder's bound: the sequence's length, in the tree, no helper -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read boundedBinder | throw (.userError "does not read")
  let .ok c := toCore m | throw (.userError "refused")
  let text := toString c.program
  let fns := c.program.decls.filter fun | .func .. => true | _ => false
  let bound := occurrences text "int.lt(|.i#0|, Sequence.length(|.s#0|))"
  IO.println s!"a binder's bound: {if bound > 0 && fns.isEmpty then "the sequence's length, in the tree, no helper" else s!"{bound} in-tree bounds, {fns.length} helpers"}"

/-- A `requires` clause whose arm on `x < 0` recomputes that test and asserts it unmodelled, behind a
cut (`z` reads `y` twice) if `cut`: a stated limit, the helper's recomputed test is not the path's. -/
def recomputedUnderTest (cut : Bool) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
      pre.0():
        %p.0 : base.Bool = core.lt(%x.0, 0)
        branch(%p.0) ^yes.0() ^no.0()
      yes.0():
        %y.0 : base.Int = core.add(%x.0, 1)
        %z.0 : base.Int = core.add(%y.0, {if cut then "%y.0" else "1"})
        %q.0 : base.Bool = core.lt(%x.0, 0)
        %u.0 : base.Unit = core.assertUnmodelled(%q.0)
        %t.0 : base.Bool = core.lt(%z.0, %x.0)
        ret(%t.0)
      no.0():
        %f.0 : base.Bool = const true
        ret(%f.0)
    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- A loop invariant whose arm on `p` asserts `p` unmodelled behind a join. -/
def invariantUnderTest := s!"module toy \{
  func @toy.count(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
          %p.0 : base.Bool = core.lt(%x.0, 0)
          branch(%p.0) ^yes.0() ^no.0()
        yes.0():
{joinAsserting "        " "          ret(true)\n"}        no.0():
          ret(true)
      }
      %e.0 : base.Bool = core.eq(%x.0, 0)
      branch(%e.0) ^head.0() ^done.0()
    done.0():
      ret(%x.0)
  }
}"

/-- A function, offered as definable, that asserts `x ≥ 0`, then on its arm on `p` asserts `p`
unmodelled behind a join. -/
def definitionUnderTest := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %z.0 : base.Int = const 0
      %g.0 : base.Bool = core.ge(%x.0, %z.0)
      %t.0 : base.Unit = core.assertFault(%g.0)
      %p.0 : base.Bool = core.lt(%x.0, 5)
      branch(%p.0) ^yes.0() ^no.0()
    yes.0():
{joinAsserting "    " "      ret(%x.0)\n"}    no.0():
      ret(%x.0)
  }
}"

/-- info: behind a cut: converts
behind a join: converts
in a loop invariant, behind a join: converts
a definition, behind a join: a function with a definition
a recomputed test, in place: converts
a recomputed test, behind a cut: refused -/
#guard_msgs in
#eval show IO Unit from do
  for (join, what) in [(false, "a cut"), (true, "a join")] do
    let .ok m ← read (underTest join) | throw (.userError "does not read")
    IO.println s!"behind {what}: {if (toCore m).isOk then "converts" else "refused"}"
  let .ok m ← read invariantUnderTest | throw (.userError "does not read")
  IO.println s!"in a loop invariant, behind a join: {if (toCore m).isOk then "converts" else "refused"}"
  let .ok m ← read definitionUnderTest | throw (.userError "does not read")
  let .ok c := toCore m (definable := offered ["f"]) | throw (.userError "refused")
  let procs := c.program.decls.filter fun | .proc .. => true | _ => false
  IO.println s!"a definition, behind a join: {if procs.isEmpty then "a function with a definition" else "a procedure"}"
  for (cut, what) in [(false, "in place"), (true, "behind a cut")] do
    let .ok m ← read (recomputedUnderTest cut) | throw (.userError "does not read")
    IO.println s!"a recomputed test, {what}: {if (toCore m).isOk then "converts" else "refused"}"

end Strata.Dyn.LinearTest
