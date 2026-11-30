/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataDynTest.Lower.ConvertTest
meta import StrataDyn.Lower.Verify
meta import Strata.Transform.CFGLoopElim

/-! # Verifying converted toys, against inventories of their sites

Toys of `StrataDynTest/Lower/ConvertTest.lean` in the StrataDyn package are converted and written out with their catalog
of loop invariants, and `pydyn verify-core` (`Lower.Verify.verify`, in process) runs Strata's verifier on
each, says of each check of the loop cut which invariant it is of, and compares the outcomes
with an inventory (`StrataDyn/Lower/Sites.lean` in the StrataDyn package):

* the counting loop's invariant, the source's, that the counter is not negative, holds where the
  loop is entered and is maintained by the body: both checks proved, the inventory listing none;
  the same invariant stated by the analysis is a fault's, attributed to it;
* the invariant that the counter is below two holds on entry but is not maintained: the
  inventory lists the maintenance check as not proved;
* the source's invariants beside a gap and a fact (`ConvertTest.mixed`): the gap `n ≥ 0` does
  not hold where the loop is entered, and is not proved there; the source's `i ≥ 0`, checked on
  its own, is proved all the same, the fact under the gap is proved, and the source's `i < 2` is
  not maintained;
* a call of a model, `half`, whose precondition `main` violates is refuted, a run of the
  program; an assertion that fails only by what the model returns is unknown, since the call is
  marked (`Convert.Role.marks`), never refuted;
* a call of a function with a body, which its callers know only through its contract (an opaque
  procedure): an assertion that fails by what the contract allows is refuted, both where the
  callee has no postcondition and where it has one that allows the failing value;
* `twice` and `once` both assert at the site `fault.a#0`, true in `twice` and false in `once`:
  a label starts with its procedure's name, so their labels differ and the inventory speaks of
  each.  Listed twice as not proved, the one obligation of `once` is a difference; listed once,
  it is as listed.  And a label it lists that no obligation has is a difference too;
* `trusting` guards a downcast in a clause and takes one as known in a body: Core checks nothing
  of a selector whose guard is decided, so only the conversion's own statements are obligations;
  `give`'s free clause holds only where its reply is an integer, so `main`'s assertion is not
  proved, whether or not `unboxed`, offered as definable, is a definition;
* `twoLoops`: `count`'s loop, whose invariant holds, and `other`'s, a copy whose invariant is not
  maintained, have heads of one name; each loop cut's checks are labelled after its own head, so
  only `other`'s maintenance is not proved;
* `seqInvariant`: a loop invariant whose only condition is that the counter is in range for a
  read (`ConvertTest.seqInvariant`): the cut's checks on entry and at the latch carry the range,
  and neither is proved, the sequence being any;
* `foreignBang`: a Core procedure no conversion wrote, whose head and latch hold a `!`: the
  attribution shows them as they are, where it shows a converted one within its procedure;
* `seqIndex`: a read at the index just added is proved, and one at an unchecked index is not;
  each is the read's own check, and Core's total `Sequence.select!` adds no obligation of its own;
* `keys`: a precondition over the strings, that each key a map holds has a positive value,
  triggered on the map's lookups, proves the value positive at a key held, not at one not held;
  a call with the empty map meets it, one with a key of unknown value does not; and as a model's
  free `ensures`, by the free universal over the strings (`freeKeys`), it proves the held key's
  value positive after the call, not the one not held.

Needs a solver on `PATH`. -/

namespace Strata.Dyn.DynCoreVerifyTest

/-- The prefix of the labels Core's loop cut gives the checks it adds (`CFGLoopElim`). -/
private meta def elim : String := _root_.Core.CFGLoopElim.cfgLoopElimAssertPrefix

open Strata.Dyn.ToyCore Strata.Dyn.ConvertTest

/-- Two procedures with an assertion of one label: true in `twice`, false in `once`. -/
private meta def repeated := "module toy {
  func @toy.twice(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = core.add(%x.0, %x.0)
      %d.0 : base.Int = core.mul(%x.0, 2)
      %same.0 : base.Bool = core.eq(%y.0, %d.0)
      %a.0 : base.Unit = core.assertFault(%same.0)
      ret(%y.0)
  }
  func @toy.once(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %pos.0 : base.Bool = core.gt(%x.0, 0)
      %a.0 : base.Unit = core.assertFault(%pos.0)
      ret(%x.0)
  }
}"

/-- A line `verify` prints, with what a solver may answer either way of an obligation that does
not hold, refuted or unknown, as `not proved`, and without the tally of a `SITES` line. -/
private meta def normal (line : String) : String :=
  if line.startsWith "SITES " then
    match line.splitOn ": " with
    | [head, _, verdict] => s!"{head}: {verdict}"
    | _ => line
  else if line.startsWith "SITE " then
    match line.splitOn " (expected" with
    | got :: rest =>
      " (expected".intercalate
        (((got.replace "refuted" "not proved").replace "unknown" "not proved") :: rest)
    | [] => line
  else (line.replace "❌ fail" "not proved").replace "❓ unknown" "not proved"

/-- `main` calls the model `half` at `3`, against its precondition, and at an even `n`, then
asserts that the half is not negative, which fails only by what the model returns. -/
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

/-- `mainBare` and `mainPosted` assert that what they call returns a positive integer: `bare`,
which has no postcondition, and `posted`, which ensures a result not negative. -/
private meta def bodiedCalls := "module toy {
  func @toy.bare(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.posted(%x.0 : base.Int) -> base.Int
    ensures {
      post.0(%r.0 : base.Int):
        %nn.0 : base.Bool = core.ge(%r.0, 0)
        ret(%nn.0)
    } {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = core.mul(%x.0, %x.0)
      ret(%y.0)
  }
  func @toy.mainBare(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %h.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.bare, %x.0)
      %pos.0 : base.Bool = core.gt(%h.0, 0)
      %a.0 : base.Unit = core.assertProperty(%pos.0)
      ret(%h.0)
  }
  func @toy.mainPosted(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %h.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.posted, %x.0)
      %pos.0 : base.Bool = core.gt(%h.0, 0)
      %b.0 : base.Unit = core.assertProperty(%pos.0)
      ret(%h.0)
  }
}"

/-- `zero` returns `0` and ensures `false`, under a message on two lines, whose line break its
labels write escaped (`Convert.messageText`), so an inventory line can list them. -/
private meta def twoLineMessage := "module toy {
  func @toy.zero() -> base.Int
    ensures \"the result\\nis one\" {
      post.0(%r.0 : base.Int):
        ret(false)
    } {
    entry.0():
      %z.0 : base.Int = const 0
      ret(%z.0)
  }
}"

/-- `flags` assumes after each call, by the free universal over the strings triggered on `has`'s
lookups, that every key `has` holds maps to a positive value of `val`; `main` asserts `val`
positive at `k` where `has` holds it and where it does not. -/
private meta def freeKeys := "module toy {
  extern func @toy.flags(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int)) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %all.0 : base.Bool = core.forallStrFree[base.Bool] {
          q.0(%j.0 : base.String):
            %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %j.0)
            branch(%h.0) ^held.0() ^vacant.0()
          held.0():
            %v.0 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %j.0)
            %p.0 : base.Bool = core.gt(%v.0, 0)
            ret(%p.0)
          vacant.0():
            ret(true)
        } {
          t.0(%j.1 : base.String):
            %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %j.1)
            ret(%h.1)
        }
        ret(%all.0)
    }
  func @toy.main(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int), %k.0 : base.String) -> base.Int {
    entry.0(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int), %k.0 : base.String):
      %r.0 : base.Int = base.callCode[[core.Map(base.String, base.Bool), core.Map(base.String, base.Int)], base.Int](@toy.flags, %has.0, %val.0)
      %h.2 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.0)
      %v.2 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %k.0)
      %p.2 : base.Bool = core.gt(%v.2, 0)
      branch(%h.2) ^held.1() ^vacant.1()
    held.1():
      %a.0 : base.Unit = core.assertProperty(%p.2)
      ret(%v.2)
    vacant.1():
      %b.0 : base.Unit = core.assertProperty(%p.2)
      ret(%v.2)
  }
}"

/-- `lookup` requires that every key `has` holds maps to a positive value of `val`, a universal
over the strings triggered on `has`'s lookups, and asserts `val` positive at `k` where `has` holds
it and where it does not; `empty` calls it with no key held, `one` with `"a"` held and nothing
known of its value. -/
private meta def keys := "module toy {
  func @toy.lookup(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int), %k.0 : base.String) -> base.Int
    requires {
      pre.0():
        %all.0 : base.Bool = core.forallStrTrigger[base.Bool] {
          q.0(%j.0 : base.String):
            %h.0 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %j.0)
            branch(%h.0) ^held.0() ^vacant.0()
          held.0():
            %v.0 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %j.0)
            %p.0 : base.Bool = core.gt(%v.0, 0)
            ret(%p.0)
          vacant.0():
            ret(true)
        } {
          t.0(%j.1 : base.String):
            %h.1 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %j.1)
            ret(%h.1)
        }
        ret(%all.0)
    } {
    entry.0(%has.0 : core.Map(base.String, base.Bool), %val.0 : core.Map(base.String, base.Int), %k.0 : base.String):
      %h.2 : base.Bool = core.mapSelect[base.String, base.Bool](%has.0, %k.0)
      %v.2 : base.Int = core.mapSelect[base.String, base.Int](%val.0, %k.0)
      %p.2 : base.Bool = core.gt(%v.2, 0)
      branch(%h.2) ^held.1() ^vacant.1()
    held.1():
      %a.0 : base.Unit = core.assertProperty(%p.2)
      ret(%v.2)
    vacant.1():
      %b.0 : base.Unit = core.assertProperty(%p.2)
      ret(%v.2)
  }
  func @toy.empty(%val.0 : core.Map(base.String, base.Int)) -> base.Int {
    entry.0(%val.0 : core.Map(base.String, base.Int)):
      %none.0 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %k.0 : base.String = const \"a\"
      %r.0 : base.Int = base.callCode[[core.Map(base.String, base.Bool), core.Map(base.String, base.Int), base.String], base.Int](@toy.lookup, %none.0, %val.0, %k.0)
      ret(%r.0)
  }
  func @toy.one(%val.0 : core.Map(base.String, base.Int)) -> base.Int {
    entry.0(%val.0 : core.Map(base.String, base.Int)):
      %none.0 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %k.0 : base.String = const \"a\"
      %has.0 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%none.0, %k.0, true)
      %r.0 : base.Int = base.callCode[[core.Map(base.String, base.Bool), core.Map(base.String, base.Int), base.String], base.Int](@toy.lookup, %has.0, %val.0, %k.0)
      ret(%r.0)
  }
}"

/-- `name` asserts, as a fault, that its argument is positive, or `true` if `holds`. -/
private meta def asserting (name : String) (holds : Bool) : String :=
  let cond := if holds then "%p.0 : base.Bool = const true" else "%p.0 : base.Bool = core.gt(%x.0, 0)"
  s!"module toy \{
  func @{name}(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      {cond}
      %a.0 : base.Unit = core.assertFault(%p.0)
      ret(%x.0)
  }
}"

/-- `zero` returns `0` and ensures `false`, under an empty message. -/
private meta def emptyMessage := "module toy {
  func @toy.zero() -> base.Int
    ensures \"\" {
      post.0(%r.0 : base.Int):
        ret(false)
    } {
    entry.0():
      %z.0 : base.Int = const 0
      ret(%z.0)
  }
}"

/-- `zero` returns `0` and ensures `false`, under a message with `∀`, which its labels write
escaped (`Convert.messageText`), so Strata's reader reads them back. -/
private meta def forallMessage := "module toy {
  func @toy.zero() -> base.Int
    ensures \"∀ x, x ≥ 0\" {
      post.0(%r.0 : base.Int):
        ret(false)
    } {
    entry.0():
      %z.0 : base.Int = const 0
      ret(%z.0)
  }
}"

/-- `count` of `loop nonNegative`, and `other`, `count` of `loop belowTwo` renamed: two loops whose
heads are both `head#0`. -/
private meta def twoLoops : String :=
  let other := ((loop belowTwo).replace "@toy.count" "@toy.other").drop "module toy {\n".length
  (loop nonNegative).replace "\n}" ("\n" ++ (other.dropEnd "\n}".length).toString ++ "\n}")

/-- A Core procedure `p` no conversion wrote: a counter loop whose head is `phase!head` and whose
latch is `retry!body`, each with a `!` that names no procedure of the program. -/
private meta def foreignBang := "program Core;

procedure |p| (|n| : int, out result : int)
opaque cfg |entry| {
  |entry|: {
    var |i| : int := 0;
    goto |phase!head|;
  }
  @[loopInvariant = ((int.ge(|i|, 0)))] |phase!head|: {
    assert [|inv|]: int.ge(|i|, 0);
    branch (int.lt(|i|, |n|)) goto |retry!body| else goto |done|;
  }
  |retry!body|: {
    |i| := int.add(|i|, 1);
    goto |phase!head|;
  }
  |done|: {
    result := |i|;
    return;
  }
};
"

/-- `good` reads the element it has just added; `bad` reads at an index it does not check.  Each
read's one check is the conversion's own, at its index: Core's total `Sequence.select!` adds none. -/
private meta def seqIndex := "module toy {
  func @toy.good(%s.0 : base.Sequence(base.Int)) -> base.Int {
    entry.0(%s.0 : base.Sequence(base.Int)):
      %e.0 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, 7)
      %z.0 : base.Int = core.seqLength[base.Int](%s.0)
      %v.0 : base.Int = core.seqSelect[base.Int](%e.0, %z.0)
      ret(%v.0)
  }
  func @toy.bad(%s.0 : base.Sequence(base.Int), %i.0 : base.Int) -> base.Int {
    entry.0(%s.0 : base.Sequence(base.Int), %i.0 : base.Int):
      %v.0 : base.Int = core.seqSelect[base.Int](%s.0, %i.0)
      ret(%v.0)
  }
}"

/-- `need` requires `false`, under a message with `∃`, which its labels write escaped; `main`
calls it. -/
private meta def existsMessage := "module toy {
  func @toy.need(%x.0 : base.Int) -> base.Int
    requires \"∃ y, y > x\" {
      pre.0():
        ret(false)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.need, %x.0)
      ret(%r.0)
  }
}"

/-- The lines `verify` prints for the Core program `program` with the catalog `catalog`, against
the inventory `sites`, but the options line, which names the solver's version, each `normal`
unless `exact`, and its exit status. -/
private meta def verifyCore (dir : System.FilePath) (name program catalog sites : String)
    (exact : Bool := false) : IO (List String) := do
  let core := dir / s!"{name}.core.st"
  IO.FS.writeFile core program
  IO.FS.writeFile (dir / s!"{name}.catalog") catalog
  IO.FS.writeFile (dir / s!"{name}.sites.txt") sites
  let flags : ParsedFlags := { entries := #[("catalog", some (dir / s!"{name}.catalog").toString),
    ("sites", some (dir / s!"{name}.sites.txt").toString)] }
  match ← Lower.Verify.verify core.toString flags with
  | .error (code, e) => return [s!"error {code}: {e}"]
  | .ok report =>
    return ((report.lines.toList.filter (!·.startsWith "OPTIONS")).map
      (if exact then id else normal)) ++ [s!"exit {report.exitCode}"]

/-- `verifyCore` of the module `text` converted, the invariants `suppliers` names stated as it
says. -/
private meta def verify (dir : System.FilePath) (name text sites : String)
    (definable : List String) (suppliers : List (String × Core.Supplier) := [])
    (exact : Bool := false) : IO (List String) := do
  let .ok m ← read text | throw (IO.userError s!"{name}: unread")
  let c ← IO.ofExcept (toCore m (definable := offered definable) (suppliers := suppliers))
  verifyCore dir name (toString c.program) c.catalogText sites exact

-- Run each case and compare its lines with what is expected.
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  -- A head's leading assertion follows the cut's assumption of the same invariant, so the verifier
  -- reports it proved even where a visit falsifies it (`notMaintained`, at the third): what it says
  -- of a head is its cut's checks on entry and at each latch, not that assertion's own result.
  let cases : List (String × String × String × List String × List String) := [
    ("invariantOfFact", loop nonNegative, "#obligations 3\n", [], [
      "DIRECT_RESULTS 3",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      "RESULT .toy.count!fault.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: ✅ pass",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!fault.inv#0 (fact) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!fault.inv#0 (fact) at .toy.count .head#0",
      "SITES 3 obligations of 3 pinned: OK",
      "exit 0"]),
    ("invariant", loop nonNegative, "#obligations 3\n", [], [
      "DIRECT_RESULTS 3",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      "RESULT .toy.count!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: ✅ pass",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      "SITES 3 obligations of 3 pinned: OK",
      "exit 0"]),
    ("notMaintained", loop belowTwo, s!"#obligations 3\n{elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0\n", [], [
      "DIRECT_RESULTS 3",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      "RESULT .toy.count!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: not proved",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"SITE {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: not proved (expected refuted or unknown) ok",
      "SITES 3 obligations of 3 pinned: OK",
      "exit 0"]),
    ("twoLoops", twoLoops,
      s!"#obligations 6\n{elim}maintain_.toy.other!.head#0_.toy.other!.body#0_0\n", [], [
      "DIRECT_RESULTS 6",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      "RESULT .toy.count!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: ✅ pass",
      s!"RESULT {elim}entry_.toy.other!.head#0_0: ✅ pass",
      "RESULT .toy.other!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.other!.head#0_.toy.other!.body#0_0: not proved",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}entry_.toy.other!.head#0_0: entry of .toy.other!property.inv#0 (source) at .toy.other .head#0",
      s!"INVARIANT {elim}maintain_.toy.other!.head#0_.toy.other!.body#0_0: maintained from .body#0 of .toy.other!property.inv#0 (source) at .toy.other .head#0",
      s!"SITE {elim}maintain_.toy.other!.head#0_.toy.other!.body#0_0: not proved (expected refuted or unknown) ok",
      "SITES 6 obligations of 6 pinned: OK",
      "exit 0"]),
    ("seqInvariant", seqInvariant, s!"#obligations 3\n{elim}entry_.toy.scan!.head#0_0\n\
        {elim}maintain_.toy.scan!.head#0_.toy.scan!.body#0_0\n", [], [
      "DIRECT_RESULTS 3",
      s!"RESULT {elim}entry_.toy.scan!.head#0_0: not proved",
      "RESULT .toy.scan!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.scan!.head#0_.toy.scan!.body#0_0: not proved",
      s!"INVARIANT {elim}entry_.toy.scan!.head#0_0: entry of .toy.scan!property.inv#0 (source) at .toy.scan .head#0",
      s!"INVARIANT {elim}maintain_.toy.scan!.head#0_.toy.scan!.body#0_0: maintained from .body#0 of .toy.scan!property.inv#0 (source) at .toy.scan .head#0",
      s!"SITE {elim}entry_.toy.scan!.head#0_0: not proved (expected refuted or unknown) ok",
      s!"SITE {elim}maintain_.toy.scan!.head#0_.toy.scan!.body#0_0: not proved (expected refuted or unknown) ok",
      "SITES 3 obligations of 3 pinned: OK",
      "exit 0"]),
    ("repeatedTwice", repeated, "#obligations 2\n.toy.once!fault.a#0\n.toy.once!fault.a#0\n", [], [
      "DIRECT_RESULTS 2",
      "RESULT .toy.twice!fault.a#0: ✅ pass",
      "RESULT .toy.once!fault.a#0: not proved",
      "SITE .toy.once!fault.a#0: not proved (expected 2 × refuted or unknown) DIFF",
      "SITES 2 obligations of 2 pinned: DIFF 1 site difference(s)",
      "exit 3"]),
    ("repeatedOnce", repeated, "#obligations 2\n.toy.once!fault.a#0\n", [], [
      "DIRECT_RESULTS 2",
      "RESULT .toy.twice!fault.a#0: ✅ pass",
      "RESULT .toy.once!fault.a#0: not proved",
      "SITE .toy.once!fault.a#0: not proved (expected refuted or unknown) ok",
      "SITES 2 obligations of 2 pinned: OK",
      "exit 0"]),
    ("trusting", trusting, "#obligations 3\n.toy.main!property.a#0\n.toy.main!fault^.one#0\n", [], [
      "DIRECT_RESULTS 3",
      "RESULT .toy.unboxed!fault.n#0: ✅ pass",
      "RESULT .toy.main!property.a#0: not proved",
      "RESULT .toy.main!fault^.one#0: not proved",
      "SITE .toy.main!property.a#0: not proved (expected refuted or unknown) ok",
      "SITE .toy.main!fault^.one#0: not proved (expected refuted or unknown) ok",
      "SITES 3 obligations of 3 pinned: OK",
      "exit 0"]),
    ("seqIndex", seqIndex, "#obligations 2\n.toy.bad!fault.v#0\n", [], [
      "DIRECT_RESULTS 2",
      "RESULT .toy.good!fault.v#0: ✅ pass",
      "RESULT .toy.bad!fault.v#0: not proved",
      "SITE .toy.bad!fault.v#0: not proved (expected refuted or unknown) ok",
      "SITES 2 obligations of 2 pinned: OK",
      "exit 0"]),
    ("trustingDefined", trusting,
      "#obligations 2\n.toy.main!property.a#0\n.toy.main!fault^.one#0\n", ["unboxed"], [
      "DIRECT_RESULTS 2",
      "RESULT .toy.main!property.a#0: not proved",
      "RESULT .toy.main!fault^.one#0: not proved",
      "SITE .toy.main!property.a#0: not proved (expected refuted or unknown) ok",
      "SITE .toy.main!fault^.one#0: not proved (expected refuted or unknown) ok",
      "SITES 2 obligations of 2 pinned: OK",
      "exit 0"]),
    ("missing", loop nonNegative, "#obligations 3\nfault.gone#0\n", [], [
      "DIRECT_RESULTS 3",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      "RESULT .toy.count!property.inv#0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: ✅ pass",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      "SITE fault.gone#0: missing (expected refuted or unknown) DIFF",
      "SITES 3 obligations of 3 pinned: DIFF 1 site difference(s)",
      "exit 3"]),
    -- The free universal over the strings, assumed after the call, gives the held key's value,
    -- not the one not held.
    ("freeKeys", freeKeys, "#obligations 2\n.toy.main!property.b#0\n", [], [
      "DIRECT_RESULTS 2",
      "RESULT .toy.main!property.a#0: ✅ pass",
      "RESULT .toy.main!property.b#0: not proved",
      "SITE .toy.main!property.b#0: not proved (expected refuted or unknown) ok",
      "SITES 2 obligations of 2 pinned: OK",
      "exit 0"])]
  let suppliers : String → List (String × Core.Supplier)
    | "invariantOfFact" => [("inv.0", .fact)]
    | "mixed" => [("inv.1", .gap), ("inv.2", .fact)]
    | _ => []
  let cases := cases ++ [
    ("mixed", mixed, s!"#obligations 12\n{elim}entry_.toy.count!.head#0_1\n{elim}maintain_.toy.count!.head#0_.toy.count!.body#0_3\n", [], [
      "DIRECT_RESULTS 12",
      s!"RESULT {elim}entry_.toy.count!.head#0_0: ✅ pass",
      s!"RESULT {elim}entry_.toy.count!.head#0_1: not proved",
      s!"RESULT {elim}entry_.toy.count!.head#0_2: ✅ pass",
      s!"RESULT {elim}entry_.toy.count!.head#0_3: ✅ pass",
      "RESULT .toy.count!property.inv#0: ✅ pass",
      "RESULT .toy.count!unmodelled.inv#1: ✅ pass",
      "RESULT .toy.count!fault.inv#2: ✅ pass",
      "RESULT .toy.count!property.inv#3: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_1: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_2: ✅ pass",
      s!"RESULT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_3: not proved",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_0: entry of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_1: entry of .toy.count!unmodelled.inv#1 (gap) at .toy.count .head#0",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_2: entry of .toy.count!fault.inv#2 (fact) at .toy.count .head#0",
      s!"INVARIANT {elim}entry_.toy.count!.head#0_3: entry of .toy.count!property.inv#3 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_0: maintained from .body#0 of .toy.count!property.inv#0 (source) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_1: maintained from .body#0 of .toy.count!unmodelled.inv#1 (gap) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_2: maintained from .body#0 of .toy.count!fault.inv#2 (fact) at .toy.count .head#0",
      s!"INVARIANT {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_3: maintained from .body#0 of .toy.count!property.inv#3 (source) at .toy.count .head#0",
      s!"SITE {elim}entry_.toy.count!.head#0_1: not proved (expected refuted or unknown) ok",
      s!"SITE {elim}maintain_.toy.count!.head#0_.toy.count!.body#0_3: not proved (expected refuted or unknown) ok",
      "SITES 12 obligations of 12 pinned: OK",
      "exit 0"])]
  let mut failures := #[]
  for (name, text, sites, definable, expected) in cases do
    let got ← verify dir name text sites definable (suppliers name)
    unless got == expected do
      failures := failures.push s!"{name}:\n  got {got}\n  expected {expected}"
  -- Exact verdicts: refuted at the violated precondition, unknown where the model returns.
  let precondition := "$__callElimAssert_.toy.half!property$.toy.half$@requires.0: n is even_12"
  let marked ← verify dir "modelCalls" modelCalls
    s!"#obligations 3\n{precondition}\n.toy.main!property.a#0\n" [] (exact := true)
  let expected := ["DIRECT_RESULTS 3",
    s!"RESULT {precondition}: ❌ fail",
    "RESULT $__callElimAssert_.toy.half!property$.toy.half$@requires.0: n is even_26: ✅ pass",
    "RESULT .toy.main!property.a#0: ❓ unknown",
    s!"SITE {precondition}: refuted (expected refuted or unknown) ok",
    "SITE .toy.main!property.a#0: unknown (expected refuted or unknown) ok",
    "SITES 3 obligations of 3 pinned: pass 1, refuted 1, unknown 1, incomplete 0, error 0: OK",
    "exit 0"]
  unless marked == expected do
    failures := failures.push s!"modelCalls:\n  got {marked}\n  expected {expected}"
  -- Exact verdicts: a counterexample through an opaque callee's contract is a refutation.
  let bodied ← verify dir "bodiedCalls" bodiedCalls "#obligations 4\n.toy.mainBare!property.a#0\n.toy.mainPosted!property.b#0\n" []
    (exact := true)
  let expected := ["DIRECT_RESULTS 4",
    "RESULT .toy.posted!property@ensures.0^.entry#0: ✅ pass",
    "RESULT .toy.posted!property@ensures.0: ✅ pass",
    "RESULT .toy.mainBare!property.a#0: ❌ fail",
    "RESULT .toy.mainPosted!property.b#0: ❌ fail",
    "SITE .toy.mainBare!property.a#0: refuted (expected refuted or unknown) ok",
    "SITE .toy.mainPosted!property.b#0: refuted (expected refuted or unknown) ok",
    "SITES 4 obligations of 4 pinned: pass 2, refuted 2, unknown 0, incomplete 0, error 0: OK",
    "exit 0"]
  unless bodied == expected do
    failures := failures.push s!"bodiedCalls:\n  got {bodied}\n  expected {expected}"
  -- Exact verdicts: each exit asserts the checked `ensures`, `old` the count at the call, and the
  -- postcondition, still the specification's, is checked after them; with `bad`, the second exit's
  -- assertion and the postcondition are refuted, and the caller, which knows `step` by its
  -- contract, is proved.
  for (bad, sites, expected) in [
      (false, "#obligations 5\n", [
        "DIRECT_RESULTS 5",
        "RESULT .toy.step!property@ensures.0^.up#0: the count grows by one: ✅ pass",
        "RESULT .toy.step!property@ensures.0^.down#0: the count grows by one: ✅ pass",
        "RESULT .toy.step!property@ensures.0: the count grows by one: ✅ pass",
        "RESULT .toy.once!property@ensures.0^.entry#0: step grows the count by one after four: ✅ pass",
        "RESULT .toy.once!property@ensures.0: step grows the count by one after four: ✅ pass",
        "SITES 5 obligations of 5 pinned: pass 5, refuted 0, unknown 0, incomplete 0, error 0: OK",
        "exit 0"]),
      (true, "#obligations 5\n.toy.step!property@ensures.0^.down#0: the count grows by one\n.toy.step!property@ensures.0: the count grows by one\n", [
        "DIRECT_RESULTS 5",
        "RESULT .toy.step!property@ensures.0^.up#0: the count grows by one: ✅ pass",
        "RESULT .toy.step!property@ensures.0^.down#0: the count grows by one: ❌ fail",
        "RESULT .toy.step!property@ensures.0: the count grows by one: ❌ fail",
        "RESULT .toy.once!property@ensures.0^.entry#0: step grows the count by one after four: ✅ pass",
        "RESULT .toy.once!property@ensures.0: step grows the count by one after four: ✅ pass",
        "SITE .toy.step!property@ensures.0^.down#0: the count grows by one: refuted (expected refuted or unknown) ok",
        "SITE .toy.step!property@ensures.0: the count grows by one: refuted (expected refuted or unknown) ok",
        "SITES 5 obligations of 5 pinned: pass 3, refuted 2, unknown 0, incomplete 0, error 0: OK",
        "exit 0"])] do
    let got ← verify dir s!"exitChecks{bad}" (exitChecks bad) sites [] (exact := true)
    unless got == expected do
      failures := failures.push s!"exitChecks {bad}:\n  got {got}\n  expected {expected}"
  -- Exact verdicts: a message on two lines keeps each label on one line, as the inventory lists it.
  let refuted := [".toy.zero!property@ensures.0^.entry#0: the result%0ais one",
    ".toy.zero!property@ensures.0: the result%0ais one"]
  -- The universal over the strings, instantiated at the key its trigger's lookup names, proves
  -- the held key's value positive, not the key not held; an empty map meets the precondition at
  -- every key, and one holding a key of unknown value does not.
  -- Each negative site has a counterexample, so a solver may refute it or leave it unknown.
  let unmet := "$__callElimAssert_.toy.lookup!fault$.toy.lookup$@requires.0_9"
  let keyed ← verify dir "keys" keys s!"#obligations 4\n.toy.lookup!property.b#0\n{unmet}\n" []
  let expected := ["DIRECT_RESULTS 4",
    "RESULT .toy.lookup!property.a#0: ✅ pass",
    "RESULT .toy.lookup!property.b#0: not proved",
    "RESULT $__callElimAssert_.toy.lookup!fault$.toy.lookup$@requires.0_4: ✅ pass",
    s!"RESULT {unmet}: not proved",
    "SITE .toy.lookup!property.b#0: not proved (expected refuted or unknown) ok",
    s!"SITE {unmet}: not proved (expected refuted or unknown) ok",
    "SITES 4 obligations of 4 pinned: OK",
    "exit 0"]
  unless keyed == expected do
    failures := failures.push s!"keys:\n  got {keyed}\n  expected {expected}"
  let lines ← verify dir "twoLineMessage" twoLineMessage
    s!"#obligations 2\n{"\n".intercalate refuted}\n" [] (exact := true)
  let expected := ["DIRECT_RESULTS 2"] ++ refuted.map (s!"RESULT {·}: ❌ fail") ++
    refuted.map (s!"SITE {·}: refuted (expected refuted or unknown) ok") ++
    ["SITES 2 obligations of 2 pinned: pass 0, refuted 2, unknown 0, incomplete 0, error 0: OK",
      "exit 0"]
  unless lines == expected do
    failures := failures.push s!"twoLineMessage:\n  got {lines}\n  expected {expected}"
  -- Exact verdicts on labels an inventory line must keep as they are: a procedure named by a
  -- number, whose labels start with `#`, which no comment is; a procedure whose name holds a
  -- line break, written escaped; an empty message, which keeps its colon; and an `ensures` and a
  -- `requires` message with `∀` and `∃`, written escaped, which Strata's reader would not read back
  -- bare.  Each refuted assertion is listed, so the run is as listed; with the assertion true it
  -- is not.
  let listed (label : String) (outcome : String) (site : String) (summary : String) (code : Nat) :=
    ["DIRECT_RESULTS 1", s!"RESULT {label}: {outcome}", s!"SITE {label}: {site}", summary, s!"exit {code}"]
  let numeric := "#42!fault.a#0"
  let broken := ".toy.a%0ab!fault.a#0"
  let empties := [".toy.zero!property@ensures.0^.entry#0:", ".toy.zero!property@ensures.0:"]
  let foralls := [".toy.zero!property@ensures.0^.entry#0: %u2200 x, x ≥ 0",
    ".toy.zero!property@ensures.0: %u2200 x, x ≥ 0"]
  let exists_ := "$__callElimAssert_.toy.need!fault$.toy.need$@requires.0: %u2203 y, y > x_2"
  let refutedOne := "SITES 1 obligations of 1 pinned: pass 0, refuted 1, unknown 0, incomplete 0, error 0: OK"
  let roundTrips : List (String × String × String × List String) := [
    ("numericRefuted", asserting "|42|" false, s!"#obligations 1\n{numeric}\n",
      listed numeric "❌ fail" "refuted (expected refuted or unknown) ok" refutedOne 0),
    ("numericProved", asserting "|42|" true, s!"#obligations 1\n{numeric}\n",
      listed numeric "✅ pass" "pass (expected refuted or unknown) DIFF"
        "SITES 1 obligations of 1 pinned: pass 1, refuted 0, unknown 0, incomplete 0, error 0: DIFF 1 site difference(s)" 3),
    ("lineBreakName", asserting "|toy.a\nb|" false, s!"#obligations 1\n{broken}\n",
      listed broken "❌ fail" "refuted (expected refuted or unknown) ok" refutedOne 0),
    ("emptyMessage", emptyMessage, s!"#obligations 2\n{"\n".intercalate empties}\n",
      ["DIRECT_RESULTS 2"] ++ empties.map (s!"RESULT {·}: ❌ fail") ++
        empties.map (s!"SITE {·}: refuted (expected refuted or unknown) ok") ++
        ["SITES 2 obligations of 2 pinned: pass 0, refuted 2, unknown 0, incomplete 0, error 0: OK", "exit 0"]),
    ("forallMessage", forallMessage, s!"#obligations 2\n{"\n".intercalate foralls}\n",
      ["DIRECT_RESULTS 2"] ++ foralls.map (s!"RESULT {·}: ❌ fail") ++
        foralls.map (s!"SITE {·}: refuted (expected refuted or unknown) ok") ++
        ["SITES 2 obligations of 2 pinned: pass 0, refuted 2, unknown 0, incomplete 0, error 0: OK",
          "exit 0"]),
    ("existsMessage", existsMessage, s!"#obligations 1\n{exists_}\n",
      listed exists_ "❌ fail" "refuted (expected refuted or unknown) ok" refutedOne 0)]
  for (name, text, sites, expected) in roundTrips do
    let got ← verify dir name text sites [] (exact := true)
    unless got == expected do
      failures := failures.push s!"{name}:\n  got {got}\n  expected {expected}"
  -- A procedure no conversion wrote, whose head and latch hold a `!` that names no procedure: the
  -- attribution shows them as they are (the converted ones within their procedure, above).
  let raw ← verifyCore dir "foreignBang" foreignBang "p\tphase!head\t0\tinv\tsource\n"
    "#obligations 3\n"
  let expected := ["DIRECT_RESULTS 3",
    s!"RESULT {elim}entry_phase!head_0: ✅ pass",
    "RESULT inv: ✅ pass",
    s!"RESULT {elim}maintain_phase!head_retry!body_0: ✅ pass",
    s!"INVARIANT {elim}entry_phase!head_0: entry of inv (source) at p phase!head",
    s!"INVARIANT {elim}maintain_phase!head_retry!body_0: maintained from retry!body of inv (source) at p phase!head",
    "SITES 3 obligations of 3 pinned: OK",
    "exit 0"]
  unless raw == expected do
    failures := failures.push s!"foreignBang:\n  got {raw}\n  expected {expected}"
  let total := cases.length + 7 + roundTrips.length
  IO.println s!"DynCoreVerifyTest: {total - failures.size}/{total} cases"
  unless failures.isEmpty do
    for f in failures do IO.println f
    throw <| IO.userError s!"DynCoreVerifyTest: {failures.size} failure(s)"

end Strata.Dyn.DynCoreVerifyTest
