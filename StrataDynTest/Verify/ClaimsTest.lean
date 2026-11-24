/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.ClaimsProps
meta import StrataDyn.Verify.Claims

set_option autoImplicit false

/-! # The properties that a proved run claims

A profile with the three shapes; each profile that `Profile.problem` refuses; the tag of a clause and
the property it gets; the claims of proved runs with and without a passing clause check and the
trusted entry; profiles that `Profile.problem` refuses, which claim nothing; a tag that isn't its
property's report id; the summary of a run that isn't proved; the decision and claims of runs whose
fields for the reader are erased. -/

namespace Strata.Dyn.Verify.ClaimsTest

open Strata.Dyn.Verify

/-! ## A profile -/

def escapes : Property := { tag := "no-exception-escapes", id := "no-exception-escapes", shape := .escape }
def readOnly : Property := { tag := "read-only", id := "read-only", shape := .deny "aws-reads" (some "write") }
def forms : String :=
  "def _pyhard_read(page):\n    assert \"Token\" not in page, \"complete-listings: one page\"\n"
def listings : Property :=
  { tag := "complete-listings", id := "complete-listings", shape := .requires "listing-reads" forms }
def awsReads : TrustedEntry := .text "aws-reads" "Every operation that may write has a model that requires False."
def listingReads : TrustedEntry := .text "listing-reads" "An answer without Token lists everything."
def generated : ModuleEntry :=
  { module := "_pyhard_aws", defaultProperty := "no-exception-escapes",
    displayNames := [("_pyhard_read", "dynamodb ListTables answer")] }

def demo : Profile :=
  { properties := [escapes, readOnly, listings], modules := [generated], trusted := [awsReads, listingReads] }

#guard demo.problem == none
-- Without module entries, only the properties and the trusted entries are checked.
#guard { demo with modules := [] }.problem == none
#guard demo.escape? == some escapes
#guard demo.reportId? "read-only" == some "read-only"
#guard demo.reportId? "F4" == none
#guard escapes.shape.holds == "every run"
#guard readOnly.shape.holds == "every run"
#guard listings.shape.holds == "every run"
#guard escapes.shape.trustedEntry? == none
#guard readOnly.shape.trustedEntry? == some "aws-reads"
#guard listings.shape.trustedEntry? == some "listing-reads"

/-! ## The profiles that `Profile.problem` refuses -/

/-- `demo` with properties `qs`. -/
def withProps (qs : List Property) : Profile := { demo with properties := qs }

-- A tag that no clause's tag can equal.
#guard (withProps [escapes, { readOnly with tag := "" }, listings]).problem ==
  some "the tag '' is empty or holds ':', so no clause can have it"
#guard (withProps [escapes, { readOnly with tag := "read:only" }, listings]).problem ==
  some "the tag 'read:only' is empty or holds ':', so no clause can have it"
-- A tag twice, and a tag that starts with another one.
#guard (withProps [escapes, readOnly, { listings with tag := "read-only" }]).problem ==
  some "the profile names the tag 'read-only' twice"
#guard (withProps [escapes, readOnly, { listings with tag := "read-only-x" }]).problem ==
  some "the tag 'read-only-x' starts with the tag 'read-only'"
#guard (withProps [escapes, { readOnly with tag := "read-only-x" }, { listings with tag := "read-only" }]).problem ==
  some "the tag 'read-only-x' starts with the tag 'read-only'"
-- A report id twice.
#guard (withProps [escapes, readOnly, { listings with id := "read-only" }]).problem ==
  some "the profile names the report id 'read-only' twice"
-- No escape property, or two.
#guard ({ demo with properties := [readOnly, listings], modules := [] } : Profile).problem ==
  some "no property has the shape escape"
#guard (withProps [escapes, readOnly, { listings with shape := .escape }]).problem ==
  some "the properties 'no-exception-escapes', 'complete-listings' all have the shape escape"
-- A trusted id twice.
#guard ({ demo with trusted := [awsReads, listingReads, awsReads] } : Profile).problem ==
  some "the profile names the trusted entry 'aws-reads' twice"
-- A `deny` or `requires` property whose trusted entry the profile doesn't have.
#guard ({ demo with trusted := [listingReads] } : Profile).problem ==
  some "the property 'read-only' rests on the trusted entry 'aws-reads', which the profile doesn't have"
#guard (withProps [escapes, readOnly, { listings with shape := .requires "listings" forms }]).problem ==
  some "the property 'complete-listings' rests on the trusted entry 'listings', which the profile doesn't have"
-- A `requires` property without clause forms.
#guard (withProps [escapes, readOnly, { listings with shape := .requires "listing-reads" "" }]).problem ==
  some "the property 'complete-listings' has the shape requires but no clause forms"
#guard (withProps [escapes, readOnly, { listings with shape := .requires "listing-reads" " \n" }]).problem ==
  some "the property 'complete-listings' has the shape requires but no clause forms"
-- A module twice, and a module's default property that isn't the escape property.
#guard ({ demo with modules := [generated, generated] } : Profile).problem ==
  some "the profile names the module '_pyhard_aws' twice"
#guard ({ demo with modules := [{ generated with defaultProperty := "read-only" }] } : Profile).problem ==
  some "the default property 'read-only' of the module '_pyhard_aws' is not the escape property"
#guard ({ demo with modules := [{ generated with defaultProperty := "F1" }] } : Profile).problem ==
  some "the default property 'F1' of the module '_pyhard_aws' is not the escape property"

-- The helpers: the first repeat, and a tag that starts with another, whatever their places.
#guard firstRepeated ["a", "b", "a", "b"] == some "a"
#guard firstRepeated ["a", "b"] == none
#guard prefixPair ["b", "ab", "a"] == some ("ab", "a")
-- "a!" sorts between "a" and "a-b": the neighbour of "a" is enough.
#guard prefixPair ["a-b", "x", "a!", "a"] == some ("a!", "a")
#guard prefixPair ["no-exception-escapes", "read-only", "complete-listings"] == none
#guard prefixPair [] == none

/-! ## Tags and the properties of clauses -/

#guard demo.tagOf? "read-only: this operation writes" == some "read-only"
#guard demo.tagOf? "complete-listings: a: b" == some "complete-listings"
-- The text before the first ":" must be a tag, whole.
#guard demo.tagOf? "read-only-x: y" == none
#guard demo.tagOf? " read-only: y" == none
#guard demo.tagOf? "F3a: every page is read" == none
#guard demo.tagOf? "schema of return type of 'f': []" == none
-- A message without ":" has no tag.
#guard demo.tagOf? "read-only" == none
-- A clause of a model module, of either origin, gets its tag, or the escape property; a model of the
-- task needs no module entry for it.
#guard demo.clauseProperty (some .generated) "read-only: this operation writes" == some "read-only"
#guard demo.clauseProperty (some .task) "read-only: this operation writes" == some "read-only"
#guard ({ demo with modules := [] } : Profile).clauseProperty (some .task) "complete-listings: x" ==
  some "complete-listings"
#guard demo.clauseProperty (some .generated) "schema of return type of 'f': []" == some "no-exception-escapes"
#guard demo.clauseProperty (some .task) "read-only-x: y" == some "no-exception-escapes"
-- The program's own text names no property.
#guard demo.clauseProperty none "read-only: this operation writes" == none

/-! ## Claims -/

def ob : Obligation := { id := "o1", kind := .precondition, verdict := .proved }
def goal : Obligation := { id := "o2", kind := .escape, verdict := .proved }
def passed (t : String) : ShapeCheck := { tag := t, result := .passed }

/-- A proved run whose clause checks are `cs`. -/
def provedRun (cs : Array ShapeCheck) : RunResult :=
  { shapeChecks := cs, obligations := #[ob, goal] }

def own : List TrustedEntry := [.text "verifier" "The verifier is sound.", .fromStage "faithful-models" "admission"]

/-- The ids of the properties that run `r` claims under profile `p`. -/
def claimed (p : Profile) (r : RunResult) : List String :=
  (Summary.of p own r).claims.map (·.id)

#guard (Summary.of demo own (provedRun #[passed "read-only", passed "complete-listings"])).decision == .proved
#guard claimed demo (provedRun #[passed "read-only", passed "complete-listings"]) ==
  ["no-exception-escapes", "read-only", "complete-listings"]
-- The clause checks' order doesn't matter; the profile's order is kept.
#guard claimed demo (provedRun #[passed "complete-listings", passed "read-only"]) ==
  ["no-exception-escapes", "read-only", "complete-listings"]
-- Without a clause check of its tag, a `deny` or `requires` property isn't claimed; the escape
-- property needs none.
#guard claimed demo (provedRun #[passed "read-only"]) == ["no-exception-escapes", "read-only"]
#guard claimed demo (provedRun #[]) == ["no-exception-escapes"]
#guard claimed demo (provedRun #[passed "read-only-x", passed "listings"]) == ["no-exception-escapes"]
-- A failed clause check gives no verdict, and no claim.
def failedCheck : ShapeCheck := { tag := "complete-listings", result := .failed .generated "no form for _pyhard_read" }
#guard (Summary.of demo own (provedRun #[passed "read-only", failedCheck])).decision == .noVerdict
#guard claimed demo (provedRun #[passed "read-only", failedCheck]) == []
-- Under a profile that `Profile.problem` refuses, a proved run whose clause checks all passed has no
-- verdict, at the stage "profile", claims nothing and lists no trusted entry, whatever the profile's
-- trusted entries.
def unchecked : Profile := { demo with trusted := [awsReads] }
#guard unchecked.problem == some
  "the property 'complete-listings' rests on the trusted entry 'listing-reads', which the profile doesn't have"
#guard (Summary.of unchecked own (provedRun #[passed "read-only", passed "complete-listings"])).decision == .noVerdict
#guard (Summary.of unchecked own (provedRun #[passed "read-only", passed "complete-listings"])).outcome ==
  .incomplete { stage := "profile", why := .invalidSetup (unchecked.problem.getD "") }
#guard (Summary.of { demo with trusted := [] } own (provedRun #[passed "read-only", passed "complete-listings"])).decision
  == .noVerdict
#guard (Summary.of { demo with trusted := [] } [] (provedRun #[])).trusted == []
-- A run that isn't proved keeps its own decision and reason: a refused run stays refused.
#guard (Summary.of unchecked own { provedRun #[] with refusals := #[{ stage := "translate", message := "x" }] }).outcome
  == .refused
#guard claimed unchecked (provedRun #[passed "read-only", passed "complete-listings"]) == []
#guard (Summary.of unchecked own (provedRun #[passed "read-only", passed "complete-listings"])).trusted == []
-- `Property.claimed` itself still reads the check and the trusted entry: without the entry, the
-- property isn't among `claimsOf`'s.
#guard (claimsOf unchecked (provedRun #[passed "read-only", passed "complete-listings"])).map (·.id) ==
  ["no-exception-escapes", "read-only"]
-- An escape property with the report id of a `deny` property: no claim "read-only" on a run without
-- a clause check.
def sharedId : Profile := withProps [{ escapes with id := "read-only" }, readOnly, listings]
#guard sharedId.problem == some "the profile names the report id 'read-only' twice"
#guard claimed sharedId (provedRun #[]) == []
-- A `deny` and a `requires` property with one tag, whose one passing check would back both.
def sharedTag : Profile :=
  withProps [escapes, { readOnly with tag := "t", id := "a" }, { listings with tag := "t", id := "b" }]
#guard sharedTag.problem == some "the profile names the tag 't' twice"
#guard claimed sharedTag (provedRun #[passed "t"]) == []
-- A `deny` property with an empty tag and a passing check of that tag.
def emptyTag : Profile := { demo with properties := demo.properties ++ [{ readOnly with tag := "", id := "x" }] }
#guard emptyTag.problem == some "the tag '' is empty or holds ':', so no clause can have it"
#guard claimed emptyTag (provedRun #[passed "read-only", passed "complete-listings", passed ""]) == []

-- A proved run lists the profile's trusted entries, then the front end's own; any other run none.
#guard (Summary.of demo own (provedRun #[])).trusted == [awsReads, listingReads] ++ own
#guard (Summary.of demo own { provedRun #[] with obligations := #[] }).trusted == []
#guard (Summary.of demo own { provedRun #[] with obligations := #[] }).claims == []
#guard (Summary.of demo own { provedRun #[] with obligations := #[{ ob with verdict := .cannotVerify }] }).decision
  == .unproved
#guard claimed demo { provedRun #[passed "read-only"] with obligations := #[{ ob with verdict := .unknown }] } == []

/-! ## A tag that isn't its property's report id -/

-- The clauses carry the tag "RO"; the report names the property "read-only".
-- The escape property with a tag other than its id: a model clause without a tag gets the tag, a
-- finding's property and a claim name the id.
def renamedEscape : Profile :=
  { withProps [{ escapes with tag := "NEE" }, readOnly, listings] with modules := [] }
#guard renamedEscape.problem == none
#guard renamedEscape.clauseProperty (some .task) "schema of return type of 'f': []" == some "NEE"
#guard renamedEscape.reportId? "NEE" == some "no-exception-escapes"
#guard claimed renamedEscape (provedRun #[passed "read-only", passed "complete-listings"]) ==
  ["no-exception-escapes", "read-only", "complete-listings"]

def renamed : Profile := withProps [escapes, { readOnly with tag := "RO" }, listings]
#guard renamed.problem == none
#guard renamed.tagOf? "RO: this operation writes" == some "RO"
#guard renamed.tagOf? "read-only: this operation writes" == none
#guard renamed.clauseProperty (some .task) "RO: this operation writes" == some "RO"
#guard renamed.reportId? "RO" == some "read-only"
-- The clause check of the tag backs the claim, which names the report id; a check named by the
-- report id backs nothing.
#guard claimed renamed (provedRun #[passed "RO", passed "complete-listings"]) ==
  ["no-exception-escapes", "read-only", "complete-listings"]
#guard claimed renamed (provedRun #[passed "read-only", passed "complete-listings"]) ==
  ["no-exception-escapes", "complete-listings"]
#guard Outcome.of (provedRun #[{ tag := "RO", result := .failed .task "not a requires" }, passed "complete-listings"]) ==
  .shapeInvalid { tag := "RO", origin := .task, message := "not a requires" }

/-! ## Fields for the reader decide nothing -/

/-- Run `r` with every field that is only for the reader erased: the property, clause, callee and
site of each obligation, and the rule, message and site of each refusal and
the description and site of each approximation. -/
def eraseReader (r : RunResult) : RunResult :=
  { r with
    obligations := r.obligations.map fun o =>
      { o with property := none, clause := none, callee := none, site := none }
    refusals := r.refusals.map fun f => { f with rule := none, message := "", site := none }
    approximations := r.approximations.map fun a => { a with description := "", site := none } }

def site : Site := { module := "__main__", start := 3, stop := 9 }

/-- Runs with fields for the reader set, one for each kind of decision. -/
def readerRuns : List RunResult :=
  let rich : RunResult := provedRun #[passed "read-only", passed "complete-listings"]
  let rich := { rich with obligations := rich.obligations.map fun o =>
    { o with property := some "read-only", clause := some "read-only: no", callee := some "m.f", site := some site } }
  [rich,
   { rich with obligations := rich.obligations.map fun o => { o with verdict := .cannotVerify } },
   { rich with refusals := #[{ stage := "translate", rule := some "r", message := "unsupported", site := some site }] },
   { rich with approximations := #[{ description := "a havoc", site := some site }] },
   { rich with shapeChecks := #[failedCheck] }]

#guard readerRuns.all fun r =>
  let a := Summary.of demo own r
  let b := Summary.of demo own (eraseReader r)
  a.outcome == b.outcome && a.claims == b.claims && a.trusted == b.trusted
-- The runs above cover every decision.
#guard readerRuns.map (Summary.of demo own · |>.decision) ==
  [.proved, .unproved, .refused, .unproved, .noVerdict]

end Strata.Dyn.Verify.ClaimsTest
