/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.DecideProps
meta import StrataDyn.Verify.Decide

set_option autoImplicit false

/-! # The decision of a verification run

One run per step of `Outcome.of`, checked for the step that fires, and one run per pair of adjacent
steps with both conditions present, checked for the earlier step; then the decisions, their texts
and exit codes. -/

namespace Strata.Dyn.Verify.DecideTest

open Strata.Dyn.Verify

/-! ## Runs -/

/-- A proved obligation. -/
def good : Obligation := { id := "o1", kind := .precondition, verdict := .proved }

/-- An escape goal, `assert false`, proved. -/
def escapeGoal : Obligation := { id := "o2", kind := .escape, verdict := .proved }

/-- A run with everything in order. -/
def clean : RunResult := { obligations := #[good, escapeGoal] }

def stopped : Incomplete := { stage := "lowering", why := .missing }
def passedCheck : ShapeCheck := { tag := "read-only", result := .passed }
def taskFailure : ShapeCheck :=
  { tag := "read-only", result := .failed .task "the clause is not a requires" }
def generatedFailure : ShapeCheck :=
  { tag := "complete-listings", result := .failed .generated "a read function has no form" }
def refusal : Refusal := { stage := "translate", message := "unsupported" }
def approx : Approximation := { description := "havoc of a call's result" }
/-- A rule that an earlier pass left unchecked in the module `__main__`. -/
def nanKey : UncoveredRule := { module := "__main__", rule := "nan-key" }

#guard Outcome.of clean == .proved

/-! ### One step at a time -/

#guard Outcome.of { clean with refusals := #[refusal] } == .refused
-- A failed clause check names its property and where the failing clause's module comes from.
#guard Outcome.of { clean with shapeChecks := #[taskFailure] } ==
  .shapeInvalid { tag := "read-only", origin := .task, message := "the clause is not a requires" }
#guard Outcome.of { clean with shapeChecks := #[passedCheck, generatedFailure] } ==
  .shapeInvalid { tag := "complete-listings", origin := .generated, message := "a read function has no form" }
-- With two failed checks, the first one is named.
#guard Outcome.of { clean with shapeChecks := #[generatedFailure, taskFailure] } ==
  .shapeInvalid { tag := "complete-listings", origin := .generated, message := "a read function has no form" }
-- Passed checks, or none, let the run through.
#guard Outcome.of { clean with shapeChecks := #[passedCheck] } == .proved
#guard Outcome.of { clean with shapeChecks := #[passedCheck, { passedCheck with tag := "complete-listings" }] }
  == .proved
#guard Outcome.of { clean with incomplete := some stopped } == .incomplete stopped
#guard Outcome.of { clean with incomplete := some { stage := "verifier", why := .budget } }
  == .incomplete { stage := "verifier", why := .budget }
#guard Outcome.of { clean with obligations := #[] } == .noObligation
#guard Outcome.of { clean with obligations := #[{ good with verdict := .cannotVerify }] } == .notProved
#guard Outcome.of { clean with obligations := #[good, { escapeGoal with verdict := .unknown }] }
  == .notProved
#guard Outcome.of { clean with approximations := #[approx] } == .approximated
#guard Outcome.of { clean with uncoveredRules := #[nanKey] } == .uncheckedRule
-- One rule left unchecked in another module blocks as well.
#guard Outcome.of { clean with uncoveredRules := #[{ nanKey with module := "helpers" }] } == .uncheckedRule

/-! ### Adjacent steps together: the earlier one fires -/

/-- `clean` with `good` not proved. -/
def unprovedRun : RunResult := { clean with obligations := #[{ good with verdict := .cannotVerify }] }

#guard Outcome.of { clean with refusals := #[refusal], incomplete := some stopped } == .refused
#guard Outcome.of { clean with refusals := #[refusal], shapeChecks := #[taskFailure] } == .refused
-- A failed clause check outranks a later stage that is missing.
#guard Outcome.of { clean with shapeChecks := #[taskFailure], incomplete := some stopped } ==
  .shapeInvalid { tag := "read-only", origin := .task, message := "the clause is not a requires" }
#guard Outcome.of { clean with incomplete := some stopped, obligations := #[] } == .incomplete stopped
#guard Outcome.of { clean with obligations := #[], approximations := #[approx] } == .noObligation
#guard Outcome.of { unprovedRun with approximations := #[approx] } == .notProved
#guard Outcome.of { clean with approximations := #[approx], uncoveredRules := #[nanKey] }
  == .approximated

/-! ## Decisions -/

#guard Outcome.proved.decision == .proved
#guard Outcome.refused.decision == .refused
#guard (Outcome.shapeInvalid { tag := "read-only", origin := .task, message := "m" }).decision == .noVerdict
#guard (Outcome.shapeInvalid { tag := "read-only", origin := .generated, message := "m" }).decision
  == .noVerdict
#guard (Outcome.incomplete stopped).decision == .noVerdict
#guard Outcome.noObligation.decision == .noVerdict
#guard Outcome.notProved.decision == .unproved
#guard Outcome.approximated.decision == .unproved
#guard Outcome.uncheckedRule.decision == .unproved

#guard Decision.proved.exitCode == 0
#guard Decision.unproved.exitCode == 1
#guard Decision.refused.exitCode == 1
#guard Decision.noVerdict.exitCode == 1

#guard Decision.proved.text == "proved"
#guard Decision.unproved.text == "unproved"
#guard Decision.refused.text == "refused"
#guard Decision.noVerdict.text == "no-verdict"

end Strata.Dyn.Verify.DecideTest
