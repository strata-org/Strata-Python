/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Result

set_option autoImplicit false

/-!
# Deciding a verification run

`Outcome.of` decides a `RunResult` in a fixed order, and `Outcome.decision` gives the decision that
a report prints. A run is proved only when no stage refused the program or stopped; every clause
check that ran passed; the verifier reported at least one obligation and proved each one; the
lowering approximated nothing; and every rule that an earlier pass left unchecked is covered.
`decision_eq_proved_iff` in `DecideProps.lean` states this.
-/

namespace Strata.Dyn.Verify

public section

@[expose] section

/-- What a report says about a run. -/
inductive Decision where
  | proved
  | unproved
  | refused
  | noVerdict
  deriving DecidableEq, Repr, Inhabited

/-- The decision as a report prints it. -/
def Decision.text : Decision → String
  | .proved => "proved"
  | .unproved => "unproved"
  | .refused => "refused"
  | .noVerdict => "no-verdict"

/-- The exit status of a command that reports `d`: 0 only for a proved run. -/
def Decision.exitCode : Decision → UInt32
  | .proved => 0
  | _ => 1

/-- Why a run got its decision: the first step of `Outcome.of` that applies. -/
inductive Outcome where
  /-- A stage refused the program. -/
  | refused
  /-- A property's clauses don't have its shape: the first clause check that failed. -/
  | shapeInvalid (f : ShapeFailure)
  /-- A stage didn't finish. -/
  | incomplete (i : Incomplete)
  /-- The verifier had no obligation to check. -/
  | noObligation
  /-- An obligation isn't proved: it can't be verified, or its verdict is unknown. -/
  | notProved
  /-- The lowering approximated an instruction. -/
  | approximated
  /-- An earlier pass left a rule unchecked that nothing covers. -/
  | uncheckedRule
  | proved
  deriving DecidableEq, Repr, Inhabited

/-- The decision that an outcome gives. -/
def Outcome.decision : Outcome → Decision
  | .refused => .refused
  | .shapeInvalid _ | .incomplete _ | .noObligation => .noVerdict
  | .notProved | .approximated | .uncheckedRule => .unproved
  | .proved => .proved

/-- The first clause check of `r` that failed, with its property's tag. -/
def RunResult.shapeFailure? (r : RunResult) : Option ShapeFailure :=
  r.shapeChecks.findSome? fun c => match c.result with
    | .passed => none
    | .failed origin message => some { tag := c.tag, origin, message }

/-- The outcome of a run: the first of these that applies. A failed clause check comes right after
the refusals, before a stage that didn't finish: a run may go on after the check, and the check's
failure, not a later stage that is missing, says why the run has no verdict. -/
def Outcome.of (r : RunResult) : Outcome :=
  if !r.refusals.isEmpty then .refused
  else match r.shapeFailure? with
  | some f => .shapeInvalid f
  | none =>
  match r.incomplete with
  | some i => .incomplete i
  | none =>
    if r.obligations.isEmpty then .noObligation
    else if r.obligations.any (·.verdict != .proved) then .notProved
    else if !r.approximations.isEmpty then .approximated
    else if !r.uncoveredRules.isEmpty then .uncheckedRule
    else .proved

end

end -- public section

end Strata.Dyn.Verify
