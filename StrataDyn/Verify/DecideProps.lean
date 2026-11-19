/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Decide

set_option autoImplicit false

/-!
# Deciding a verification run: properties

* `decision_eq_proved_iff`, the top-level statement: a run's decision is "proved" exactly when no
  stage refused the program or stopped; every clause check that ran passed; the verifier reported
  at least one obligation and proved each one; the lowering approximated nothing; and every rule
  that an earlier pass left unchecked is covered.
* `shapeFailure?_eq_none_iff`: no clause check failed exactly when every one passed.
* `exitCode_eq_zero_iff`: the exit status is 0 exactly for "proved".
* `Outcome.decision_eq_proved_iff`: an outcome gives the decision "proved" exactly when it is
  `Outcome.proved`.

The definitions are in `Decide.lean`: `Outcome.of`, `Outcome.decision`, `RunResult.shapeFailure?`,
and in `Result.lean`: `RunResult`, `ShapeCheck`, `Obligation`.
-/

namespace Strata.Dyn.Verify

public section

/-- An outcome gives the decision "proved" exactly when it is `Outcome.proved`. -/
theorem Outcome.decision_eq_proved_iff (o : Outcome) : o.decision = .proved ↔ o = .proved := by
  cases o <;> simp [Outcome.decision]

/-- A run has no failed clause check exactly when every one of its clause checks passed. -/
theorem shapeFailure?_eq_none_iff (r : RunResult) :
    r.shapeFailure? = none ↔ ∀ c ∈ r.shapeChecks, c.result = .passed := by
  unfold RunResult.shapeFailure?
  rw [Array.findSome?_eq_none_iff]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rcases c with ⟨_, _ | ⟨_, _⟩⟩ <;> simp

/-- `Outcome.of` gives `.proved` exactly when every test of its chain lets the run through. Each
test is split on its own, so the proof grows linearly with the chain. -/
private theorem of_eq_proved_iff_bool (r : RunResult) :
    Outcome.of r = .proved ↔
      r.refusals.isEmpty = true ∧ r.shapeFailure? = none ∧ r.incomplete = none ∧
      r.obligations.isEmpty = false ∧ r.obligations.any (·.verdict != .proved) = false ∧
      r.approximations.isEmpty = true ∧ r.uncoveredRules.isEmpty = true := by
  unfold Outcome.of
  cases r.refusals.isEmpty <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, false_and, true_and]
  cases r.shapeFailure? <;> simp only [reduceCtorEq, false_and, true_and]
  cases r.incomplete <;> simp only [reduceCtorEq, false_and, true_and]
  cases r.obligations.isEmpty <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    reduceCtorEq, false_and, true_and]
  cases r.obligations.any (·.verdict != .proved) <;> simp only [Bool.false_eq_true, ite_false,
    ite_true, reduceCtorEq, false_and, true_and]
  cases r.approximations.isEmpty <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, false_and, true_and]
  cases r.uncoveredRules.isEmpty <;> simp

/-- **The decision of a run.** `Outcome.of r` gives "proved" exactly when there is no refusal; every
clause check of `r` passed (an empty array passes: the decision doesn't know which properties need
a clause check); every stage finished; the verifier reported at least one obligation and proved each
one; the lowering approximated nothing; and no rule that an earlier pass left unchecked is left
uncovered. -/
theorem decision_eq_proved_iff (r : RunResult) :
    (Outcome.of r).decision = .proved ↔
      r.refusals = #[] ∧ (∀ c ∈ r.shapeChecks, c.result = .passed) ∧ r.incomplete = none ∧
      r.obligations ≠ #[] ∧ (∀ o ∈ r.obligations, o.verdict = .proved) ∧
      r.approximations = #[] ∧ r.uncoveredRules = #[] := by
  rw [Outcome.decision_eq_proved_iff, of_eq_proved_iff_bool, shapeFailure?_eq_none_iff]
  simp only [Array.isEmpty_iff, Array.isEmpty_eq_false_iff, Array.any_eq_false', Bool.not_eq_true,
    bne_eq_false_iff_eq]

/-- The exit status of a run's decision is 0 exactly when the decision is "proved". -/
theorem exitCode_eq_zero_iff (d : Decision) : d.exitCode = 0 ↔ d = .proved := by
  cases d <;> decide

end -- public section

end Strata.Dyn.Verify
