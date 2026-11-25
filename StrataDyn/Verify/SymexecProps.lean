/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Symexec

set_option autoImplicit false

/-!
# What the reading of Strata's results gives

`verdict_eq_proved_iff`: an obligation is proved exactly when Strata's outcome is ok and its reported
validity is unsat, whatever its solver log holds.

Definitions: `verdict` (`Symexec.lean`).
-/

namespace Strata.Dyn.Verify.Symexec

public section

/-- An obligation is proved exactly when Strata's outcome is ok and its reported validity is unsat:
no entry of the solver log, and no answer other than the reported one, proves it. -/
theorem verdict_eq_proved_iff (r : Core.VCResult) :
    verdict r = .proved ↔ ∃ o, r.outcome = .ok o ∧ o.validityProperty = .unsat := by
  unfold verdict
  cases h : r.outcome with
  | error e => simp
  | ok o =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases hv : o.validityProperty with
    | unsat => simp
    | sat m => simp
    | unknown m => simp only [reduceCtorEq, iff_false]; split <;> simp
    | err e => simp only [reduceCtorEq, iff_false]; split <;> simp

end -- public section

end Strata.Dyn.Verify.Symexec
