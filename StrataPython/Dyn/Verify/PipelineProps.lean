/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Pipeline
import StrataDyn.Verify.ClaimsProps
import StrataDyn.Verify.DecideProps

set_option autoImplicit false

/-!
# Properties of a verify run's checks

- `nameClash_eq_none_iff`: the modules that the lowering gets pass the name check exactly when no
  two of them share a name.
- `translatorFacts_false`: when the verified tree isn't the admitted tree, the facts that the
  translator takes hold no fact of a class or an expression.
- `queryLimit_pos`, `queryLimit_le`: each query of Strata's run gets at least 1 second and at most 5,
  and never more than the whole seconds left when at least 1 is left.
- `reportAndExit_fst`, `reportAndExit_snd_eq_zero_iff`: the command prints the report that
  `Run.reportText` gives, and exits with 0 exactly when that report's decision is "proved".
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn.Verify

public section

/-- The names `names` pass the name check exactly when no two are equal. -/
theorem nameClash_eq_none_iff (names : List String) : nameClash names = none ↔ names.Nodup := by
  simp [nameClash, firstRepeated_eq_none_iff]

/-- When the verified tree isn't the admitted tree, the facts that `translatorFacts` gives hold no
fact of a class or an expression, only the module's own attributes. -/
theorem translatorFacts_false (v : Admission.Verdict) :
    (translatorFacts v false).classes.isEmpty = true ∧ (translatorFacts v false).exprs.isEmpty = true := by
  unfold translatorFacts
  split <;> simp

/-- Each query of Strata's run gets a time limit of at least 1 second, whatever time is left. -/
theorem queryLimit_pos (remainingMs : Nat) : 1 ≤ queryLimit remainingMs := by
  unfold queryLimit
  omega

/-- Each query of Strata's run gets a time limit of at most 5 seconds, and, when at least 1 second
is left, of at most the whole seconds left. -/
theorem queryLimit_le (remainingMs : Nat) :
    queryLimit remainingMs ≤ 5 ∧ (1 ≤ remainingMs / 1000 → queryLimit remainingMs ≤ remainingMs / 1000) := by
  unfold queryLimit
  omega

/-- The report that the command prints for run `r` with the context `ctx` is `Run.reportText`'s. -/
theorem reportAndExit_fst (r : Run) (ctx : Context) : (r.reportAndExit ctx).1 = r.reportText ctx := rfl

/-- The command's exit status for run `r` with the context `ctx` is 0 exactly when the decision of
the report that it prints is "proved". -/
theorem reportAndExit_snd_eq_zero_iff (r : Run) (ctx : Context) :
    (r.reportAndExit ctx).2 = 0 ↔
      (reportAndDecision { ctx with sourceSha256 := r.sourceSha256 } r.result).2 = .proved :=
  exitCode_eq_zero_iff _

end -- public section

end StrataPython.Dyn.Verify
