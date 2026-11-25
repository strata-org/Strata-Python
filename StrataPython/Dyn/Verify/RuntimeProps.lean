/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Runtime

set_option autoImplicit false

/-!
# Properties of the checks of a runtime

- `argvProblem_eq_none`: a command that `argvProblem` accepts starts with `{python}`, and each of its
  other elements that holds a `/` is `{runtime}/` and a pinned file.
-/

namespace StrataPython.Dyn.Verify

public section

/-- A command that `argvProblem` accepts starts with `{python}`, and each of its other elements that
holds a `/` starts with `{runtime}/` and names a pinned file of `files` after it. -/
theorem argvProblem_eq_none (files argv : List String) (h : argvProblem files argv = none) :
    argv.head? = some "{python}" ∧ ∀ a ∈ argv.tail, a.contains '/' = true →
      a.startsWith "{runtime}/" = true ∧ files.contains (a.drop "{runtime}/".length).toString = true := by
  cases argv with
  | nil => simp [argvProblem] at h
  | cons first rest =>
    simp only [argvProblem] at h
    by_cases hfirst : first = "{python}"
    · simp only [hfirst, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨by simp [hfirst], fun a ha hslash => ?_⟩
      have hnone := List.findSome?_eq_none_iff.mp h a ha
      by_cases hpin : (a.startsWith "{runtime}/" && files.contains (a.drop "{runtime}/".length).toString) = true
      · exact Bool.and_eq_true_iff.mp hpin
      · simp only [hpin, Bool.false_eq_true, ↓reduceIte, hslash, Bool.true_or, reduceCtorEq] at hnone
    · simp [hfirst] at h

end -- public section

end StrataPython.Dyn.Verify
