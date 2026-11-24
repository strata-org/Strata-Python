/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Request

set_option autoImplicit false

/-!
# The runtime names that the request accepts

* `runtimeNameProblem_eq_none`: a runtime name that `runtimeNameProblem` accepts is a relative path
  of non-empty parts, none of them `.` or `..`, written with the allowed characters only. So the
  runtime's folder, the name under the folder of the runtimes, can't be outside it by its name.
-/

namespace StrataPython.Dyn.Verify

public section

/-- When `runtimeNameProblem` finds no problem with the runtime name `name`, the name isn't empty,
each of its characters is allowed (`isRuntimeNameChar`), it doesn't start with `/`, and every part
between its slashes is neither empty, nor `.`, nor `..`. -/
theorem runtimeNameProblem_eq_none (name : String) (h : runtimeNameProblem name = none) :
    name ≠ "" ∧ (∀ c ∈ name.toList, isRuntimeNameChar c = true) ∧ ¬ name.startsWith "/" ∧
      ∀ p ∈ name.splitOn "/", p ≠ "" ∧ p ≠ "." ∧ p ≠ ".." := by
  unfold runtimeNameProblem at h
  split at h
  · simp at h
  · rename_i hne
    split at h
    · simp at h
    · rename_i hc
      split at h
      · simp at h
      · rename_i hs
        simp only at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i hEmpty hDot hDots
              refine ⟨by simpa using hne, ?_, by simpa using hs, ?_⟩
              · intro c hmem
                cases hf : name.toList.find? (fun c => !isRuntimeNameChar c) with
                | none => simpa using List.find?_eq_none.mp hf c hmem
                | some d => simp [hf] at hc
              · intro p hp
                simp only [List.contains_iff_mem] at hEmpty hDot hDots
                exact ⟨fun e => hEmpty (e ▸ hp), fun e => hDot (e ▸ hp), fun e => hDots (e ▸ hp)⟩

end

end StrataPython.Dyn.Verify
