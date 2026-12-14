/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Run

set_option autoImplicit false

/-!
# Properties of the trace's printer

* `escapeLine_injective`: two different texts never give the same escaped line.
* `escapeLine_no_line_break`: an escaped line holds no line break.

Together they say that an exception's text, written on its outcome line by `escapeLine`, stays on
that line, and that, once the type's name is known, the line gives back the text exactly.
-/

namespace StrataPython.Dyn.Sem

/-- `escapeChar c` is a backslash pair for a backslash, a backslash and `n` for a line break, and
`[c]` for any other character. -/
private theorem escapeChar_cases (c : Char) :
    (c = '\\' ∧ escapeChar c = ['\\', '\\']) ∨ (c = '\n' ∧ escapeChar c = ['\\', 'n']) ∨
      (c ≠ '\\' ∧ c ≠ '\n' ∧ escapeChar c = [c]) := by
  unfold escapeChar
  by_cases a : c = '\\' <;> by_cases b : c = '\n' <;> simp_all

/-- Escaping each character of two lists gives the same list only when the lists are equal. By
induction on the lists: no character's code is empty, and the codes of two different characters
differ in their first or their second character. -/
private theorem flatMap_escapeChar_injective :
    ∀ {l₁ l₂ : List Char}, l₁.flatMap escapeChar = l₂.flatMap escapeChar → l₁ = l₂
  | [], [], _ => rfl
  | [], c :: _, h => by
    rcases escapeChar_cases c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> simp [e] at h
  | c :: _, [], h => by
    rcases escapeChar_cases c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> simp [e] at h
  | c₁ :: r₁, c₂ :: r₂, h => by
    simp only [List.flatMap_cons] at h
    have hc : c₁ = c₂ ∧ r₁.flatMap escapeChar = r₂.flatMap escapeChar := by
      rcases escapeChar_cases c₁ with ⟨a₁, e₁⟩ | ⟨a₁, e₁⟩ | ⟨a₁, b₁, e₁⟩ <;>
        rcases escapeChar_cases c₂ with ⟨a₂, e₂⟩ | ⟨a₂, e₂⟩ | ⟨a₂, b₂, e₂⟩ <;>
        rw [e₁, e₂] at h <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at h <;>
        subst_vars <;> simp_all
      all_goals exact absurd h.1.symm a₂
    rw [hc.1, flatMap_escapeChar_injective hc.2]

/-- Two texts whose escaped lines are equal are equal: the escape loses nothing, so two outcome
lines for exceptions of the same type agree only when the exceptions' texts do. -/
public theorem escapeLine_injective {s t : String} (h : escapeLine s = escapeLine t) : s = t := by
  unfold escapeLine at h
  have hl := congrArg String.toList h
  simp only [String.toList_ofList] at hl
  exact String.toList_inj.mp (flatMap_escapeChar_injective hl)

/-- An escaped line holds no line break, so a text can't start a line of its own, such as a
section's header. -/
public theorem escapeLine_no_line_break (s : String) : '\n' ∉ (escapeLine s).toList := by
  simp only [escapeLine, String.toList_ofList, List.mem_flatMap, not_exists, not_and]
  intro c _
  rcases escapeChar_cases c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, b, e⟩ <;> simp_all
  exact fun h => b h.symm

end StrataPython.Dyn.Sem
