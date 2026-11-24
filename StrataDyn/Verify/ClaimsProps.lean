/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Claims

set_option autoImplicit false

/-!
# The properties that a proved run claims: properties

* `claimed_backed`, the top-level statement: a property that a summary claims comes from a proved run
  under a profile that `Profile.problem` doesn't refuse, and is a property of that profile; if it has
  the shape `deny` or `requires`, a clause check of its tag passed in the run, and the profile has the
  trusted entry that it rests on.
* `Profile.unique_of_problem_eq_none`: a profile that `Profile.problem` doesn't refuse names each tag,
  each report id and each trusted id once.
* `firstRepeated_eq_none_iff`: `firstRepeated` finds no string exactly when the list has no repeat.
* `claimed_trusted_listed`: that trusted entry is among the summary's trusted entries, which a report
  lists.
* `Shape.trustedEntry?_eq_none_iff`: only the shape `escape` rests on no trusted entry.
* `Summary.of_decision`: a summary's decision is `Outcome.of`'s, except "no verdict" for a run that
  `Outcome.of` proves under a profile that `Profile.problem` refuses; nothing else decides it.
* `Summary.of_decision_eq_proved_iff`: a summary's decision is "proved" exactly when
  `Profile.problem` doesn't refuse the profile and `Outcome.of` proves the run, whose conditions
  `decision_eq_proved_iff` (`DecideProps.lean`) lists.
* `Summary.of_trusted`: a summary lists trusted entries only for a proved run: the profile's, then
  the front end's own.

The definitions are in `Claims.lean`: `Summary.of`, `claimsOf`, `Property.claimed`,
`RunResult.shapePassed`, `Profile.hasTrusted`, `Profile.problem`, `firstRepeated`,
`Shape.trustedEntry?`.
-/

namespace Strata.Dyn.Verify

public section

/-- Only the shape `escape` rests on no trusted entry; `deny` and `requires` each name one. -/
theorem Shape.trustedEntry?_eq_none_iff (s : Shape) : s.trustedEntry? = none ↔ s = .escape := by
  cases s <;> simp [Shape.trustedEntry?]

/-- A summary's decision is the one that `Outcome.of` gives the run, except "no verdict" for a run
that `Outcome.of` proves under a profile that `Profile.problem` refuses. -/
theorem Summary.of_decision (p : Profile) (own : List TrustedEntry) (r : RunResult) :
    (Summary.of p own r).decision =
      if (Outcome.of r).decision = .proved ∧ p.problem ≠ none then .noVerdict
      else (Outcome.of r).decision := by
  unfold Summary.of Summary.decision
  dsimp only
  by_cases hd : (Outcome.of r).decision = .proved
  · simp only [hd, ↓reduceIte, true_and]
    cases p.problem
    · simp [hd]
    · simp [Outcome.decision]
  · simp [hd]

/-- **A summary is proved only under a usable profile.** The decision of the summary of run `r` under
profile `p` is "proved" exactly when `Profile.problem` doesn't refuse `p` and `Outcome.of` gives `r`
the decision "proved". -/
theorem Summary.of_decision_eq_proved_iff (p : Profile) (own : List TrustedEntry) (r : RunResult) :
    (Summary.of p own r).decision = .proved ↔
      p.problem = none ∧ (Outcome.of r).decision = .proved := by
  rw [Summary.of_decision]
  by_cases hd : (Outcome.of r).decision = .proved <;> by_cases h : p.problem = none <;> simp [hd, h]

/-- A summary lists the profile's trusted entries and then `own` for a proved run under a profile
that `Profile.problem` doesn't refuse, and none for any other run. -/
theorem Summary.of_trusted (p : Profile) (own : List TrustedEntry) (r : RunResult) :
    (Summary.of p own r).trusted =
      if (Outcome.of r).decision = .proved ∧ p.problem = none then p.trusted ++ own else [] := by
  unfold Summary.of
  dsimp only
  by_cases hd : (Outcome.of r).decision = .proved
  · simp only [hd, ↓reduceIte, true_and]
    cases p.problem <;> simp
  · simp [hd]

/-- **Every claim is backed.** A property `q` that the summary of run `r` under profile `p` claims
comes from a proved run, under a profile `p` that `Profile.problem` doesn't refuse, which names each
tag and each report id once; and `q` is a property of `p`. If `q` rests on a trusted entry `e`, i.e.
it has the shape `deny` or `requires`, then a clause check of `q`'s tag passed in `r`, and `p` has a
trusted entry with id `e`. -/
theorem claimed_backed (p : Profile) (own : List TrustedEntry) (r : RunResult) (q : Property)
    (hq : q ∈ (Summary.of p own r).claims) :
    (Outcome.of r).decision = .proved ∧ p.problem = none ∧ q ∈ p.properties ∧
      ∀ e ∈ q.shape.trustedEntry?,
        (∃ c ∈ r.shapeChecks, c.tag = q.tag ∧ c.result = .passed) ∧ ∃ t ∈ p.trusted, t.id = e := by
  unfold Summary.of at hq
  dsimp only at hq
  split at hq
  · rename_i hd
    split at hq
    · cases hq
    rename_i hp
    unfold claimsOf at hq
    rw [List.mem_filter] at hq
    obtain ⟨hmem, hcl⟩ := hq
    refine ⟨hd, hp, hmem, fun e he => ?_⟩
    rw [Option.mem_def] at he
    simp only [Property.claimed, he, RunResult.shapePassed, Profile.hasTrusted, Bool.and_eq_true,
      Array.any_eq_true', List.any_eq_true, beq_iff_eq] at hcl
    exact hcl
  · cases hq

/-- **A claim's trusted entry is listed.** For a property `q` that the summary claims and that rests
on the trusted entry `e`, the summary's trusted entries, which a report lists, include one with id
`e`. -/
theorem claimed_trusted_listed (p : Profile) (own : List TrustedEntry) (r : RunResult)
    (q : Property) (hq : q ∈ (Summary.of p own r).claims) (e : String)
    (he : e ∈ q.shape.trustedEntry?) : ∃ t ∈ (Summary.of p own r).trusted, t.id = e := by
  obtain ⟨hd, hp, -, hb⟩ := claimed_backed p own r q hq
  obtain ⟨-, t, ht, hid⟩ := hb e he
  simp only [Summary.of_trusted, hd, hp, and_self, ↓reduceIte]
  exact ⟨t, List.mem_append_left _ ht, hid⟩

/-- `firstRepeated xs seen` finds no string exactly when `xs` has no repeats and no element of
`seen`. By induction on `xs`. -/
theorem firstRepeated_eq_none_iff (xs : List String) (seen : Std.HashSet String) :
    firstRepeated xs seen = none ↔ xs.Nodup ∧ ∀ x ∈ xs, seen.contains x = false := by
  induction xs generalizing seen with
  | nil => simp [firstRepeated]
  | cons x xs ih =>
    unfold firstRepeated
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hall
      simp [hall x List.mem_cons_self] at hx
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ih, Std.HashSet.contains_insert,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.nodup_cons, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨hnd, hall⟩
        exact ⟨⟨fun hm => (hall x hm).1 rfl, hnd⟩, trivial, fun y hy => (hall y hy).2⟩
      · rintro ⟨⟨hnx, hnd⟩, -, hall⟩
        exact ⟨hnd, fun y hy => ⟨fun h => hnx (h ▸ hy), hall y hy⟩⟩

/-- **Unique names.** A profile that `Profile.problem` doesn't refuse names each tag, each report id
and each trusted id once. By the steps of `Profile.problem` that look for a repeat. -/
theorem Profile.unique_of_problem_eq_none (p : Profile) (h : p.problem = none) :
    (p.properties.map (·.tag)).Nodup ∧ (p.properties.map (·.id)).Nodup ∧
      (p.trusted.map (·.id)).Nodup := by
  unfold Profile.problem at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hTags
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hIds
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i hTrusted
  refine ⟨?_, ?_, ?_⟩
  · exact ((firstRepeated_eq_none_iff _ _).1 (Option.eq_none_iff_forall_ne_some.2 hTags)).1
  · exact ((firstRepeated_eq_none_iff _ _).1 (Option.eq_none_iff_forall_ne_some.2 hIds)).1
  · exact ((firstRepeated_eq_none_iff _ _).1 (Option.eq_none_iff_forall_ne_some.2 hTrusted)).1

end -- public section

end Strata.Dyn.Verify
