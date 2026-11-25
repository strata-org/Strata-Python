/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Report
import StrataDyn.Verify.ClaimsProps
import StrataDyn.Verify.DecideProps

set_option autoImplicit false

/-!
# Properties of a verification report

`report` writes its `decision` from the summary of the run, its `findings` from `Context.notProved`
of that run, and its `claims` from the summary's claims, one per property, by the property's report
id.

- `notProved_eq_nil_of_proved`: a report whose decision is "proved" has no findings.
- `claims_nodup`: a report names no property twice among its claims.
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn.Verify

public section

/-- **A proved report has no findings.** When the summary of run `r` under profile `p` is proved,
`Context.notProved` gives no finding for `r`: a proved decision means that every obligation of `r`
was proved, and the findings are the obligations that weren't. -/
theorem notProved_eq_nil_of_proved (ctx : Context) (p : Profile) (own : List TrustedEntry)
    (r : RunResult) (h : (Summary.of p own r).decision = .proved) : ctx.notProved r = [] := by
  have hd := ((Summary.of_decision_eq_proved_iff p own r).1 h).2
  have hall := ((decision_eq_proved_iff r).1 hd).2.2.2.2.1
  have hnil : (r.obligations.filter (·.verdict != .proved)).toList = [] := by
    rw [Array.toList_filter, List.filter_eq_nil_iff]
    intro o ho
    simp [hall o (Array.mem_toList_iff.mp ho)]
  unfold Context.notProved
  simp only [hnil, List.map_nil, List.mergeSort_nil]
  rfl

/-- **No property is claimed twice.** The summary of run `r` under profile `p` claims each property
of `p` at most once, by its report id: a run that isn't proved, or a profile that `Profile.problem`
refuses, claims nothing, and otherwise the claims are some of the properties of a profile that
`Profile.problem` accepts, in its order, and such a profile names each report id once. -/
theorem claims_nodup (p : Profile) (own : List TrustedEntry) (r : RunResult) :
    ((Summary.of p own r).claims.map (·.id)).Nodup := by
  unfold Summary.of
  dsimp only
  by_cases hd : (Outcome.of r).decision = .proved
  · simp only [hd, ite_true]
    cases hp : p.problem with
    | some _ => simp
    | none =>
      simp only [claimsOf]
      exact List.Nodup.sublist (List.filter_sublist.map _) (Profile.unique_of_problem_eq_none p hp).2.1
  · simp only [hd, ite_false]
    simp

end -- public section

end StrataPython.Dyn.Verify
