/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission.Restrictions

set_option autoImplicit false

/-! # Properties of the admission pass's rules from "PyHard input restrictions, v2"

Key results:
- `comprehensionShapeProblem_eq_none`: CMPR-1 admits a list or set comprehension or a generator
  expression exactly when it has one `for` clause, whose target is a name.
- `comprehensionShapeProblem_dict_eq_none`: CMPR-1 admits a dict comprehension exactly when it has
  a `for` clause, each target is a name or a tuple of two or more names, and the names of all its
  targets are distinct.
- `stringChain_text`: the attribute chain that a string annotation spells reads back as the
  string, so ANNO-1 checks exactly the names that the string names.

Definitions a reader needs: `comprehensionShapeProblem`, `comprehensionTargets`,
`dictTargetNames` and `firstRepeatFrom`, and `chainText`, `chainOf` and `stringChain?`
(`Restrictions.lean`).
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (expr comprehension)

public section

/-- `firstRepeatFrom xs seen` finds no name exactly when the names of `xs` are distinct and none
of them is in `seen`. By induction on `xs`, with `seen` growing by each name. -/
private theorem firstRepeatFrom_eq_none (xs : List String) (seen : Std.HashSet String) :
    firstRepeatFrom xs seen = none ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [firstRepeatFrom]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · have hc : seen.contains x = true := Std.HashSet.mem_iff_contains.mp h
      simp [firstRepeatFrom, hc, h]
    · have hc : seen.contains x = false :=
        Bool.eq_false_iff.mpr fun hc => h (Std.HashSet.mem_iff_contains.mpr hc)
      simp only [firstRepeatFrom, hc, Bool.false_eq_true, ↓reduceIte, ih, Std.HashSet.mem_insert,
        beq_iff_eq, not_or, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hn, hall⟩
        exact ⟨⟨fun hx => (hall x hx).1 rfl, hn⟩, h, fun y hy => (hall y hy).2⟩
      · rintro ⟨⟨hx, hn⟩, -, hall⟩
        exact ⟨hn, fun y hy => ⟨fun hxy => hx (by subst hxy; exact hy), hall y hy⟩⟩

/-- `firstRepeatFrom xs {}` finds no name exactly when the names of `xs` are distinct. -/
private theorem firstRepeatFrom_empty_eq_none (xs : List String) :
    firstRepeatFrom xs {} = none ↔ xs.Nodup := by
  simp [firstRepeatFrom_eq_none]

/-- CMPR-1 admits a list or set comprehension or a generator expression, a form other than a dict
comprehension, exactly when its `for` clauses are one clause whose target is a name. By cases on
the clauses and the target. -/
theorem comprehensionShapeProblem_eq_none (form : ComprehensionForm) (h : form ≠ .dict)
    (gens : List (comprehension SourceRange)) :
    comprehensionShapeProblem form gens = none ↔
      ∃ a r x ctx it ifs flag, gens = [.mk_comprehension a (.Name r x ctx) it ifs flag] := by
  match gens with
  | [] => cases form <;> simp_all [comprehensionShapeProblem, comprehensionTargets]
  | [.mk_comprehension a t it ifs flag] =>
    cases form <;> cases t <;> simp_all [comprehensionShapeProblem, comprehensionTargets]
  | _ :: _ :: _ => cases form <;> simp_all [comprehensionShapeProblem, comprehensionTargets]

/-- CMPR-1 admits a dict comprehension exactly when it has a `for` clause, each target is a name
or a tuple of two or more names (`dictTargetNames`), and the names of all its targets are
distinct, across its clauses too. -/
theorem comprehensionShapeProblem_dict_eq_none (gens : List (comprehension SourceRange)) :
    comprehensionShapeProblem .dict gens = none ↔
      gens ≠ [] ∧ ∃ names, (comprehensionTargets gens).mapM dictTargetNames = some names ∧
        names.flatten.Nodup := by
  simp only [comprehensionShapeProblem]
  cases h : (comprehensionTargets gens).mapM dictTargetNames with
  | none => cases gens <;> simp_all [comprehensionTargets]
  | some names =>
    by_cases hg : gens = []
    · simp [hg]
    · simp [hg, firstRepeatFrom_empty_eq_none]

/-- Extending the chain `acc` by the names `rest`, one attribute each, gives the dotted name of
`acc` followed by those names. By induction on `rest`. -/
private theorem chainText_foldl (r : SourceRange) (rest : List String) (acc : expr SourceRange) :
    chainText (rest.foldl (fun acc y => .Attribute r acc ⟨r, y⟩ (.Load r)) acc) =
      ".".intercalate (chainText acc :: rest) := by
  induction rest generalizing acc with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    have ht : ∀ x : String, toString x = x := fun _ => rfl
    simp only [chainText, ht, String.intercalate_cons_append, String.intercalate_cons_cons]

/-- The chain of a nonempty list of names reads back as the names joined by dots. -/
private theorem chainOf_text (r : SourceRange) (l : List String) (h : l ≠ []) :
    (chainOf r l).map chainText = some (".".intercalate l) := by
  match l, h with
  | first :: rest, _ => simp [chainOf, chainText_foldl, chainText]

/-- The attribute chain that a dotted-name string `s` spells reads back as `s`: splitting `s` at
its dots and joining the parts again gives `s` back. -/
theorem stringChain_text (r : SourceRange) (s : String) (h : isDottedName s) :
    (stringChain? r s).map chainText = some s := by
  have hne : (s.toList.splitOn '.').map String.ofList ≠ [] := by
    simp [List.splitOn_ne_nil]
  have hs : ".".intercalate ((s.toList.splitOn '.').map String.ofList) = s := by
    apply String.toList_inj.mp
    simp [List.map_map, Function.comp_def, String.toList_ofList]
  simp [stringChain?, h, chainOf_text r _ hne, hs]

end

end StrataPython.Admission
