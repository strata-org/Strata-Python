/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.AwsScript

/-! # Properties of the admission rules for scripts that call AWS through `call_boto3`

What a script that `AwsScript.check` admits looks like, and which later stage will rely on each fact
(so far only the tests call `check`):
- `check_eq_empty`: an empty verdict means that each rule gives no rejection; the other theorems
  start from it;
- `no_runtime_name` (`call-boto3-reference`): no identifier of `AstWalk.identifiers` is
  `call_boto3`. The verify command will rely on it: every AWS call left in the rewritten script is a
  call of a model function;
- `no_sdk_import` (`aws-sdk-import`): no segment of a name that an import holds is `boto3` or
  `botocore`. The verify command and the program that runs the script will rely on it: the script
  reaches AWS only through `call_boto3`;
- `shape_of_check` (`script-shape`): the module body is imports, then defs, each either `def
  main():` with no parameters, defaults, decorators, type parameters or return annotation, or a
  helper's def that `helperDefProblem` finds nothing wrong with, then the bare call `main()`;
- `defs_distinct` (`script-shape`): no two defs have one name, and one of them is `main`'s. The
  verify command will rely on it and on `shape_of_check`: the script has exactly one `main`. The
  inlining stage checks these facts again on the IR;
- `main_named_once` (`script-shape`): the identifier `main` occurs in a top-level statement only as
  the name of a def of `main`, or in the last statement, the call `main()`. The verify command will
  rely on it: `main` runs once, from the module body;
- `attr_names_literal` (`literal-attribute-name`): no name is `delattr`, and the node right before
  each name `getattr`, `hasattr` or `setattr` in the walk is a call, of a name with the same
  identifier, that `literalAttrCall` admits. The verify command will rely on it: no attribute is read
  or written by a name that the script computes;
- `no_output_name` (`output-channel`): no name is one of `outputNames`. The program that runs the
  script will rely on it: the script writes output only through its task's report functions.

The rejection of `yield`, `yield from` and `await` has no theorem: the translator refuses them too,
so no later stage needs it. The rules of `AwsScript.lean`'s Helpers section have no theorem either:
the `shape_helper_*` scripts of `StrataPythonTest/Admission/aws_scripts/` pin them. The inlining
stage checks again on the IR every helper condition that its own correctness needs. These rules
are stricter in a few places, e.g. they reject an annotated assignment in a helper, or a helper's
name as an attribute or keyword name, and they give each rejection at its source line.

Three facts that these theorems don't prove are tested instead. `AstWalk.identifiers` sees every
identifier position: the `main_at_*` and `helper_at_*` scripts put `main` and a helper's name at
each one, in `main` and in a helper. It lists a def's name first, before the def's other
identifiers, as `main_named_once`, `otherIdentifiers` and `outsideMainIdentifiers` assume:
otherwise the scripts that the rules admit would be rejected, because the name of `main` or of a
helper would count as a use. And
`AstWalk.nodes` lists a call right before its callee (`walkExpr`), so the call before a name in the
walk is that name's own call: the `attr_*` scripts pin it.
-/

namespace StrataPython.Admission.AwsScript

open StrataDDM (SourceRange)
open StrataPython (stmt expr)
open StrataPython.AstWalk (identifiers nodeIdentifiers)

public section

/-- `check` gives no rejection only if each of its rules gives none: it only sorts their
rejections. -/
theorem check_eq_empty {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    runtimeNameRejections (identifiers stmts) = #[] ∧
      sdkImportRejections (AstWalk.nodes stmts) = #[] ∧ shapeRejections stmts = #[] ∧
      defNameRejections stmts = #[] ∧ mainUseRejections stmts = #[] ∧
      suspendRejections (AstWalk.nodes stmts) = #[] ∧ helperBodyRejections stmts = #[] ∧
      outsideMainRejections stmts (helperArity stmts) = #[] ∧
      mainCallRejections stmts (helperArity stmts) = #[] ∧
      attrNameRejections (AstWalk.nodes stmts) = #[] ∧ outputRejections (AstWalk.nodes stmts) = #[] := by
  unfold check at h
  simp only at h
  generalize hall : runtimeNameRejections (identifiers stmts) ++ sdkImportRejections (AstWalk.nodes stmts) ++
    shapeRejections stmts ++ defNameRejections stmts ++ mainUseRejections stmts ++
    suspendRejections (AstWalk.nodes stmts) ++ helperBodyRejections stmts ++
    outsideMainRejections stmts (helperArity stmts) ++ mainCallRejections stmts (helperArity stmts) ++
    attrNameRejections (AstWalk.nodes stmts) ++ outputRejections (AstWalk.nodes stmts) = all at h
  have hl : all.toList.mergeSort (fun a b => a.range.start.byteIdx ≤ b.range.start.byteIdx) = [] := by
    simpa using congrArg Array.toList h
  have hperm := List.mergeSort_perm all.toList
    (fun a b => decide (a.range.start.byteIdx ≤ b.range.start.byteIdx))
  rw [hl] at hperm
  have hnil : all.toList = [] := hperm.symm.eq_nil
  have hempty : all = #[] := by simpa using congrArg List.toArray hnil
  subst hempty
  simp only [Array.append_eq_empty_iff] at hall
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hall
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- A script that `check` admits holds no identifier `call_boto3`, at any position
(`AstWalk.identifiers`). -/
theorem no_runtime_name {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ p ∈ identifiers stmts, p.1 ≠ runtimeName := by
  intro p hp heq
  have h1 := Array.filterMap_eq_empty_iff.mp (check_eq_empty h).1 p hp
  simp [heq] at h1

/-- A script that `check` admits has no import that names `boto3` or `botocore`, as a module or
an imported name, at any segment of a dotted name. -/
theorem no_sdk_import {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ n ∈ AstWalk.nodes stmts, (match n with
      | .stmt (.Import ..) | .stmt (.ImportFrom ..) => true
      | _ => false) = true →
      ((nodeIdentifiers n).flatMap (fun p => (p.1.splitOn ".").toArray)).any
        sdkModules.contains = false := by
  intro n hn himp
  have h1 := Array.filterMap_eq_empty_iff.mp (check_eq_empty h).2.1 n hn
  unfold sdkImportRejections at h1
  split at himp
  all_goals first
    | (simp at himp; done)
    | (split at h1 <;> simp_all <;> exact fun i hi y hy => h1 i hi y hy)

/-- The statements before index `leadingImports stmts` are imports. -/
private theorem leadingImports_isImport (stmts : Array (stmt SourceRange)) :
    ∀ i, i < leadingImports stmts → ∃ s, stmts[i]? = some s ∧ isImport s = true := by
  intro i hi
  have hpre := List.takeWhile_prefix isImport (l := stmts.toList)
  have hlen : i < (stmts.toList.takeWhile isImport).length := hi
  have hget := hpre.getElem hlen
  have hall := List.all_takeWhile (p := isImport) (l := stmts.toList)
  have hmem : (stmts.toList.takeWhile isImport)[i] ∈ stmts.toList.takeWhile isImport :=
    List.getElem_mem hlen
  have hp : isImport (stmts.toList.takeWhile isImport)[i] = true := List.all_eq_true.mp hall _ hmem
  have hlt : i < stmts.toList.length := Nat.lt_of_lt_of_le hlen (hpre.length_le)
  refine ⟨stmts.toList[i], ?_, hget ▸ hp⟩
  rw [← Array.getElem?_toList, List.getElem?_eq_getElem hlt]

/-- A statement after the imports that `shapeProblem` finds nothing wrong with is the call
`main()` if it is the last statement, and otherwise `def main():` as `isEntryDef` says or a helper's
def that `helperDefProblem` finds nothing wrong with. -/
private theorem shapeProblem_eq_none {k n i : Nat} {s : stmt SourceRange} (h : shapeProblem k n i s = none)
    (hk : k ≤ i) :
    (i + 1 = n ∧ isEntryCall s = true) ∨
      (i + 1 ≠ n ∧ ((isMainDef s = true ∧ isEntryDef s = true) ∨
        (isMainDef s = false ∧ isFunctionDef s = true ∧ helperDefProblem s = none))) := by
  unfold shapeProblem at h
  have hnlt : ¬ i < k := by omega
  simp only [hnlt, ite_false] at h
  by_cases hn : i + 1 = n
  · left
    refine ⟨hn, ?_⟩
    by_cases hc : isEntryCall s = true
    · exact hc
    · simp [hn, hc] at h
  · right
    refine ⟨hn, ?_⟩
    simp only [hn, ite_false] at h
    by_cases hm : isMainDef s = true
    · left
      refine ⟨hm, ?_⟩
      by_cases hd : isEntryDef s = true
      · exact hd
      · simp [hm, hd] at h
    · right
      simp only [hm, ite_false, Bool.false_eq_true] at h
      refine ⟨by simpa using hm, ?_⟩
      split at h
      · exact ⟨rfl, h⟩
      · simp at h

/-- If `shapeRejections stmts` is empty, so is `layoutRejections stmts`: a leading docstring gets a
rejection of its own. -/
private theorem layoutRejections_of_shape {stmts : Array (stmt SourceRange)}
    (h : shapeRejections stmts = #[]) : layoutRejections stmts = #[] := by
  unfold shapeRejections at h
  split at h
  · split at h
    · simp at h
    · exact h
  · exact h

/-- The statements of a script that `check` admits: imports, then at least one def, each either
`def main():` with no parameters, defaults, decorators, type parameters or return annotation
(`isEntryDef`), or a helper's def that `helperDefProblem` finds nothing wrong with, then, last, the
bare call `main()`. -/
theorem shape_of_check {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    leadingImports stmts + 2 ≤ stmts.size ∧
      (∀ i < leadingImports stmts, ∃ s, stmts[i]? = some s ∧ isImport s = true) ∧
      (∀ i (hi : i < stmts.size), leadingImports stmts ≤ i → i + 1 < stmts.size →
        (isMainDef stmts[i] = true ∧ isEntryDef stmts[i] = true) ∨
          (isMainDef stmts[i] = false ∧ isFunctionDef stmts[i] = true ∧
            helperDefProblem stmts[i] = none)) ∧
      (∃ c, stmts[stmts.size - 1]? = some c ∧ isEntryCall c = true) := by
  have hs := layoutRejections_of_shape (check_eq_empty h).2.2.1
  unfold layoutRejections at hs
  simp only [Array.append_eq_empty_iff] at hs
  obtain ⟨heach, hmissing⟩ := hs
  have hle : leadingImports stmts + 2 ≤ stmts.size := by
    by_cases hc : leadingImports stmts + 2 ≤ stmts.size
    · exact hc
    · simp [hc] at hmissing
  have hnone := Array.filterMap_eq_empty_iff.mp heach
  have hstep : ∀ i (hi : i < stmts.size), leadingImports stmts ≤ i →
      shapeProblem (leadingImports stmts) stmts.size i stmts[i] = none := by
    intro i hi _
    have hmem : (stmts[i], i) ∈ stmts.zipIdx := Array.mem_zipIdx_iff_getElem?.mpr (by simp [hi])
    have hn := hnone _ hmem
    simpa only [Option.map_eq_none_iff] using hn
  refine ⟨hle, leadingImports_isImport stmts, ?_, ?_⟩
  · intro i hi hk hlast
    rcases shapeProblem_eq_none (hstep i hi hk) hk with ⟨hn, _⟩ | ⟨_, hd⟩
    · omega
    · exact hd
  · have hi : stmts.size - 1 < stmts.size := by omega
    rcases shapeProblem_eq_none (hstep _ hi (by omega)) (by omega) with ⟨_, hc⟩ | ⟨hn, _⟩
    · exact ⟨_, by simp [hi], hc⟩
    · omega

/-- If `repeats xs seen` is empty, no two entries of `xs` have one name, and `seen` holds none of
their names. -/
private theorem repeats_eq_nil {xs : List (String × SourceRange)} {seen : Std.HashSet String}
    (h : repeats xs seen = []) :
    (xs.map (·.1)).Nodup ∧ ∀ p ∈ xs, seen.contains p.1 = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨x, r⟩ := p
    unfold repeats at h
    by_cases hx : seen.contains x = true
    · simp [hx] at h
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      obtain ⟨hnd, hnot⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hmem
        obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hmem
        have := hnot q hq
        simp [Std.HashSet.contains_insert, hqx] at this
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa using hx
        · have hnq := hnot q hq
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at hnq
          exact hnq.2

/-- In a script that `check` admits, no two defs have one name, and one of them is `main`'s. -/
theorem defs_distinct {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ((defNames stmts).toList.map (·.1)).Nodup ∧ (defNames stmts).any (·.1 == entryName) = true := by
  have hd := (check_eq_empty h).2.2.2.1
  have hle := (shape_of_check h).1
  unfold defNameRejections at hd
  simp only [Array.append_eq_empty_iff, Array.map_eq_empty_iff] at hd
  obtain ⟨hdups, hmain⟩ := hd
  have hdups' : repeats (defNames stmts).toList {} = [] := by simpa using hdups
  refine ⟨(repeats_eq_nil hdups').1, ?_⟩
  by_cases hany : (defNames stmts).any (·.1 == entryName) = true
  · exact hany
  · simp [hle, hany] at hmain

/-- In a script that `check` admits, no identifier is `main`, other than the names of `main`'s defs
and the callee of the final call `main()` (`otherIdentifiers`). -/
private theorem otherIdentifiers_not_main {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ p ∈ otherIdentifiers stmts, p.1 ≠ entryName := by
  intro p hp heq
  have := Array.filterMap_eq_empty_iff.mp (check_eq_empty h).2.2.2.2.1 p hp
  simp [heq] at this

/-- In a script that `check` admits, the identifier `main` occurs in a top-level statement only as
that statement's first identifier when the statement is a def of `main` (the def's name), or in the
last statement. With `shape_of_check`, the last statement is the call `main()`. -/
theorem main_named_once {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ i (hi : i < stmts.size) j, ((identifiers #[stmts[i]])[j]?).map (·.1) = some entryName →
      (j = 0 ∧ isMainDef stmts[i] = true) ∨ i + 1 = stmts.size := by
  intro i hi j hj
  by_cases hlast : i + 1 = stmts.size
  · exact Or.inr hlast
  by_cases hd : j = 0 ∧ isMainDef stmts[i] = true
  · exact Or.inl hd
  exfalso
  obtain ⟨p, hp, hpx⟩ : ∃ p, (identifiers #[stmts[i]])[j]? = some p ∧ p.1 = entryName := by
    cases hq : (identifiers #[stmts[i]])[j]? with
    | none => simp [hq] at hj
    | some p => exact ⟨p, rfl, by simpa [hq] using hj⟩
  have hmem : p ∈ otherIdentifiers stmts := by
    unfold otherIdentifiers
    rw [Array.mem_flatMap]
    refine ⟨(stmts[i], i), Array.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), ?_⟩
    simp only
    have hn : (i + 1 == stmts.size) = false := by simpa using hlast
    by_cases hm : leadingImports stmts ≤ i ∧ i + 1 < stmts.size ∧ isMainDef stmts[i] = true
    · have hj0 : j ≠ 0 := fun h0 => hd ⟨h0, hm.2.2⟩
      simp only [hm, decide_true, Bool.and_self, ite_true]
      unfold identifiersButName
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hlt := (Array.getElem?_eq_some_iff.mp hp).1
      rw [Array.mem_iff_getElem?]
      refine ⟨j', ?_⟩
      rw [Array.getElem?_extract]
      have hc : j' < min (identifiers #[stmts[i]]).size (identifiers #[stmts[i]]).size - 1 := by
        simp only [Nat.min_self]; omega
      simp only [hc, ↓reduceIte, Nat.add_comm]
      exact hp
    · have hf : (decide (leadingImports stmts ≤ i) && decide (i + 1 < stmts.size) &&
          isMainDef stmts[i]) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases a : leadingImports stmts ≤ i <;> by_cases b : i + 1 < stmts.size <;> simp_all
      simp only [hf, hn, Bool.false_and, Bool.false_eq_true, ite_false]
      exact Array.mem_of_getElem? hp
  exact otherIdentifiers_not_main h p hmem hpx

/-- In a script that `check` admits, no name is `delattr`, and the node right before each name
`getattr`, `hasattr` or `setattr` in the walk is a call of a name with the same identifier, which
`literalAttrCall` admits: positional arguments only, a str constant as the attribute's name.
(`AstWalk.nodes` lists a call right before its callee, so that call is the name's own call.) -/
theorem attr_names_literal {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ i r (x : StrataDDM.Ann String SourceRange) c,
      (AstWalk.nodes stmts)[i]? = some (.expr (.Name r x c)) →
      x.val ≠ "delattr" ∧
        (x.val ∈ attrBuiltins → 0 < i ∧ ∃ (a r' : SourceRange) (y : StrataDDM.Ann String SourceRange)
          (c' : StrataPython.expr_context SourceRange) (args : StrataDDM.Ann (Array (expr SourceRange)) SourceRange)
          (kws : StrataDDM.Ann (Array (StrataPython.keyword SourceRange)) SourceRange),
          (AstWalk.nodes stmts)[i - 1]? = some (.expr (.Call a (.Name r' y c') args kws)) ∧
          y.val = x.val ∧ literalAttrCall x.val args.val kws.val = true) := by
  intro i r x c hi
  have hmem : (AstWalk.Node.expr (.Name r x c), i) ∈ (AstWalk.nodes stmts).zipIdx :=
    Array.mem_zipIdx_iff_getElem?.mpr hi
  have hn := Array.filterMap_eq_empty_iff.mp (check_eq_empty h).2.2.2.2.2.2.2.2.2.1 _ hmem
  simp only [Option.map_eq_none_iff] at hn
  by_cases hd : x.val = "delattr"
  · simp [attrProblem, hd] at hn
  refine ⟨hd, fun hb => ?_⟩
  simp only [attrProblem, hd, hb, ite_false, ite_true] at hn
  split at hn
  · rename_i a r' y c' args kws hcall
    by_cases hok : 0 < i ∧ y.val = x.val ∧ literalAttrCall x.val args.val kws.val = true
    · exact ⟨hok.1, a, r', y, c', args, kws, hcall, hok.2.1, hok.2.2⟩
    · simp [hok] at hn
  · simp at hn

/-- In a script that `check` admits, no name, in any context, is a builtin that writes output or
exits with a message (`outputNames`). -/
theorem no_output_name {stmts : Array (stmt SourceRange)} (h : check stmts = #[]) :
    ∀ r (x : StrataDDM.Ann String SourceRange) c,
      AstWalk.Node.expr (.Name r x c) ∈ AstWalk.nodes stmts → x.val ∉ outputNames := by
  intro r x c hn hx
  have := Array.filterMap_eq_empty_iff.mp (check_eq_empty h).2.2.2.2.2.2.2.2.2.2 _ hn
  simp [hx] at this

end

end StrataPython.Admission.AwsScript
