/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission.Syntax

set_option autoImplicit false

/-! # Properties of the syntax classifiers

Key results: the classifiers admit exactly the values of the AST's number fields that they name,
and a starred expression exactly where its parent admits it.
- `classifyConversion_eq_none`: an f-string field's conversion is admitted exactly when it is -1
  (none), 115 (`!s`) or 114 (`!r`).
- `classifyComprehension_eq_none`: a comprehension's async flag, exactly when it is 0 or 1.
- `classifyStmt_annAssign_eq_none`: an annotated assignment's `simple` flag, exactly when it is 0
  or 1.
- `classifyStmt_importFrom_eq_none`: an import's level, exactly when it is absent or not negative.
- `classifyExpr_starred_eq_none`: a starred expression, exactly at a position that admits it.

Definitions a reader needs: `intVal`, `Position` and the classifiers (`Syntax.lean`).
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr alias expr_context)

public section

/-- An expression context is always admitted. -/
@[simp] private theorem classifyContext_eq_none (c : expr_context SourceRange) : classifyContext c = none := by
  cases c <;> rfl

/-- An import's name is always admitted. -/
@[simp] private theorem classifyAlias_eq_none (a : alias SourceRange) : classifyAlias a = none := by
  cases a; rfl

/-- An f-string field's conversion is admitted exactly when it is -1 (none), 115 (`!s`) or 114
(`!r`). -/
theorem classifyConversion_eq_none (c : StrataPython.int SourceRange) :
    classifyConversion c = none ↔ intVal c ∈ [-1, 115, 114] := by
  unfold classifyConversion
  split <;> (try split) <;> simp_all <;> omega

/-- A comprehension's `for` clause is admitted exactly when its async flag is 0 or 1. -/
theorem classifyComprehension_eq_none (a : SourceRange) (t i : expr SourceRange)
    (ifs : Ann (Array (expr SourceRange)) SourceRange) (flag : StrataPython.int SourceRange) :
    classifyComprehension (.mk_comprehension a t i ifs flag) = none ↔ intVal flag ∈ [0, 1] := by
  simp only [classifyComprehension]
  split <;> simp_all

/-- An annotated assignment is admitted exactly when its `simple` flag is 0 or 1. -/
theorem classifyStmt_annAssign_eq_none (a : SourceRange) (t ann : expr SourceRange)
    (v : Ann (Option (expr SourceRange)) SourceRange) (simple : StrataPython.int SourceRange) :
    classifyStmt (.AnnAssign a t ann v simple) = none ↔ intVal simple ∈ [0, 1] := by
  simp only [classifyStmt]
  split <;> simp_all

/-- An import `from m import …` is admitted exactly when its level is absent or not negative: a
relative import, whose level is positive, is the name rules' rejection. -/
theorem classifyStmt_importFrom_eq_none (a : SourceRange)
    (m : Ann (Option (Ann String SourceRange)) SourceRange)
    (names : Ann (Array (alias SourceRange)) SourceRange)
    (level : Ann (Option (StrataPython.int SourceRange)) SourceRange) :
    classifyStmt (.ImportFrom a m names level) = none ↔ ∀ l, level.val = some l → 0 ≤ intVal l := by
  simp only [classifyStmt]
  cases level.val with
  | none => simp
  | some l => split <;> simp_all

/-- A starred expression is admitted exactly at a position that admits it, and only when it isn't
an element of a `del` target (its context isn't `Del`). -/
theorem classifyExpr_starred_eq_none (pos : Position) (a : SourceRange) (v : expr SourceRange)
    (ctx : expr_context SourceRange) :
    classifyExpr pos (.Starred a v ctx) = none ↔ pos = .starOk ∧ ∀ d, ctx ≠ .Del d := by
  cases ctx <;> cases pos <;> simp [classifyExpr, classifyContext]

end

end StrataPython.Admission
