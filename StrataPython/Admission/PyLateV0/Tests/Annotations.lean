/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import StrataPython.Admission.PyLateV0.Syntax.Check
-- `#guard` evaluates its check at compile time.
public meta import StrataPython.Admission.PyLateV0.Syntax.Check

/-! # Tests of how the reader reads annotations

`annotationConst_neg` (in `StrataPython/Admission/PyLateV0/Syntax/CheckProps.lean`) covers a negative int argument of
`Literal[...]`. -/

namespace StrataPython.Admission.PyLateV0.Tests.Annotations

open StrataPython.Admission.PyLateV0

private def p : Pos := {}

private def pos (n : Nat) : PyExpr := .Constant p (.ConPos p ⟨p, n⟩) ⟨p, none⟩

#guard annotationConst (pos 2) == some (.cint 2)
#guard annotationConst (.UnaryOp p (.UAdd p) (pos 1)) == none

end StrataPython.Admission.PyLateV0.Tests.Annotations
