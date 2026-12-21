/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.PyLateV0.Syntax.Check

/-! # Properties of the reader

- `annotationConst_neg`: the reader reads a `Literal[...]` argument `-n` as the int `-n`. A
  `Literal[-1]` read as `Literal[]` would give a parameter no value, and every rule about the
  function's body would hold vacuously.
-/

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- The reader reads a `Literal[...]` argument `-n`, the unary minus of the int constant `n`, as
the int `-n`, which is `0` for `n = 0`. -/
theorem annotationConst_neg (p₁ p₂ p₃ p₄ p₅ : Pos) (n : Nat) (kind : _) :
    annotationConst (.UnaryOp p₁ (.USub p₂) (.Constant p₃ (.ConPos p₄ ⟨p₅, n⟩) kind)) =
      some (.cint (-(n : Int))) := rfl

end StrataPython.Admission.PyLateV0

end
