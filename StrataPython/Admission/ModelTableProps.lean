/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission.ModelTable

set_option autoImplicit false

/-! # Properties of the table of PySpec model classes

Key result:
- `Operation.mem_all`: `Operation.all` lists every operation, so a test that runs each one under
  CPython covers them all.

Definitions a reader needs: `Operation`, `Operation.all` (`ModelTable.lean`).
-/

namespace StrataPython.Admission.Model

public section

/-- Every operation is in `Operation.all`. By cases on the operation, and on its operator and
side. -/
theorem Operation.mem_all (op : Operation) : op ∈ Operation.all := by
  cases op with
  | binary o s => cases o <;> cases s <;> simp [Operation.all, BinOp.all, CmpOp.all]
  | inplace o => cases o <;> simp [Operation.all, BinOp.all, CmpOp.all]
  | compare o s => cases o <;> cases s <;> simp [Operation.all, BinOp.all, CmpOp.all]
  | isAbc a => cases a <;> simp [Operation.all, BinOp.all, CmpOp.all, HookAbc.all]
  | _ => simp [Operation.all, BinOp.all, CmpOp.all, HookAbc.all]

end -- public section

end StrataPython.Admission.Model
