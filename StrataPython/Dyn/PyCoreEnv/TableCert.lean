/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.Table
public meta import StrataPython.Dyn.PyCoreEnv
public meta import StrataDyn.DDM

set_option autoImplicit false

/-!
# The certificate of the typed environment's table

The theorems `PyCoreSem.ok.<op>` bound the typed table's rules by `writes`: no update changes
an existing object's class, a tuple's contents, or a function's code and captures (`Frozen`, the
effects' `step`).
`#py_rule_theorems` gives the bounds for its own `pyc.*` rules, skipping pure functions, such as
`pyc.intEq`, which make no update. The inherited bounds are stated separately at this table:

* `PyCoreSem.ok.py.compIf` and `PyCoreSem.ok.py.compAppend` for comprehensions;
* `PyCoreSem.ok.py.pushExcInfo`, `PyCoreSem.ok.py.popExcept` and `PyCoreSem.ok.py.pushPending`
  for exception handling;
* `PyCoreSem.ok.base.branch`, `PyCoreSem.ok.base.jump` and `PyCoreSem.ok.base.unreachable`
  for control flow;
* `PyCoreSem.ok.base.old`, `PyCoreSem.ok.base.cellLoc` and `PyCoreSem.ok.base.loopInvariant`
  for contracts and loop invariants.

The operations' declared effects are not used: the typed rules run at Python's levels, which
may be above them.
-/

namespace StrataPython.Dyn

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

@[expose] public section

/-- The tags of `PyLang` in `PyCoreSem`. -/
def pycTags (σ : Type) [Store σ] : @Tags σ _ ⟨PyCoreSem.interp σ⟩ :=
  letI : Decode σ := ⟨PyCoreSem.interp σ⟩
  ⟨⟨PyCoreSem.T.py.Value, rfl⟩, ⟨Ty.ref PyCoreSem.T.py.Value, rfl⟩,
    ⟨PyCoreSem.T.base.Except PyCoreSem.T.py.Value PyCoreSem.T.py.Value, rfl⟩,
    ⟨PyCoreSem.T.py.CellObj, rfl⟩,
    [PyCoreSem.T.py.Value, PyCoreSem.T.py.ListAcc, PyCoreSem.T.py.SetAcc, PyCoreSem.T.py.DictAcc,
      PyCoreSem.T.py.CellObj]⟩

-- The proofs of `pyc.intFormat` and `pyc.intFormatTotal` reduce the bound on an int's digits,
-- `10 ^ Format.intMaxStrDigits`, whose exponent is above the default threshold of evaluation:
-- below it, Lean unfolds the power one step at a time and runs out of recursion depth.
set_option exponentiation.threshold 5000 in
#py_rule_theorems PyCoreSem for PyCoreEnv (effects := fun _ => .writes) (tags := pycTags)

/-- The typed table may choose the comprehension continuation through `py.compIf` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.py.compIf :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.py.compIf := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may append a comprehension result through `py.compAppend` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.py.compAppend :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.py.compAppend := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may save the handled exception through `py.pushExcInfo` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.py.pushExcInfo :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.py.pushExcInfo := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may restore the handled exception through `py.popExcept` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.py.popExcept :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.py.popExcept := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may install the pending exception through `py.pushPending` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.py.pushPending :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.py.pushPending := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may choose a successor through `base.branch` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.branch :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.branch := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may transfer to its successor through `base.jump` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.jump :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.jump := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may stop the execution through `base.unreachable` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.unreachable :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.unreachable := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may stop where the entry state is unavailable through `base.old` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.old :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.old := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may stop where locations have no run-time meaning through `base.cellLoc` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.cellLoc :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.cellLoc := by
  py_within PyCoreSem.interp pycTags

/-- The typed table may return without an update through `base.loopInvariant` without changing an old
object's class or tuple contents. -/
theorem PyCoreSem.ok.base.loopInvariant :
    ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.base.loopInvariant := by
  py_within PyCoreSem.interp pycTags

end

end StrataPython.Dyn
