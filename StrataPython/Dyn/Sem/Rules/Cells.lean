/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataPython.Dyn.Sem.PyTypes
public import StrataPython.Dyn.Sem.Proto.Cells

set_option autoImplicit false

/-!
# Cell objects

`mkCell`, `cellGet`, `cellSet` and `cellDel`: the cell objects that captured variables live in;
`cellAsValue`: a cell object as a Python value.
An empty cell reads as an unassigned value, which the translator's `requireDefined` raises for.
-/

namespace StrataPython.Dyn.Sem.Rules

open Strata.Dyn.Exec

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

@[dyn_sem Py.mkCell] def mkCell : Sem ε E CellObj :=
  runTotalFree "py.mkCell" #[] (Proto.newCell (m := PyM σ .pure true) CellObj.mk)

/-- What the cell object holds; an empty one reads as an unassigned value with an empty name. -/
@[dyn_sem Py.cellGet] def cellGet (cell : CellObj) : Sem ε E Value :=
  runTotalFree "py.cellGet" #[] (Proto.cellRead (m := PyM σ .reads true) cell.obj (.undef ""))

@[dyn_sem Py.cellSet] def cellSet (cell : CellObj) (value : Value) : Sem ε E Unit :=
  runTotalFree "py.cellSet" #[] (Proto.cellWrite (m := PyM σ .writes true) cell.obj value)

@[dyn_sem Py.cellDel] def cellDel (cell : CellObj) : Sem ε E Unit :=
  runTotalFree "py.cellDel" #[] (Proto.cellClear (m := PyM σ .writes true) cell.obj)

@[dyn_sem Py.cellAsValue] def cellAsValue (cell : CellObj) : Value := cell.obj

end

end StrataPython.Dyn.Sem.Rules
