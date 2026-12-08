/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Dom

set_option autoImplicit false

/-!
# Cell objects

Generic over the record of primitives: CPython's cell object, which a variable lives in when a
nested function captures it.  `newCell` makes an empty one, `cellRead` reads what it holds,
`cellWrite` stores a value in it, and `cellClear` empties it.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- A new, empty cell object, given to `mk`, which makes the operation's result. -/
def newCell [PyPure m V] {α : Type} (mk : V → α) : m α := do
  return mk (← PyPure.allocObj (PyPure.imm (m := m) (.builtin .cell)) (.cell none))

/-- What the cell object `c` holds, `empty` while it holds nothing. -/
def cellRead [PyReads m V] (c empty : V) : m V := do
  match ← PyReads.objView c with
  | some (.cell v) => pure (v.getD empty)
  | _ => PyPure.modelInvariant "a cell operation on an object that is not a cell object"

/-- Store `v` in the cell object `c`.  A store of an unassigned `v` stops with a model
invariant: `del` is `py.cellDel`, so an empty cell is the only cell without a value. -/
def cellWrite [PyWrites m V] (c v : V) : m Unit := do
  if (← PyPure.undefName? v).isSome then
    PyPure.modelInvariant "a store of an unassigned value into a cell object"
  PyWrites.stateSet c (.cell (some v))

/-- Empty the cell object `c`. -/
def cellClear [PyWrites m V] (c : V) : m Unit :=
  PyWrites.stateSet c (.cell none)

end

end

end StrataPython.Dyn.Sem.Proto
