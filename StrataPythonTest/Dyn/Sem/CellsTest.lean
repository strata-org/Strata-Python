/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Table
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
import StrataPython.Dyn.Sem.Run
import StrataPythonTest.Util.DynRun
import StrataPython.Dyn.Sem.Rules.ClosuresProps
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataPython.Dyn.Sem.Run
meta import StrataPythonTest.Util.DynRun

set_option autoImplicit false

/-!
# Cell objects

`py.mkCell`, `py.cellGet`, `py.cellSet` and `py.cellDel` on small modules in the IR's text, run with
`PySem`: a cell object holds what is stored in it, `cellDel` empties it, an empty cell reads as an
unassigned value that `requireDefined` raises for, a closure that captures a cell object shares it
with its maker, and a store of an unassigned value is a model invariant.
-/

namespace StrataPython.Dyn.Sem.CellsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

open StrataPython.DynRun (showV runMain)

/-- The text of an exception, and `none` for any other object. -/
def showObj : Obj Run → Option String
  | { cls, payload := .exc e, .. } => some s!"exception {showV cls}{showV e.args}, fields {e.fields.toList.map fun (n, v) => (n, showV v)}"
  | _ => none

/-- Run `@m.main` of the module `text`, and print its result or its fault. -/
def run : String → IO Unit := runMain showObj

/-- A module whose `main` returns `body`'s value `%v.0`. -/
def main (body : String) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
  }
}"

/-- A module whose `main` returns `body`'s value `%v.0`, or the exception that it raises. -/
def mainErr (body : String) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- A cell payload views as a cell object, with what it holds, not as an instance.
#guard match Prim.viewOf (PayloadG.cell none : PayloadData) with
  | ObjView.cell none => true
  | _ => false
#guard match Prim.viewOf (PayloadG.cell (some (.int 3)) : PayloadData) with
  | ObjView.cell (some (.int 3)) => true
  | _ => false

-- A cell object holds what `cellSet` stores in it.
/-- info: 7 -/
#guard_msgs in
#eval run (main "      %c.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(7)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
      %v.0 : py.Value = py.cellGet(%c.0)")

-- An empty cell reads as an unassigned value, which `requireDefined` raises for: here as CPython
-- does for a free variable.
/-- info: exception NameError("cannot access free variable 'x' where it is not associated with a value in enclosing scope",), fields [(name, 'x')] -/
#guard_msgs in
#eval run (mainErr "      %c.0 : py.CellObj = py.mkCell
      %u.0 : py.Value = py.cellGet(%c.0)
      %v.0 : py.Value = py.requireDefined(%u.0, \"x\", \"NameError\", \"cannot access free variable 'x' where it is not associated with a value in enclosing scope\") ^err.0()")

-- `cellDel` empties the cell: a read after it raises, here as for the function's own local.
/-- info: exception UnboundLocalError("cannot access local variable 'x' where it is not associated with a value",), fields [] -/
#guard_msgs in
#eval run (mainErr "      %c.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(7)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
      %d.0 : base.Unit = py.cellDel(%c.0)
      %u.0 : py.Value = py.cellGet(%c.0)
      %v.0 : py.Value = py.requireDefined(%u.0, \"x\", \"UnboundLocalError\", \"cannot access local variable 'x' where it is not associated with a value\") ^err.0()")

-- Two cell objects are two objects: a store into one leaves the other as it was.
/-- info: 1 -/
#guard_msgs in
#eval run (main "      %a.0 : py.CellObj = py.mkCell
      %b.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(1)
      %j.0 : py.Value = py.intLit(2)
      %s.0 : base.Unit = py.cellSet(%a.0, %i.0)
      %t.0 : base.Unit = py.cellSet(%b.0, %j.0)
      %v.0 : py.Value = py.cellGet(%a.0)")

-- A store of an unassigned value is a model invariant: the translator writes `del` as `cellDel`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a store of an unassigned value into a cell object" -/
#guard_msgs in
#eval run (main "      %c.0 : py.CellObj = py.mkCell
      %u.0 : py.Value = py.undef(\"x\")
      %s.0 : base.Unit = py.cellSet(%c.0, %u.0)
      %v.0 : py.Value = py.cellGet(%c.0)")

-- A closure that captures a cell object shares it with the function that made it: the closure's
-- store is what the maker reads after the call (CPython's `nonlocal`).
/-- info: 42 -/
#guard_msgs in
#eval run "module m {
  func @m.g(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value):
      %i.0 : py.Value = py.intLit(42)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
      %n.0 : py.Value = py.noneLit()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %c.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(1)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
      %f.0 : py.Value = py.mkClosure[[py.CellObj]](@m.g, \"g\", \"m\", %c.0)
      %a.0 : py.Value = py.mkTuple()
      %k.0 : py.Value = py.mkKwargs()
      %r.0 : py.Value = py.call(%f.0, %a.0, %k.0) ^err.0()
      %v.0 : py.Value = py.cellGet(%c.0)
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- A module whose `main` makes a closure over one cell object, which holds 7 when `full`, and
returns `body`'s value `%v.0`, or the exception that it raises; `body` sees the closure as `%f.0`
and the cell object as a value (its `__closure__[0]`) as `%x.0`. -/
def closure (full : Bool) (body : String) : String :=
  let set := if full then "      %i.0 : py.Value = py.intLit(7)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
" else ""
  s!"module m \{
  func @m.g(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value):
      %n.0 : py.Value = py.noneLit()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value \{
    entry.0():
      %c.0 : py.CellObj = py.mkCell
{set}      %f.0 : py.Value = py.mkClosure[[py.CellObj]](@m.g, \"g\", \"m\", %c.0)
      %t.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      %z.0 : py.Value = py.intLit(0)
      %x.0 : py.Value = py.getItem(%t.0, %z.0) ^err.0()
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- A function's `__closure__` is the tuple of its cell objects, and `cell_contents` reads one.
/-- info: 7 -/
#guard_msgs in
#eval run (closure true "      %v.0 : py.Value = py.attr(%x.0, \"cell_contents\") ^err.0()")

-- The `__closure__` of a function that captures nothing is `None`.
/-- info: None -/
#guard_msgs in
#eval run "module m {
  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %f.0 : py.Value = py.mkClosure[[]](@m.f, \"f\", \"m\")
      %v.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- The `__closure__` of a function that captures a machine cell stops with a gap.
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "the attribute function.__closure__ of a function that captures a machine cell is not modelled yet"
-/
#guard_msgs in
#eval run "module m {
  func @m.g(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = base.refGet[py.Value](%c.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %i.0 : py.Value = py.intLit(1)
      %c.0 : base.Ref(py.Value) = base.refNew[py.Value](%i.0)
      %f.0 : py.Value = py.mkClosure[[base.Ref(py.Value)]](@m.g, \"g\", \"m\", %c.0)
      %v.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- The `cell_contents` of an empty cell raises `ValueError`, as in CPython.
/-- info: exception ValueError('Cell is empty',), fields [] -/
#guard_msgs in
#eval run (closure false "      %v.0 : py.Value = py.attr(%x.0, \"cell_contents\") ^err.0()")

-- A cell object is unhashable, as in CPython.
/-- info: exception TypeError("unhashable type: 'cell'",), fields [] -/
#guard_msgs in
#eval run (closure true "      %h.0 : py.Value = py.loadGlobal(\"m\", \"hash\") ^err.0()
      %a.0 : py.Value = py.mkTuple(%x.0)
      %k.0 : py.Value = py.mkKwargs()
      %v.0 : py.Value = py.call(%h.0, %a.0, %k.0) ^err.0()")

-- The cases that the model doesn't follow stop with a gap: a write and a delete of
-- `cell_contents`, a comparison of two cells (CPython compares their contents), and `repr`, which
-- shows the cell's address.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a write to the attribute cell.cell_contents is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %j.0 : py.Value = py.intLit(8)
      %u.0 : base.Unit = py.setAttr(%x.0, \"cell_contents\", %j.0) ^err.0()
      %v.0 : py.Value = py.attr(%x.0, \"cell_contents\") ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a write to the attribute cell.cell_contents is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %u.0 : base.Unit = py.delAttr(%x.0, \"cell_contents\") ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %v.0 : py.Value = py.eq(%x.0, %x.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a repr that shows an object's address is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %v.0 : py.Value = py.repr(%x.0) ^err.0()")

-- The `__closure__` of a function whose captures are a cell object and then a machine cell stops
-- with a gap too: a machine cell anywhere among the captures gives no tuple.
/-- info: fault: Strata.Dyn.Exec.Fault.gap
  "the attribute function.__closure__ of a function that captures a machine cell is not modelled yet" -/
#guard_msgs in
#eval run "module m {
  func @m.g(%c.0 : py.CellObj, %d.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : py.CellObj, %d.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = base.refGet[py.Value](%d.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %c.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(1)
      %d.0 : base.Ref(py.Value) = base.refNew[py.Value](%i.0)
      %f.0 : py.Value = py.mkClosure[[py.CellObj, base.Ref(py.Value)]](@m.g, \"g\", \"m\", %c.0, %d.0)
      %v.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- The identity of the `__closure__` tuples of two closures over one cell stops with a gap: CPython
-- gives `False`, but the two tuples are equal values here.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "is on two equal immediates depends on CPython's caching" -/
#guard_msgs in
#eval run (closure true "      %f.1 : py.Value = py.mkClosure[[py.CellObj]](@m.g, \"g\", \"m\", %c.0)
      %t.1 : py.Value = py.attr(%f.1, \"__closure__\") ^err.0()
      %v.0 : py.Value = py.is(%t.0, %t.1)")

-- A cell's comparison methods, called by name, stop with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "built-in method cell.__eq__ is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %m.0 : py.Value = py.attr(%x.0, \"__eq__\") ^err.0()
      %a.0 : py.Value = py.mkTuple(%x.0)
      %k.0 : py.Value = py.mkKwargs()
      %v.0 : py.Value = py.call(%m.0, %a.0, %k.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "built-in method cell.__lt__ is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %m.0 : py.Value = py.attr(%x.0, \"__lt__\") ^err.0()
      %a.0 : py.Value = py.mkTuple(%x.0)
      %k.0 : py.Value = py.mkKwargs()
      %v.0 : py.Value = py.call(%m.0, %a.0, %k.0) ^err.0()")

-- A write through the descriptor, `type(c).cell_contents.__set__(c, 5)`, stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "built-in method getset_descriptor.__set__ is not modelled yet" -/
#guard_msgs in
#eval run (closure true "      %y.0 : py.Value = py.loadGlobal(\"m\", \"type\") ^err.0()
      %a.0 : py.Value = py.mkTuple(%x.0)
      %k.0 : py.Value = py.mkKwargs()
      %ty.0 : py.Value = py.call(%y.0, %a.0, %k.0) ^err.0()
      %ds.0 : py.Value = py.attr(%ty.0, \"cell_contents\") ^err.0()
      %st.0 : py.Value = py.attr(%ds.0, \"__set__\") ^err.0()
      %five.0 : py.Value = py.intLit(5)
      %a.1 : py.Value = py.mkTuple(%x.0, %five.0)
      %v.0 : py.Value = py.call(%st.0, %a.1, %k.0) ^err.0()")

-- A cell object has no other attributes: `c.foo = 1` raises `AttributeError`, as in CPython.
/-- info: exception AttributeError("'cell' object has no attribute 'foo'",), fields [] -/
#guard_msgs in
#eval run (closure true "      %j.0 : py.Value = py.intLit(1)
      %u.0 : base.Unit = py.setAttr(%x.0, \"foo\", %j.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: 'StrataPython.Dyn.Sem.Rules.closureValues_cellObjs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StrataPython.Dyn.Sem.Rules.closureValues_cellObjs

/-- info: 'StrataPython.Dyn.Sem.Rules.closureValues_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StrataPython.Dyn.Sem.Rules.closureValues_some

end StrataPython.Dyn.Sem.CellsTest
