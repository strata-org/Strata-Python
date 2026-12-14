/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Run
import StrataPythonTest.Util.DynRun
meta import StrataPython.Dyn.Sem.Run
meta import StrataPythonTest.Util.DynRun

set_option autoImplicit false

/-!
# A function's `__annotations__` slot

CPython 3.12 keeps a function's `__annotations__` as `NULL` until a read or a write gives it a dict:
`del f.__annotations__` and `f.__annotations__ = None` make it `NULL` again, and the next read makes
a new empty dict, which the function keeps. No program that the model runs can tell an empty slot
from a slot that holds a new empty dict, so these tests read the slot from the object store: each
`main` makes the function `f`, changes or reads its `__annotations__`, and returns `f`, or the value
of a read.
-/

namespace StrataPython.Dyn.Sem.AnnotationsSlotTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

open StrataPython.DynRun (showV runMain)

/-- A function with the state of its `__annotations__` slot, `empty` or `set`, and a dict with its
entries; `none` for any other object. -/
def showObj : Obj Run → Option String
  | { payload := .func f, .. } =>
    some s!"function {f.name}, annotations {if f.annotations.isSome then "set" else "empty"}"
  | { cls, payload := .dict t, .. } =>
    some s!"{showV cls} {(t.live.map fun (e, v) => s!"{showV e.key}: {showV v}").toList}"
  | _ => none

/-- Run `@m.main` of the module `text`, and print its result or its fault. -/
def run : String → IO Unit := runMain showObj

/-- A module whose `main` makes the function `%f.0`, runs `body`, and returns `result`: `%f.0`, or a
value of `body`. -/
def main (body : String) (result : String := "%f.0") : String := s!"module m \{
  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
  }
  func @m.main() -> py.Value \{
    entry.0():
      %f.0 : py.Value = py.mkClosure[[]](@m.f, \"f\", \"m\")
{body}
      ret({result})
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- Lines that set `f.__annotations__` to `{"x": 1}`. -/
def setX : String := "      %k.0 : py.Value = py.strLit(\"x\")
      %i.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkDict(%k.0, %i.0) ^err.0()
      %s.0 : base.Unit = py.setAttr(%f.0, \"__annotations__\", %d.0) ^err.0()"

-- A new function's slot is empty, and a read of another attribute leaves it empty.
/-- info: function f, annotations empty -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.attr(%f.0, \"__name__\") ^err.0()")

-- A read fills it.
/-- info: function f, annotations set -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.attr(%f.0, \"__annotations__\") ^err.0()")

-- A deletion empties it, as a write of `None` does.
/-- info: function f, annotations empty -/
#guard_msgs in
#eval run (main s!"{setX}
      %u.0 : base.Unit = py.delAttr(%f.0, \"__annotations__\") ^err.0()")

/-- info: function f, annotations empty -/
#guard_msgs in
#eval run (main s!"{setX}
      %n.0 : py.Value = py.noneLit
      %u.0 : base.Unit = py.setAttr(%f.0, \"__annotations__\", %n.0) ^err.0()")

-- The read after a deletion gives a new empty dict, and the function keeps it.
/-- info: dict [] -/
#guard_msgs in
#eval run (main s!"{setX}
      %u.0 : base.Unit = py.delAttr(%f.0, \"__annotations__\") ^err.0()
      %v.0 : py.Value = py.attr(%f.0, \"__annotations__\") ^err.0()" "%v.0")

/-- info: function f, annotations set -/
#guard_msgs in
#eval run (main s!"{setX}
      %u.0 : base.Unit = py.delAttr(%f.0, \"__annotations__\") ^err.0()
      %a.0 : py.Value = py.attr(%f.0, \"__annotations__\") ^err.0()")

-- A write keeps the dict that it writes.
/-- info: dict ['x': 1] -/
#guard_msgs in
#eval run (main s!"{setX}
      %v.0 : py.Value = py.attr(%f.0, \"__annotations__\") ^err.0()" "%v.0")

end StrataPython.Dyn.Sem.AnnotationsSlotTest
