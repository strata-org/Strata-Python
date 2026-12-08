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
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataPython.Dyn.Sem.Run
meta import StrataPythonTest.Util.DynRun

set_option autoImplicit false

/-!
# Defaults on function objects

Small modules in the IR's text, run with `PySem`: a function made by `py.mkClosureWithDefaults`
keeps its `__defaults__` and `__kwdefaults__`, the call passes them to its code, and
`py.bindArgsWithDefaults` binds from them as CPython 3.12's `initialize_locals` does.  The expected
outputs are CPython 3.12's, except where the model stops with a gap.
-/

namespace StrataPython.Dyn.Sem.DefaultsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

open StrataPython.DynRun (showV runMain)

/-- The text of an exception: its class, its arguments, its context, its traceback and its
fields; `none` for any other object. -/
def showExc : Obj Run → Option String
  | { cls, payload := .exc e, .. } =>
    some s!"exception {showV cls}{showV e.args}, context {showV e.context}, \
      traceback {showV e.traceback}, fields {e.fields.toList.map fun (n, v) => (n, showV v)}"
  | _ => none

/-- Run `@m.main` of the module `text`, and print its result or its fault. -/
def run : String → IO Unit := runMain showExc

/-- A module with the function `@m.f`, whose code binds its arguments with
`py.bindArgsWithDefaults(…, binder)` and returns the bound tuple, and whose `main` runs `setup`,
which defines `%d.0` and `%kd.0`, makes `f` from them as `%f.0`, then runs `body` and returns the
`repr` of its `%v.0`, or the exception that it raises. -/
def withF (binder setup body : String) : String := s!"module m \{
  func @m.f(%d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %b.0 : py.Value = py.bindArgsWithDefaults(%args.0, %kwargs.0, %d.0, %kd.0, {binder}) ^err.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%b.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.main() -> py.Value \{
    entry.0():
{setup}
      %f.0 : py.Value = py.mkClosureWithDefaults[[]](@m.f, \"f\", \"m\", %d.0, %kd.0)
{body}
      %s.0 : py.Value = py.repr(%v.0) ^err.0()
      ret(%s.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- `def f(a, b=[], *, k=1)`: `%d.0` is `([],)` and `%kd.0` is `{'k': 1}`. -/
def abk : String × String :=
  ("\"f\", 0, 2, false, false, \"a\", \"b\", \"k\"",
   "      %l.0 : py.Value = py.mkList()
      %d.0 : py.Value = py.mkTuple(%l.0)
      %one.0 : py.Value = py.intLit(1)
      %kdkey.0 : py.Value = py.strLit(\"k\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %one.0)")

/-- `f(0)`, as `%v.0`. -/
def callF0 (n : Nat) (out : String := "v.0") : String := s!"      %zero.{n} : py.Value = py.intLit(0)
      %t.{n} : py.Value = py.mkTuple(%zero.{n})
      %k.{n} : py.Value = py.mkKwargs
      %{out} : py.Value = py.call(%f.0, %t.{n}, %k.{n}) ^err.0()"

-- A call that omits `b` and `k` binds the defaults; a call that passes them binds the arguments.
/-- info: '((0, [], 1), (0, 2, 3))' -/
#guard_msgs in
#eval run (withF abk.1 abk.2 s!"{callF0 0 "x.0"}
      %zero.1 : py.Value = py.intLit(0)
      %two.1 : py.Value = py.intLit(2)
      %three.1 : py.Value = py.intLit(3)
      %t.1 : py.Value = py.mkTuple(%zero.1, %two.1)
      %kkey.1 : py.Value = py.strLit(\"k\")
      %k.1 : py.Value = py.mkKwargs(%kkey.1, %three.1)
      %y.0 : py.Value = py.call(%f.0, %t.1, %k.1) ^err.0()
      %v.0 : py.Value = py.mkTuple(%x.0, %y.0)")

-- Two calls that omit `b` bind the same list, the one on the function object: CPython's
-- `f(0)[1] is f(0)[1]` and `f.__defaults__[0] is f(0)[1]`.
/-- info: '(True, True)' -/
#guard_msgs in
#eval run (withF abk.1 abk.2 s!"{callF0 0 "x.0"}
{callF0 1 "y.0"}
      %bx.0 : py.Value = py.tupleGet(%x.0, 1)
      %by.0 : py.Value = py.tupleGet(%y.0, 1)
      %same.0 : py.Value = py.is(%bx.0, %by.0)
      %dd.0 : py.Value = py.attr(%f.0, \"__defaults__\") ^err.0()
      %d0.0 : py.Value = py.tupleGet(%dd.0, 0)
      %same.1 : py.Value = py.is(%d0.0, %bx.0)
      %v.0 : py.Value = py.mkTuple(%same.0, %same.1)")

-- `__defaults__` and `__kwdefaults__` read what the def gave.
/-- info: "(([],), {'k': 1})" -/
#guard_msgs in
#eval run (withF abk.1 abk.2 "      %dd.0 : py.Value = py.attr(%f.0, \"__defaults__\") ^err.0()
      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %v.0 : py.Value = py.mkTuple(%dd.0, %kk.0)")

-- `def g(a=1)` has no keyword-only defaults, and `def h(*, k=1)` no positional ones: the half
-- that a function doesn't have is `None`.
/-- info: '((1,), None)' -/
#guard_msgs in
#eval run (withF "\"f\", 0, 1, false, false, \"a\"" "      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkTuple(%one.0)
      %kd.0 : py.Value = py.noneLit" "      %dd.0 : py.Value = py.attr(%f.0, \"__defaults__\") ^err.0()
      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %v.0 : py.Value = py.mkTuple(%dd.0, %kk.0)")

/-- info: "(None, {'k': 1})" -/
#guard_msgs in
#eval run (withF "\"f\", 0, 0, false, false, \"k\"" "      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.noneLit
      %kdkey.0 : py.Value = py.strLit(\"k\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %one.0)" "      %dd.0 : py.Value = py.attr(%f.0, \"__defaults__\") ^err.0()
      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %v.0 : py.Value = py.mkTuple(%dd.0, %kk.0)")

-- A write into the dict that `__kwdefaults__` gives is seen by the next call; after a `del` of
-- the entry, the parameter is missing.
/-- info: '(0, [], 5)' -/
#guard_msgs in
#eval run (withF abk.1 abk.2 s!"      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %key.0 : py.Value = py.strLit(\"k\")
      %five.0 : py.Value = py.intLit(5)
      %u.0 : base.Unit = py.setItem(%kk.0, %key.0, %five.0) ^err.0()
{callF0 0}")

/-- info: exception TypeError("f() missing 1 required keyword-only argument: 'k'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withF abk.1 abk.2 s!"      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %key.0 : py.Value = py.strLit(\"k\")
      %u.0 : base.Unit = py.delItem(%kk.0, %key.0) ^err.0()
{callF0 0}")

-- `def f(*, j=0, k)`: an entry added for `k`, which has no default at the def, binds it.
/-- info: '(0, 7)' -/
#guard_msgs in
#eval run (withF "\"f\", 0, 0, false, false, \"j\", \"k\"" "      %zero.9 : py.Value = py.intLit(0)
      %d.0 : py.Value = py.noneLit
      %kdkey.0 : py.Value = py.strLit(\"j\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %zero.9)" "      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %key.0 : py.Value = py.strLit(\"k\")
      %seven.0 : py.Value = py.intLit(7)
      %u.0 : base.Unit = py.setItem(%kk.0, %key.0, %seven.0) ^err.0()
      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

-- `def f(a, *, k=1)`: an entry named like a positional parameter is not its default.
/-- info: exception TypeError("f() missing 1 required positional argument: 'a'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withF "\"f\", 0, 1, false, false, \"a\", \"k\"" "      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.noneLit
      %kdkey.0 : py.Value = py.strLit(\"k\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %one.0)" "      %kk.0 : py.Value = py.attr(%f.0, \"__kwdefaults__\") ^err.0()
      %key.0 : py.Value = py.strLit(\"a\")
      %three.0 : py.Value = py.intLit(3)
      %u.0 : base.Unit = py.setItem(%kk.0, %key.0, %three.0) ^err.0()
      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- `def f(a, b=2, /, c=3, *args, d, e=5)`. -/
def posonlyVar : String × String :=
  ("\"f\", 2, 3, true, false, \"a\", \"b\", \"c\", \"d\", \"e\"",
   "      %two.0 : py.Value = py.intLit(2)
      %three.0 : py.Value = py.intLit(3)
      %five.0 : py.Value = py.intLit(5)
      %d.0 : py.Value = py.mkTuple(%two.0, %three.0)
      %kdkey.0 : py.Value = py.strLit(\"e\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %five.0)")

-- The defaults fill the last positional parameters, positional-only ones included.
/-- info: exception TypeError("f() missing 1 required keyword-only argument: 'd'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withF posonlyVar.1 posonlyVar.2 "      %one.0 : py.Value = py.intLit(1)
      %t.0 : py.Value = py.mkTuple(%one.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- info: '((1, 2, 3, 4, 5, ()), (1, 9, 8, 4, 5, (7,)))' -/
#guard_msgs in
#eval run (withF posonlyVar.1 posonlyVar.2 "      %one.0 : py.Value = py.intLit(1)
      %four.0 : py.Value = py.intLit(4)
      %t.0 : py.Value = py.mkTuple(%one.0)
      %kkey.0 : py.Value = py.strLit(\"d\")
      %k.0 : py.Value = py.mkKwargs(%kkey.0, %four.0)
      %x.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()
      %nine.0 : py.Value = py.intLit(9)
      %eight.0 : py.Value = py.intLit(8)
      %seven.0 : py.Value = py.intLit(7)
      %t.1 : py.Value = py.mkTuple(%one.0, %nine.0, %eight.0, %seven.0)
      %y.0 : py.Value = py.call(%f.0, %t.1, %k.0) ^err.0()
      %v.0 : py.Value = py.mkTuple(%x.0, %y.0)")

-- The count of positional defaults is in the message for too many arguments.
/-- info: exception TypeError('f() takes from 1 to 2 positional arguments but 4 were given',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withF "\"f\", 0, 2, false, false, \"a\", \"b\"" "      %two.0 : py.Value = py.intLit(2)
      %d.0 : py.Value = py.mkTuple(%two.0)
      %kd.0 : py.Value = py.noneLit" "      %one.0 : py.Value = py.intLit(1)
      %t.0 : py.Value = py.mkTuple(%one.0, %two.0, %one.0, %two.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- `def f(*, k=1)` whose `%kd.0` is `{S('k'): 9}`, for a `str` subclass `S` whose `__eq__`
returns `True` and whose `__hash__` is `str.__hash__`: a key whose comparison runs user code. -/
def userKey : String × String :=
  ("\"f\", 0, 0, false, false, \"k\"",
   "      %type.0 : py.Value = py.loadGlobal(\"m\", \"type\") ^err.0()
      %str.0 : py.Value = py.loadGlobal(\"m\", \"str\") ^err.0()
      %sname.0 : py.Value = py.strLit(\"S\")
      %bases.0 : py.Value = py.mkTuple(%str.0)
      %eq.0 : py.Value = py.mkClosure[[]](@m.eq, \"eq\", \"m\")
      %hash.0 : py.Value = py.attr(%str.0, \"__hash__\") ^err.0()
      %eqname.0 : py.Value = py.strLit(\"__eq__\")
      %hashname.0 : py.Value = py.strLit(\"__hash__\")
      %modname.0 : py.Value = py.strLit(\"__module__\")
      %mod.0 : py.Value = py.strLit(\"m\")
      %ns.0 : py.Value = py.mkDict(%eqname.0, %eq.0, %hashname.0, %hash.0, %modname.0, %mod.0) ^err.0()
      %ta.0 : py.Value = py.mkTuple(%sname.0, %bases.0, %ns.0)
      %ka.0 : py.Value = py.mkKwargs
      %S.0 : py.Value = py.call(%type.0, %ta.0, %ka.0) ^err.0()
      %kname.0 : py.Value = py.strLit(\"k\")
      %tk.0 : py.Value = py.mkTuple(%kname.0)
      %sk.0 : py.Value = py.call(%S.0, %tk.0, %ka.0) ^err.0()
      %nine.0 : py.Value = py.intLit(9)
      %kd.0 : py.Value = py.mkDict(%sk.0, %nine.0) ^err.0()
      %d.0 : py.Value = py.noneLit")

/-- `withF`, with the function `@m.eq`, which returns `True`. -/
def withEq (binder setup body : String) : String :=
  (withF binder setup body).replace "  func @m.main()" "  func @m.eq(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %t.0 : py.Value = py.boolLit(true)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%t.0)
      ret(%r.0)
  }
  func @m.main()"

-- CPython's `f()` runs `S.__eq__` when it reads `k`'s entry, and binds 9: a gap here.  `f(k=2)`
-- reads no entry, so it binds 2, as in CPython.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a function's __kwdefaults__ whose keys may run user code is not modelled yet" -/
#guard_msgs in
#eval run (withEq userKey.1 userKey.2 "      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- info: '(2,)' -/
#guard_msgs in
#eval run (withEq userKey.1 userKey.2 "      %t.0 : py.Value = py.mkTuple
      %two.0 : py.Value = py.intLit(2)
      %kkey.0 : py.Value = py.strLit(\"k\")
      %k.0 : py.Value = py.mkKwargs(%kkey.0, %two.0)
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- `def f(a, *, k=1)` whose `%kd.0` is `{S('k'): 9}`, as `userKey`. -/
def userKeyA : String × String :=
  ("\"f\", 0, 1, false, false, \"a\", \"k\"", userKey.2)

-- The checks for too many and for missing positional arguments come before any read of
-- `__kwdefaults__`: CPython raises their `TypeError` without running `S.__eq__`.
/-- info: exception TypeError("f() missing 1 required positional argument: 'a'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withEq userKeyA.1 userKeyA.2 "      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- info: exception TypeError('f() takes 1 positional argument but 2 were given',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withEq userKeyA.1 userKeyA.2 "      %one.0 : py.Value = py.intLit(1)
      %two.0 : py.Value = py.intLit(2)
      %t.0 : py.Value = py.mkTuple(%one.0, %two.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- `def f(a=1, *, k)`: `%d.0` is `(1,)` and `%kd.0` is `None`. -/
def aNoKd : String × String :=
  ("\"f\", 0, 1, false, false, \"a\", \"k\"",
   "      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkTuple(%one.0)
      %kd.0 : py.Value = py.noneLit")

-- With `__kwdefaults__` `None`, a keyword-only parameter that no argument binds is missing.
/-- info: exception TypeError("f() missing 1 required keyword-only argument: 'k'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (withF aNoKd.1 aNoKd.2 "      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- info: '(1, 2)' -/
#guard_msgs in
#eval run (withF aNoKd.1 aNoKd.2 "      %t.0 : py.Value = py.mkTuple
      %two.0 : py.Value = py.intLit(2)
      %kkey.0 : py.Value = py.strLit(\"k\")
      %k.0 : py.Value = py.mkKwargs(%kkey.0, %two.0)
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

-- Defaults that the translator never gives stop with a gap: more defaults than positional
-- parameters, and defaults that are neither a tuple nor `None`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: bindArgsWithDefaults: more defaults than positional parameters" -/
#guard_msgs in
#eval run (withF "\"f\", 0, 1, false, false, \"a\"" "      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkTuple(%one.0, %one.0)
      %kd.0 : py.Value = py.noneLit" "      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: bindArgsWithDefaults: defaults is neither a tuple nor None" -/
#guard_msgs in
#eval run (withF "\"f\", 0, 1, false, false, \"a\"" "      %d.0 : py.Value = py.intLit(1)
      %kd.0 : py.Value = py.noneLit" "      %t.0 : py.Value = py.mkTuple
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()")

-- A function with defaults that captures a cell object: its code takes the cell, then `__defaults__`
-- and `__kwdefaults__`, then the arguments, and reads the cell's content at the call, as CPython's
-- `def h(a, b=[], *, k=1): return (c, (a, b, k))` does after `c = 2`.  Its `__closure__` holds that
-- cell, the same one that the `__closure__` of a function `g` without defaults over `c` holds, and a
-- function with defaults that captures nothing has the `__closure__` None.
/-- info: '((2, (0, [], 1)), 2, True, None)' -/
#guard_msgs in
#eval run "module m {
  func @m.h(%c.0 : py.CellObj, %d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : py.CellObj, %d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %b.0 : py.Value = py.bindArgsWithDefaults(%args.0, %kwargs.0, %d.0, %kd.0, \"h\", 0, 2, false, false, \"a\", \"b\", \"k\") ^err.0()
      %x.0 : py.Value = py.cellGet(%c.0)
      %t.0 : py.Value = py.mkTuple(%x.0, %b.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%t.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.g(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value):
      %n.0 : py.Value = py.noneLit()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
  func @m.p(%d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %c.0 : py.CellObj = py.mkCell
      %i.0 : py.Value = py.intLit(1)
      %s.0 : base.Unit = py.cellSet(%c.0, %i.0)
      %l.0 : py.Value = py.mkList()
      %d.0 : py.Value = py.mkTuple(%l.0)
      %one.0 : py.Value = py.intLit(1)
      %kdkey.0 : py.Value = py.strLit(\"k\")
      %kd.0 : py.Value = py.mkKwargs(%kdkey.0, %one.0)
      %f.0 : py.Value = py.mkClosureWithDefaults[[py.CellObj]](@m.h, \"h\", \"m\", %d.0, %kd.0, %c.0)
      %g.0 : py.Value = py.mkClosure[[py.CellObj]](@m.g, \"g\", \"m\", %c.0)
      %j.0 : py.Value = py.intLit(2)
      %s.1 : base.Unit = py.cellSet(%c.0, %j.0)
      %zero.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkTuple(%zero.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()
      %fc.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      %x.0 : py.Value = py.getItem(%fc.0, %zero.0) ^err.0()
      %cc.0 : py.Value = py.attr(%x.0, \"cell_contents\") ^err.0()
      %gc.0 : py.Value = py.attr(%g.0, \"__closure__\") ^err.0()
      %y.0 : py.Value = py.getItem(%gc.0, %zero.0) ^err.0()
      %same.0 : py.Value = py.is(%x.0, %y.0)
      %n.0 : py.Value = py.noneLit
      %p.0 : py.Value = py.mkClosureWithDefaults[[]](@m.p, \"p\", \"m\", %d.0, %n.0)
      %pc.0 : py.Value = py.attr(%p.0, \"__closure__\") ^err.0()
      %w.0 : py.Value = py.mkTuple(%v.0, %cc.0, %same.0, %pc.0)
      %s.2 : py.Value = py.repr(%w.0) ^err.0()
      ret(%s.2)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- A function with defaults that captures a machine cell, as a method captures its class's
-- `__class__` cell: a read of its `__closure__` stops with a gap, as one made by `py.mkClosure` does.
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "the attribute function.__closure__ of a function that captures a machine cell is not modelled yet"
-/
#guard_msgs in
#eval run "module m {
  func @m.h(%c.0 : base.Ref(py.Value), %d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%c.0 : base.Ref(py.Value), %d.0 : py.Value, %kd.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %i.0 : py.Value = py.intLit(1)
      %c.0 : base.Ref(py.Value) = base.refNew[py.Value](%i.0)
      %d.0 : py.Value = py.noneLit
      %f.0 : py.Value = py.mkClosureWithDefaults[[base.Ref(py.Value)]](@m.h, \"h\", \"m\", %d.0, %d.0, %c.0)
      %v.0 : py.Value = py.attr(%f.0, \"__closure__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- A read of `__defaults__` or `__kwdefaults__` of a function made by `py.mkClosure` stops with a
-- gap: the IR doesn't give its defaults, since PySpec's models bind theirs inside their code.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the __defaults__ of a function whose defaults the IR does not give is not modelled yet" -/
#guard_msgs in
#eval run "module m {
  func @m.g(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %g.0 : py.Value = py.mkClosure[[]](@m.g, \"g\", \"m\")
      %v.0 : py.Value = py.attr(%g.0, \"__defaults__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the __kwdefaults__ of a function whose defaults the IR does not give is not modelled yet" -/
#guard_msgs in
#eval run "module m {
  func @m.g(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %g.0 : py.Value = py.mkClosure[[]](@m.g, \"g\", \"m\")
      %v.0 : py.Value = py.attr(%g.0, \"__kwdefaults__\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- Writes of `__defaults__` and `__kwdefaults__` stop with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a write to the attribute function.__defaults__ is not modelled yet" -/
#guard_msgs in
#eval run (withF abk.1 abk.2 "      %n.0 : py.Value = py.noneLit
      %u.0 : base.Unit = py.setAttr(%f.0, \"__defaults__\", %n.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a write to the attribute function.__kwdefaults__ is not modelled yet" -/
#guard_msgs in
#eval run (withF abk.1 abk.2 "      %u.0 : base.Unit = py.delAttr(%f.0, \"__kwdefaults__\") ^err.0()
      %v.0 : py.Value = py.noneLit")

end StrataPython.Dyn.Sem.DefaultsTest
