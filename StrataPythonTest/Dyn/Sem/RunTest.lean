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
# Running Python's rules

Small modules in the IR's text, run with `PySem`: globals, `loadGlobal` through the `builtins`
dict, the checks, `is`, dict displays, operators, containers, and the gaps.  The expected outputs
are CPython 3.12's, except where the model stops with a gap.
-/

namespace StrataPython.Dyn.Sem.RunTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

open StrataPython.DynRun (showV runMain)

/-- The text of an exception (its context, traceback and fields), a function (its module), a list
(its resizes) or a dict, and `none` for any other object. -/
def showObj : Obj Run → Option String
  | { cls, payload := .exc e, .. } =>
    some s!"exception {showV cls}{showV e.args}, context {showV e.context}, \
      traceback {showV e.traceback}, fields {e.fields.toList.map fun (n, v) => (n, showV v)}"
  | { cls, payload := .func f, .. } => some s!"{showV cls} {f.name} of {showV f.module}"
  | { payload := .list xs n, .. } =>
    some s!"list [{", ".intercalate (xs.toList.map showV)}], resizes {n}"
  | { cls, payload := .dict t, .. } =>
    some s!"{showV cls} {(t.live.map fun (e, v) => s!"{showV e.key}: {showV v}").toList}"
  | _ => none

/-- Run `@m.main` of the module `text`, and print its result or its fault. -/
def run : String → IO Unit := runMain showObj

-- No built-in function or method gets a body from two pieces' parts: the first part would win
-- silently.
#guard Impls.overlaps Assembly.parts == []
-- Nor from two of the library's parts.
#guard Impls.overlaps libraryParts == []
-- The check sees the library's methods: a part listed twice fills `str.upper` twice.
#guard (Impls.overlaps [{ method := Library.strMethodsMethod }, { method := Library.strMethodsMethod }]).contains
  "str.upper"
-- The check finds an overlap: a part joined with itself fills `print` twice.
#guard (Impls.overlaps [opsImpls, opsImpls]).contains "print"
-- A getset of a built-in type has a body under its hook name exactly when its read calls that body
-- (`Builtin.getsetHasBody`), so that no read misses its body and no body is left unread.
#guard Builtin.allConstants.all fun t => t.ownNames.all fun (n, k) =>
  k != .getset || t.getsetHasBody n == (Assembly.impls.method t (getsetHook n)).isSome
-- The check sees the bodies: `function.__annotations__` has one.
#guard (Assembly.impls.method .function (getsetHook "__annotations__")).isSome

/-- A part that fills only the hooks `typeGetItemHook`, `unionArgsHook` and
`methodOverloadedHook`. -/
def hookPart : Impls :=
  { method := fun t n =>
      if (t == .type && n == typeGetItemHook) || (t == .object && n == unionArgsHook) ||
          (t == .type && n == methodOverloadedHook) then
        opsImpls.function .len
      else none }

-- The check finds two parts that fill the same hook.
#guard Impls.overlaps [hookPart, hookPart] ==
  ["type.<subscripting the class type>", "object.<union args>", "type.<method_is_overloaded>"]

#guard Impls.overlaps [hookPart, opsImpls] == []

/-- A part that fills only the getset hook of `dict_keys`' `mapping`. -/
def getsetPart : Impls :=
  { method := fun t n =>
      if t == .«dict_keys» && n == getsetHook "mapping" then opsImpls.function .len else none }

-- The check finds two parts that fill the same getset hook.
#guard Impls.overlaps [getsetPart, getsetPart] == ["dict_keys.<getset mapping>"]

-- The built-in types whose `__add__`, `__mul__` and `__rmul__` wrap sequence slots, which
-- `numSlotOf` tells from number slots.
#guard (Builtin.allConstants.filter Proto.isSeqType).map (·.info.name) ==
  #["bytearray", "bytes", "list", "str", "tuple"]

/-- CPython 3.12's C recursion limit, as lists nested 9,995 deep compare and 9,996 deep raise
`RecursionError` (measured on 3.12.15). -/
def cpythonCLimit : Nat := 9995

-- The model doesn't count a dict or set key's own comparison levels on `Depth.c`: that is sound
-- only while a key's comparison (at most `keyDepth + 1` levels) fits in the margin between the
-- model's limit and CPython's. CPython's costs per level match the model's: 1 for a comparison,
-- 3 for a user `__eq__` (its comparison and the call), 1 for a tuple level.
#guard cDepthLimit + Prim.keyDepth + 1 < cpythonCLimit

/-- info: 3 -/
#guard_msgs in
#eval run "module m {
  func @m.main() -> py.Value {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"x\")
      %i.0 : py.Value = py.intLit(3)
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %i.0) ^err.0()
      %v.0 : py.Value = py.loadGlobal(\"m\", \"x\") ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- A module whose `main` returns `body`'s value `%v.0`, or the exception it raises. -/
def main (body : String) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- A module whose `main` returns `body`'s value `%v.0`, and raises nothing. -/
def mainTotal (body : String) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
  }
}"

-- A name that no global binds is read from the `builtins` dict.
/-- info: len -/
#guard_msgs in
#eval run (main "      %v.0 : py.Value = py.loadGlobal(\"m\", \"len\") ^err.0()")

-- `None` in `builtins` is the immediate.
/-- info: None -/
#guard_msgs in
#eval run (main "      %v.0 : py.Value = py.loadGlobal(\"m\", \"None\") ^err.0()")

-- A deleted global falls back to `builtins`.
/-- info: print -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"print\")
      %i.0 : py.Value = py.intLit(1)
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %i.0) ^err.0()
      %x.0 : base.Unit = py.delItem(%d.0, %k.0) ^err.0()
      %v.0 : py.Value = py.loadGlobal(\"m\", \"print\") ^err.0()")

-- An entry that holds `undef` reads as absent, so the load falls back to `builtins`. (The
-- translator never stores `undef`.)
/-- info: print -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"print\")
      %u.0 : py.Value = py.undef(\"print\")
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %u.0) ^err.0()
      %v.0 : py.Value = py.loadGlobal(\"m\", \"print\") ^err.0()")

-- A key of the module's dict that is not an exact str: a global's read stops with a gap, since
-- the read refuses a dict that holds or has held such a key.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a global of the module m, whose dict holds or has held a key that is not an exact str" -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.intLit(1)
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %k.0) ^err.0()
      %v.0 : py.Value = py.loadGlobal(\"m\", \"x\") ^err.0()")

-- The same dict at each `py.moduleDict` of one module.
/-- info: True -/
#guard_msgs in
#eval run (mainTotal "      %d.0 : py.Value = py.moduleDict(\"m\")
      %d.1 : py.Value = py.moduleDict(\"m\")
      %v.0 : py.Value = py.is(%d.0, %d.1)")

-- The builtins module's dict is not modelled.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the namespace dict of the module builtins is not modelled yet" -/
#guard_msgs in
#eval run (mainTotal "      %v.0 : py.Value = py.moduleDict(\"builtins\")")

-- An unbound name raises `NameError`, with no exception being handled.
/-- info: exception NameError("name 'nope' is not defined",), context None, traceback <traceback>, fields [(name, 'nope')] -/
#guard_msgs in
#eval run (main "      %v.0 : py.Value = py.loadGlobal(\"m\", \"nope\") ^err.0()")

-- `requireDefined` gives a defined value back, and raises for `undef`, with the message as it is.
/-- info: 7 -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(7)
      %v.0 : py.Value = py.requireDefined(%i.0, \"x\", \"UnboundLocalError\", \"x {}\") ^err.0()")

/-- info: exception UnboundLocalError('x {}',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %u.0 : py.Value = py.undef(\"x\")
      %v.0 : py.Value = py.requireDefined(%u.0, \"x\", \"UnboundLocalError\", \"x {}\") ^err.0()")

-- A `NameError` from `requireDefined` carries the variable's name, as CPython's does for a free
-- variable; an `UnboundLocalError` (above) and a `RuntimeError` carry none.
/-- info: exception NameError("cannot access free variable 'w'",), context None, traceback <traceback>, fields [(name, 'w')] -/
#guard_msgs in
#eval run (main "      %u.0 : py.Value = py.undef(\"w\")
      %v.0 : py.Value = py.requireDefined(%u.0, \"w\", \"NameError\", \"cannot access free variable 'w'\") ^err.0()")

/-- info: exception RuntimeError('super(): empty __class__ cell',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %u.0 : py.Value = py.undef(\"__class__\")
      %v.0 : py.Value = py.requireDefined(%u.0, \"__class__\", \"RuntimeError\", \"super(): empty __class__ cell\") ^err.0()")

-- `requireSuperClass` gives a class back, and raises `RuntimeError` for any other value, with the
-- `tp_name` of the value's class.
/-- info: int -/
#guard_msgs in
#eval run (main "      %c.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = py.requireSuperClass(%c.0) ^err.0()")

/-- info: exception RuntimeError('super(): __class__ is not a type (int)',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(5)
      %v.0 : py.Value = py.requireSuperClass(%i.0) ^err.0()")

/-- info: exception RuntimeError('super(): __class__ is not a type (dict)',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.mkDict() ^err.0()
      %v.0 : py.Value = py.requireSuperClass(%d.0) ^err.0()")

-- `bindArgs` binds as CPython 3.12 does: `def f(a, b=2, *r, c, d=4, **k)` called as
-- `f(1, 5, 6, c=3, e=7)` gives `a=1, b=5, c=3, d=4, r=(6,), k={'e': 7}`.
/-- info: (1, 5, 3, 4, (6,)) -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %i5.0 : py.Value = py.intLit(5)
      %i6.0 : py.Value = py.intLit(6)
      %i3.0 : py.Value = py.intLit(3)
      %i7.0 : py.Value = py.intLit(7)
      %i2.0 : py.Value = py.intLit(2)
      %i4.0 : py.Value = py.intLit(4)
      %c.0 : py.Value = py.strLit(\"c\")
      %ke.0 : py.Value = py.strLit(\"e\")
      %ua.0 : py.Value = py.undef(\"a\")
      %uc.0 : py.Value = py.undef(\"c\")
      %args.0 : py.Value = py.mkTuple(%i1.0, %i5.0, %i6.0)
      %kw.0 : py.Value = py.mkKwargs(%c.0, %i3.0, %ke.0, %i7.0)
      %d.0 : py.Value = py.mkTuple(%ua.0, %i2.0, %uc.0, %i4.0)
      %b.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"f\", 0, 2, true, true, \"a\", \"b\", \"c\", \"d\") ^err.0()
      %t0.0 : py.Value = py.tupleGet(%b.0, 0)
      %t1.0 : py.Value = py.tupleGet(%b.0, 1)
      %t2.0 : py.Value = py.tupleGet(%b.0, 2)
      %t3.0 : py.Value = py.tupleGet(%b.0, 3)
      %t4.0 : py.Value = py.tupleGet(%b.0, 4)
      %v.0 : py.Value = py.mkTuple(%t0.0, %t1.0, %t2.0, %t3.0, %t4.0)")

/-- info: dict ['e': 7] -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %i5.0 : py.Value = py.intLit(5)
      %i6.0 : py.Value = py.intLit(6)
      %i3.0 : py.Value = py.intLit(3)
      %i7.0 : py.Value = py.intLit(7)
      %i2.0 : py.Value = py.intLit(2)
      %i4.0 : py.Value = py.intLit(4)
      %c.0 : py.Value = py.strLit(\"c\")
      %ke.0 : py.Value = py.strLit(\"e\")
      %ua.0 : py.Value = py.undef(\"a\")
      %uc.0 : py.Value = py.undef(\"c\")
      %args.0 : py.Value = py.mkTuple(%i1.0, %i5.0, %i6.0)
      %kw.0 : py.Value = py.mkKwargs(%c.0, %i3.0, %ke.0, %i7.0)
      %d.0 : py.Value = py.mkTuple(%ua.0, %i2.0, %uc.0, %i4.0)
      %b.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"f\", 0, 2, true, true, \"a\", \"b\", \"c\", \"d\") ^err.0()
      %v.0 : py.Value = py.tupleGet(%b.0, 5)")

-- Too many positional arguments, with the keyword-only ones that were given.
/-- info: exception TypeError('f() takes from 1 to 2 positional arguments but 3 positional arguments (and 1 keyword-only argument) were given',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %i2.0 : py.Value = py.intLit(2)
      %c.0 : py.Value = py.strLit(\"c\")
      %ua.0 : py.Value = py.undef(\"a\")
      %uc.0 : py.Value = py.undef(\"c\")
      %args.0 : py.Value = py.mkTuple(%i1.0, %i1.0, %i1.0)
      %kw.0 : py.Value = py.mkKwargs(%c.0, %i1.0)
      %d.0 : py.Value = py.mkTuple(%ua.0, %i2.0, %uc.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"f\", 0, 2, false, false, \"a\", \"b\", \"c\") ^err.0()")

/-- info: exception TypeError('K.m() takes 0 positional arguments but 1 was given',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %args.0 : py.Value = py.mkTuple(%i1.0)
      %kw.0 : py.Value = py.mkKwargs()
      %d.0 : py.Value = py.mkTuple()
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"K.m\", 0, 0, false, false) ^err.0()")

-- Every missing positional parameter is listed, as CPython's `format_missing` does, then every
-- missing keyword-only one.
/-- info: exception TypeError("h() missing 3 required positional arguments: 'a', 'b', and 'c'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %ua.0 : py.Value = py.undef(\"a\")
      %args.0 : py.Value = py.mkTuple()
      %kw.0 : py.Value = py.mkKwargs()
      %d.0 : py.Value = py.mkTuple(%ua.0, %ua.0, %ua.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"h\", 0, 3, false, false, \"a\", \"b\", \"c\") ^err.0()")

/-- info: exception TypeError("q() missing 2 required keyword-only arguments: 'a' and 'b'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %ua.0 : py.Value = py.undef(\"a\")
      %args.0 : py.Value = py.mkTuple()
      %kw.0 : py.Value = py.mkKwargs()
      %d.0 : py.Value = py.mkTuple(%ua.0, %ua.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"q\", 0, 0, false, false, \"a\", \"b\") ^err.0()")

-- A keyword that repeats a positional argument, and one that names no parameter; the first error
-- in the keywords' order wins.
/-- info: exception TypeError("f() got multiple values for argument 'a'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %ua.0 : py.Value = py.undef(\"a\")
      %args.0 : py.Value = py.mkTuple(%i1.0)
      %kw.0 : py.Value = py.mkKwargs(%a.0, %i1.0, %b.0, %i1.0)
      %d.0 : py.Value = py.mkTuple(%ua.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"f\", 0, 1, false, false, \"a\") ^err.0()")

/-- info: exception TypeError("f() got an unexpected keyword argument 'b'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %ua.0 : py.Value = py.undef(\"a\")
      %args.0 : py.Value = py.mkTuple(%i1.0)
      %kw.0 : py.Value = py.mkKwargs(%b.0, %i1.0, %a.0, %i1.0)
      %d.0 : py.Value = py.mkTuple(%ua.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"f\", 0, 1, false, false, \"a\") ^err.0()")

-- A keyword that names a positional-only parameter, without `**kw`, gaps: CPython's message, which
-- lists every positional-only parameter that a keyword names, is not modelled yet.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a keyword that names a positional-only parameter" -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.strLit(\"a\")
      %ua.0 : py.Value = py.undef(\"a\")
      %args.0 : py.Value = py.mkTuple()
      %kw.0 : py.Value = py.mkKwargs(%a.0, %i1.0)
      %d.0 : py.Value = py.mkTuple(%ua.0)
      %v.0 : py.Value = py.bindArgs(%args.0, %kw.0, %d.0, \"p\", 1, 1, false, false, \"a\") ^err.0()")

-- `is` on singletons is exact; on two equal ints it depends on CPython's caching, so it gaps.
/-- info: True -/
#guard_msgs in
#eval run (mainTotal "      %a.0 : py.Value = py.noneLit
      %b.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.is(%a.0, %b.0)")

/-- info: True -/
#guard_msgs in
#eval run (mainTotal "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.isNot(%a.0, %b.0)")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "is on two equal immediates depends on CPython's caching" -/
#guard_msgs in
#eval run (mainTotal "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.is(%a.0, %b.0)")

-- A dict display keeps the first key's position and the last value.
/-- info: dict ['a': 3, 'b': 2] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %i.0 : py.Value = py.intLit(1)
      %j.0 : py.Value = py.intLit(2)
      %k.0 : py.Value = py.intLit(3)
      %v.0 : py.Value = py.mkDict(%a.0, %i.0, %b.0, %j.0, %a.0, %k.0) ^err.0()")

-- Keys equal under `==` are one key, as in CPython 3.12: `{1: 1, True: 2}` is `{1: 2}`,
-- `{0.0: 'a', -0.0: 'b'}` is `{0.0: 'b'}`.  `ValuesTest` checks the equality of tuples and ranges.
/-- info: dict [1: 2] -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %j.0 : py.Value = py.intLit(2)
      %t.0 : py.Value = py.boolLit(true)
      %v.0 : py.Value = py.mkDict(%i.0, %i.0, %t.0, %j.0) ^err.0()")

/-- info: dict [0.0: 'b'] -/
#guard_msgs in
#eval run (main "      %z.0 : py.Value = py.floatLit(0.0)
      %n.0 : py.Value = py.floatLit(-0.0)
      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %v.0 : py.Value = py.mkDict(%z.0, %a.0, %n.0, %b.0) ^err.0()")

-- An int key and an equal float key are one key: `{1: 1, 1.0: 1}` is `{1: 1}`.
/-- info: dict [1: 1] -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %f.0 : py.Value = py.floatLit(1.0)
      %v.0 : py.Value = py.mkDict(%i.0, %i.0, %f.0, %i.0) ^err.0()")

-- An odd count of a display's operands gaps; a dict key raises CPython's `TypeError`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: mkDict: operand assumption failed" -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.mkDict(%i.0) ^err.0()")

/-- info: exception TypeError("unhashable type: 'dict'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkDict ^err.0()
      %v.0 : py.Value = py.mkDict(%d.0, %i.0) ^err.0()")

-- `unsupported` names the construct, and gaps.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "construct not translated: yield" -/
#guard_msgs in
#eval run (mainTotal "      %n.0 : py.Value = py.strLit(\"yield\")
      %v.0 : py.Value = py.unsupported(%n.0)")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: py.unsupported: operand assumption failed" -/
#guard_msgs in
#eval run (mainTotal "      %n.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.unsupported(%n.0)")

-- A bytes literal, and `repr`.
/-- info: StrataPython.Dyn.Sem.Value.bytes #[97, 255] -/
#guard_msgs in
#eval run (mainTotal "      %v.0 : py.Value = py.bytesLit(\"a\\u00ff\")")

/-- info: '1' -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.repr(%i.0) ^err.0()")

-- An attribute that `int` lacks raises CPython's `AttributeError`, with its name and object.
/-- info: exception AttributeError("'int' object has no attribute 'x'",), context None, traceback <traceback>, fields [(name, 'x'), (obj, 1)] -/
#guard_msgs in
#eval run (main "      %i.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.attr(%i.0, \"x\") ^err.0()")


-- Operators on built-in values, against CPython 3.12.
/-- info: -4 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(-7)
      %b.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.floorDiv(%a.0, %b.0) ^err.0()")

/-- info: -2 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(7)
      %b.0 : py.Value = py.intLit(-3)
      %v.0 : py.Value = py.mod(%a.0, %b.0) ^err.0()")

/-- info: 0.5 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(2)
      %b.0 : py.Value = py.intLit(-1)
      %v.0 : py.Value = py.pow(%a.0, %b.0) ^err.0()")

/-- info: exception ZeroDivisionError('division by zero',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(0)
      %v.0 : py.Value = py.div(%a.0, %b.0) ^err.0()")

/-- info: exception ValueError('negative shift count',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(-1)
      %v.0 : py.Value = py.lShift(%a.0, %b.0) ^err.0()")

/-- info: 2 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.boolLit(true)
      %b.0 : py.Value = py.boolLit(true)
      %v.0 : py.Value = py.add(%a.0, %b.0) ^err.0()")

/-- info: 2.5 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.floatLit(1.5)
      %b.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.add(%a.0, %b.0) ^err.0()")

/-- info: 'abc' -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"ab\")
      %b.0 : py.Value = py.strLit(\"c\")
      %v.0 : py.Value = py.add(%a.0, %b.0) ^err.0()")

/-- info: 'abab' -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"ab\")
      %b.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.mult(%a.0, %b.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for +: 'int' and 'str'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.add(%a.0, %b.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for <<: 'float' and 'int'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.floatLit(1.5)
      %b.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.lShift(%a.0, %b.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.floatLit(2.5)
      %v.0 : py.Value = py.lt(%a.0, %b.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %v.0 : py.Value = py.lt(%a.0, %b.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.noneLit
      %b.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.eq(%a.0, %b.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.strLit(\"1\")
      %v.0 : py.Value = py.eq(%a.0, %b.0) ^err.0()")

/-- info: exception TypeError("'<' not supported between instances of 'int' and 'str'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.lt(%a.0, %b.0) ^err.0()")

/-- info: exception TypeError("'<' not supported between instances of 'NoneType' and 'NoneType'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.noneLit
      %b.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.lt(%a.0, %b.0) ^err.0()")

/-- info: 1.4142135623730951 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(2)
      %b.0 : py.Value = py.floatLit(0.5)
      %v.0 : py.Value = py.pow(%a.0, %b.0) ^err.0()")

/-- info: exception TypeError("bad operand type for unary -: 'str'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.uSub(%a.0) ^err.0()")

/-- info: exception TypeError("bad operand type for unary ~: 'float'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.floatLit(1.5)
      %v.0 : py.Value = py.invert(%a.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"\")
      %v.0 : py.Value = py.not(%a.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.floatLit(0.0)
      %v.0 : py.Value = py.not(%a.0) ^err.0()")

-- The truth of `NotImplemented` warns in CPython, and the warning records itself in the module's
-- `__warningregistry__`: a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the truth of NotImplemented, which warns, is not modelled yet" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.loadGlobal(\"m\", \"NotImplemented\") ^err.0()
      %v.0 : py.Value = py.not(%a.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(3)
      %v.0 : py.Value = py.not(%a.0) ^err.0()")

-- Tuples compare member by member, the first unequal members deciding.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %c.0 : py.Value = py.intLit(3)
      %x.0 : py.Value = py.mkTuple(%a.0, %b.0)
      %y.0 : py.Value = py.mkTuple(%a.0, %c.0)
      %v.0 : py.Value = py.lt(%x.0, %y.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %x.0 : py.Value = py.mkTuple(%a.0)
      %y.0 : py.Value = py.mkTuple(%a.0, %b.0)
      %v.0 : py.Value = py.lt(%x.0, %y.0) ^err.0()")

/-- info: (1, 1, 1) -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %n.0 : py.Value = py.intLit(3)
      %x.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.mult(%n.0, %x.0) ^err.0()")

-- Containers on built-in values: item access and slices.
/-- info: (1, 2) -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %s.0 : py.Value = py.getSlice(%l.0, %n1.0, %n3.0, %none.0) ^err.0()
      %v.0 : py.Value = py.listToTuple(%s.0)")

/-- info: 'olh' -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"hello\")
      %none.0 : py.Value = py.noneLit()
      %m.0 : py.Value = py.intLit(-2)
      %v.0 : py.Value = py.getSlice(%s.0, %none.0, %none.0, %m.0) ^err.0()")

/-- info: 2 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %t.0 : py.Value = py.boolLit(true)
      %l.0 : py.Value = py.mkList(%a.0, %b.0)
      %v.0 : py.Value = py.getItem(%l.0, %t.0) ^err.0()")

/-- info: exception TypeError('tuple indices must be integers or slices, not str',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %k.0 : py.Value = py.strLit(\"a\")
      %t.0 : py.Value = py.mkTuple(%a.0, %a.0)
      %v.0 : py.Value = py.getItem(%t.0, %k.0) ^err.0()")

/-- info: exception IndexError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %k.0 : py.Value = py.intLit(18446744073709551616)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.getItem(%l.0, %k.0) ^err.0()")

/-- info: exception IndexError('string index out of range',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"ab\")
      %k.0 : py.Value = py.intLit(-3)
      %v.0 : py.Value = py.getItem(%s.0, %k.0) ^err.0()")

/-- info: exception TypeError("'NoneType' object is not subscriptable",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.noneLit()
      %v.0 : py.Value = py.getItem(%a.0, %a.0) ^err.0()")

/-- info: exception ValueError('slice step cannot be zero',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %v.0 : py.Value = py.getSlice(%l.0, %none.0, %none.0, %n0.0) ^err.0()")

-- A zero step raises before the start and the stop are converted: `[1][None:'a':0]`.
/-- info: exception ValueError('slice step cannot be zero',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%n1.0)
      %none.0 : py.Value = py.noneLit()
      %a.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.getSlice(%l.0, %none.0, %a.0, %n0.0) ^err.0()")

-- Writes to a list. A write that changes the length moves `resizes`.
/-- info: list [0, 1, 2, 9, 3, 4], resizes 1 -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %x.0 : py.Value = py.intLit(9)
      %y.0 : py.Value = py.mkList(%x.0)
      %k.0 : py.Value = py.mkSlice(%n3.0, %n1.0, %none.0)
      %u.0 : base.Unit = py.setItem(%l.0, %k.0, %y.0) ^err.0()
      %v.0 : py.Value = py.iMult(%l.0, %n1.0) ^err.0()")

/-- info: (0, 7, 2, 7, 4) -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %x.0 : py.Value = py.intLit(7)
      %y.0 : py.Value = py.mkTuple(%x.0, %x.0)
      %k.0 : py.Value = py.mkSlice(%n1.0, %none.0, %n2.0)
      %u.0 : base.Unit = py.setItem(%l.0, %k.0, %y.0) ^err.0()
      %v.0 : py.Value = py.listToTuple(%l.0)")

/-- info: exception ValueError('attempt to assign sequence of size 2 to extended slice of size 3',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %y.0 : py.Value = py.mkTuple(%n0.0, %n0.0)
      %k.0 : py.Value = py.mkSlice(%none.0, %none.0, %n2.0)
      %u.0 : base.Unit = py.setItem(%l.0, %k.0, %y.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError('must assign iterable to extended slice',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %k.0 : py.Value = py.mkSlice(%n1.0, %n2.0, %none.0)
      %u.0 : base.Unit = py.setItem(%l.0, %k.0, %n1.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: (1, 3) -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %m.0 : py.Value = py.intLit(-2)
      %k.0 : py.Value = py.mkSlice(%none.0, %none.0, %m.0)
      %u.0 : base.Unit = py.delItem(%l.0, %k.0) ^err.0()
      %v.0 : py.Value = py.listToTuple(%l.0)")

/-- info: exception IndexError('list assignment index out of range',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %k.0 : py.Value = py.intLit(5)
      %u.0 : base.Unit = py.setItem(%l.0, %k.0, %n1.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError('list indices must be integers or slices, not str',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %k.0 : py.Value = py.strLit(\"x\")
      %u.0 : base.Unit = py.delItem(%l.0, %k.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError("'tuple' object doesn't support item deletion",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkTuple(%a.0)
      %u.0 : base.Unit = py.delItem(%t.0, %a.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError("'int' object does not support item deletion",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %u.0 : base.Unit = py.delItem(%a.0, %a.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError("'str' object does not support item assignment",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %s.0 : py.Value = py.strLit(\"a\")
      %u.0 : base.Unit = py.setItem(%s.0, %a.0, %a.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

-- `+=` and `*=` change a list in place and give it back.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %l.0 : py.Value = py.mkList(%a.0)
      %t.0 : py.Value = py.strLit(\"xy\")
      %r.0 : py.Value = py.iAdd(%l.0, %t.0) ^err.0()
      %v.0 : py.Value = py.is(%r.0, %l.0)")

/-- info: list [0, 'x', 'y'], resizes 1 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %l.0 : py.Value = py.mkList(%a.0)
      %t.0 : py.Value = py.strLit(\"xy\")
      %v.0 : py.Value = py.iAdd(%l.0, %t.0) ^err.0()")

/-- info: (0, 1, 0, 1) -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %b.0 : py.Value = py.intLit(1)
      %n.0 : py.Value = py.intLit(2)
      %l.0 : py.Value = py.mkList(%a.0, %b.0)
      %r.0 : py.Value = py.iMult(%l.0, %n.0) ^err.0()
      %v.0 : py.Value = py.listToTuple(%l.0)")

/-- info: exception TypeError("'int' object is not iterable",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.iAdd(%l.0, %a.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for -=: 'int' and 'str'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.strLit(\"x\")
      %v.0 : py.Value = py.iSub(%a.0, %s.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for **=: 'int' and 'str'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.strLit(\"x\")
      %v.0 : py.Value = py.iPow(%a.0, %s.0) ^err.0()")

-- Operators on lists, and the messages of `+` and `*` on sequences.
/-- info: list [1, 2, 1, 2], resizes 0 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %l.0 : py.Value = py.mkList(%a.0, %b.0)
      %v.0 : py.Value = py.mult(%l.0, %b.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for -: 'list' and 'list'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.sub(%l.0, %l.0) ^err.0()")

/-- info: exception TypeError('can only concatenate list (not "tuple") to list',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %t.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.add(%l.0, %t.0) ^err.0()")

/-- info: exception TypeError('can only concatenate str (not "int") to str',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.add(%s.0, %a.0) ^err.0()")

/-- info: exception TypeError("can't concat str to bytes",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %b.0 : py.Value = py.bytesLit(\"a\")
      %s.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.add(%b.0, %s.0) ^err.0()")

/-- info: exception TypeError("can't multiply sequence by non-int of type 'float'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %f.0 : py.Value = py.floatLit(1.5)
      %s.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.mult(%f.0, %s.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %c.0 : py.Value = py.intLit(3)
      %x.0 : py.Value = py.mkList(%a.0, %b.0)
      %y.0 : py.Value = py.mkList(%a.0, %c.0)
      %v.0 : py.Value = py.lt(%x.0, %y.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %x.0 : py.Value = py.mkList(%a.0)
      %y.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.eq(%x.0, %y.0) ^err.0()")

/-- info: exception TypeError("'<' not supported between instances of 'list' and 'tuple'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %x.0 : py.Value = py.mkList(%a.0)
      %y.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.lt(%x.0, %y.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %l.0 : py.Value = py.mkList()
      %v.0 : py.Value = py.not(%l.0) ^err.0()")

-- Two dicts compare entry by entry.
/-- info: True -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.mkDict() ^err.0()
      %v.0 : py.Value = py.eq(%d.0, %d.0) ^err.0()")

-- Membership.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %l.0 : py.Value = py.mkList(%a.0, %b.0)
      %v.0 : py.Value = py.in(%b.0, %l.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"bc\")
      %b.0 : py.Value = py.strLit(\"abc\")
      %v.0 : py.Value = py.notIn(%a.0, %b.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %t.0 : py.Value = py.boolLit(true)
      %b.0 : py.Value = py.bytesLit(\"\\u0001\")
      %v.0 : py.Value = py.in(%t.0, %b.0) ^err.0()")

/-- info: exception TypeError("'in <string>' requires string as left operand, not int",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.strLit(\"a\")
      %v.0 : py.Value = py.in(%a.0, %s.0) ^err.0()")

/-- info: exception TypeError("argument of type 'int' is not iterable",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.in(%a.0, %a.0) ^err.0()")

-- Unpacking.
/-- info: exception ValueError('not enough values to unpack (expected 2, got 1)',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.unpackSeq(%l.0, 2) ^err.0()")

/-- info: exception ValueError('too many values to unpack (expected 2)',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"abc\")
      %v.0 : py.Value = py.unpackSeq(%s.0, 2) ^err.0()")

/-- info: exception TypeError('cannot unpack non-iterable int object',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

/-- info: exception ValueError('not enough values to unpack (expected at least 2, got 1)',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.unpackEx(%l.0, 1, 1) ^err.0()")

/-- info: (2, 3) -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %u.0 : py.Value = py.unpackEx(%l.0, 2, 1) ^err.0()
      %m.0 : py.Value = py.tupleGet(%u.0, 2)
      %v.0 : py.Value = py.listToTuple(%m.0)")

/-- info: 4 -/
#guard_msgs in
#eval run (main "      %n0.0 : py.Value = py.intLit(0)
      %n1.0 : py.Value = py.intLit(1)
      %n2.0 : py.Value = py.intLit(2)
      %n3.0 : py.Value = py.intLit(3)
      %n4.0 : py.Value = py.intLit(4)
      %l.0 : py.Value = py.mkList(%n0.0, %n1.0, %n2.0, %n3.0, %n4.0)
      %none.0 : py.Value = py.noneLit()
      %u.0 : py.Value = py.unpackEx(%l.0, 2, 1) ^err.0()
      %v.0 : py.Value = py.tupleGet(%u.0, 3)")

-- `*x` in a list display.
/-- info: list [1, 'x', 'y'], resizes 1 -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.strLit(\"xy\")
      %v.0 : py.Value = py.mkList(%a.0)
      %u.0 : base.Unit = py.listExtend(%v.0, %s.0) ^err.0()")

-- The truth and the hash of an undefined value stop with plain gaps, not model invariants: a
-- consumer that checks a contract's requires one at a time may reach them.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the truth of an undefined value" -/
#guard_msgs in
#eval run (main "      %u.0 : py.Value = py.undef(\"x\")
      %v.0 : py.Value = py.not(%u.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the hash of an undefined value" -/
#guard_msgs in
#eval run (main "      %u.0 : py.Value = py.undef(\"x\")
      %v.0 : py.Value = py.mkSet(%u.0) ^err.0()")

-- A set display of constants is `py.constSet`, whose layout the semantics doesn't assume: iterating
-- it stops with a gap, while `in` and `==` give CPython's results.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "iterating a set whose order is not CPython's" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(7)
      %b.0 : py.Value = py.intLit(15)
      %s.0 : py.Value = py.constSet(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.mkList()
      %w.0 : base.Unit = py.listExtend(%v.0, %s.0) ^err.0()")

/-- info: (True, True) -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(7)
      %b.0 : py.Value = py.intLit(15)
      %s.0 : py.Value = py.constSet(%a.0, %b.0) ^err.0()
      %t.0 : py.Value = py.mkSet(%b.0, %a.0) ^err.0()
      %q.0 : py.Value = py.eq(%s.0, %t.0) ^err.0()
      %i.0 : py.Value = py.in(%a.0, %s.0) ^err.0()
      %v.0 : py.Value = py.mkTuple(%q.0, %i.0)")

/-- info: exception TypeError('Value after * must be an iterable, not int',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %u.0 : base.Unit = py.listExtend(%l.0, %a.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: list [1, 2], resizes 1 -/
#guard_msgs in
#eval run (mainTotal "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.mkList(%a.0)
      %u.0 : base.Unit = py.listAppend(%v.0, %b.0)")


-- Dicts.
/-- info: 'a' -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %v.0 : py.Value = py.getItem(%d.0, %k1.0) ^err.0()")

/-- info: exception KeyError(2,), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %k.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.getItem(%d.0, %k.0) ^err.0()")

/-- info: 'a' -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %k.0 : py.Value = py.floatLit(1.0)
      %v.0 : py.Value = py.getItem(%d.0, %k.0) ^err.0()")

/-- info: exception TypeError("unhashable type: 'list'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %l.0 : py.Value = py.mkList()
      %v.0 : py.Value = py.getItem(%d.0, %l.0) ^err.0()")

/-- info: exception TypeError("unhashable type: 'list'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %l.0 : py.Value = py.mkList()
      %t.0 : py.Value = py.mkTuple(%k1.0, %l.0)
      %v.0 : py.Value = py.in(%t.0, %d.0) ^err.0()")

/-- info: 'x' -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.intLit(2)
      %x.0 : py.Value = py.strLit(\"x\")
      %t.0 : py.Value = py.mkTuple(%a.0, %b.0)
      %u.0 : py.Value = py.mkTuple(%a.0, %b.0)
      %d.0 : py.Value = py.mkDict(%t.0, %x.0) ^err.0()
      %v.0 : py.Value = py.getItem(%d.0, %u.0) ^err.0()")

-- A subscript and `in` look a key up with `PyReads.dictFindAt`, and `dict.get` with
-- `PyReads.dictFind`: on a dict, both find the same entries.  `1` and `1.0` find `'a'`, an equal
-- tuple finds `'x'`, and `2` finds nothing.
/-- info: ('a', True, 'a', 'a', True, 'a', 'x', True, 'x', False, None) -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k2.0 : py.Value = py.intLit(2)
      %k3.0 : py.Value = py.intLit(3)
      %f1.0 : py.Value = py.floatLit(1.0)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %sx.0 : py.Value = py.strLit(\"x\")
      %t.0 : py.Value = py.mkTuple(%k1.0, %k2.0)
      %u.0 : py.Value = py.mkTuple(%k1.0, %k2.0)
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0, %t.0, %sx.0) ^err.0()
      %g.0 : py.Value = py.attr(%d.0, \"get\") ^err.0()
      %kw.0 : py.Value = py.mkKwargs
      %a1.0 : py.Value = py.getItem(%d.0, %k1.0) ^err.0()
      %b1.0 : py.Value = py.in(%k1.0, %d.0) ^err.0()
      %x1.0 : py.Value = py.mkTuple(%k1.0)
      %c1.0 : py.Value = py.call(%g.0, %x1.0, %kw.0) ^err.0()
      %a2.0 : py.Value = py.getItem(%d.0, %f1.0) ^err.0()
      %b2.0 : py.Value = py.in(%f1.0, %d.0) ^err.0()
      %x2.0 : py.Value = py.mkTuple(%f1.0)
      %c2.0 : py.Value = py.call(%g.0, %x2.0, %kw.0) ^err.0()
      %a3.0 : py.Value = py.getItem(%d.0, %u.0) ^err.0()
      %b3.0 : py.Value = py.in(%u.0, %d.0) ^err.0()
      %x3.0 : py.Value = py.mkTuple(%u.0)
      %c3.0 : py.Value = py.call(%g.0, %x3.0, %kw.0) ^err.0()
      %b4.0 : py.Value = py.in(%k2.0, %d.0) ^err.0()
      %x4.0 : py.Value = py.mkTuple(%k2.0)
      %c4.0 : py.Value = py.call(%g.0, %x4.0, %kw.0) ^err.0()
      %v.0 : py.Value = py.mkTuple(%a1.0, %b1.0, %c1.0, %a2.0, %b2.0, %c2.0, %a3.0, %b3.0, %c3.0, %b4.0, %c4.0)")

/-- info: True -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %t.0 : py.Value = py.boolLit(true)
      %v.0 : py.Value = py.in(%t.0, %d.0) ^err.0()")

/-- info: dict [1: 'b', 3: 'b', 'a': 1] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %u.0 : base.Unit = py.setItem(%d.0, %k1.0, %sb.0) ^err.0()
      %w.0 : base.Unit = py.dictSet(%d.0, %sa.0, %k1.0) ^err.0()
      %v.0 : py.Value = py.iBitOr(%d.0, %d.0) ^err.0()")

/-- info: dict [3: 'b'] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %u.0 : base.Unit = py.delItem(%d.0, %k1.0) ^err.0()
      %v.0 : py.Value = py.iBitOr(%d.0, %d.0) ^err.0()")

/-- info: exception KeyError(2,), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %k.0 : py.Value = py.intLit(2)
      %u.0 : base.Unit = py.delItem(%d.0, %k.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %f.0 : py.Value = py.mkDict(%k3.0, %sb.0, %k1.0, %sa.0) ^err.0()
      %v.0 : py.Value = py.eq(%d.0, %f.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %f.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sa.0) ^err.0()
      %v.0 : py.Value = py.eq(%d.0, %f.0) ^err.0()")

/-- info: exception TypeError("'<' not supported between instances of 'dict' and 'dict'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %v.0 : py.Value = py.lt(%d.0, %d.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for +: 'dict' and 'dict'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %v.0 : py.Value = py.add(%d.0, %d.0) ^err.0()")

/-- info: dict [1: 'a', 3: 'a', 2: 'b'] -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %k2.0 : py.Value = py.intLit(2)
      %f.0 : py.Value = py.mkDict(%k3.0, %sa.0, %k2.0, %sb.0) ^err.0()
      %v.0 : py.Value = py.bitOr(%d.0, %f.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %k2.0 : py.Value = py.intLit(2)
      %f.0 : py.Value = py.mkDict(%k2.0, %sb.0) ^err.0()
      %o.0 : py.Value = py.bitOr(%d.0, %f.0) ^err.0()
      %v.0 : py.Value = py.is(%o.0, %d.0)")

/-- info: (1, 3) -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%d.0, 2) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.mkDict() ^err.0()
      %v.0 : py.Value = py.not(%d.0) ^err.0()")

/-- info: None -/
#guard_msgs in
#eval run (main "      %d.0 : py.Value = py.mkDict() ^err.0()
      %k.0 : py.Value = py.strLit(\"x\")
      %n.0 : py.Value = py.noneLit()
      %v.0 : py.Value = py.getOptionalItem(%d.0, %k.0, %n.0) ^err.0()")

/-- info: 'a' -/
#guard_msgs in
#eval run (main "      %k1.0 : py.Value = py.intLit(1)
      %k3.0 : py.Value = py.intLit(3)
      %sa.0 : py.Value = py.strLit(\"a\")
      %sb.0 : py.Value = py.strLit(\"b\")
      %d.0 : py.Value = py.mkDict(%k1.0, %sa.0, %k3.0, %sb.0) ^err.0()
      %n.0 : py.Value = py.noneLit()
      %v.0 : py.Value = py.getOptionalItem(%d.0, %k1.0, %n.0) ^err.0()")

/-- info: (0, 1, 1, 2, 2) -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %b.0 : py.Value = py.intLit(1)
      %c.0 : py.Value = py.intLit(2)
      %n.0 : py.Value = py.noneLit()
      %l.0 : py.Value = py.mkList(%a.0, %b.0, %c.0)
      %d.0 : py.Value = py.mkDict(%b.0, %a.0, %c.0, %a.0) ^err.0()
      %u.0 : base.Unit = py.setItem(%l.0, %c.0, %c.0) ^err.0()
      %k.0 : py.Value = py.mkSlice(%c.0, %c.0, %n.0)
      %w.0 : base.Unit = py.setItem(%l.0, %k.0, %d.0) ^err.0()
      %v.0 : py.Value = py.listToTuple(%l.0)")


-- Sets: a display adds its elements in order, and the table is CPython's.
/-- info: (1, 33, 2, 9, 17, 25) -/
#guard_msgs in
#eval run (main "      %i1.0 : py.Value = py.intLit(1)
      %i2.0 : py.Value = py.intLit(9)
      %i3.0 : py.Value = py.intLit(17)
      %i4.0 : py.Value = py.intLit(25)
      %i5.0 : py.Value = py.intLit(33)
      %i6.0 : py.Value = py.intLit(2)
      %s.0 : py.Value = py.mkSet(%i1.0, %i2.0, %i3.0, %i4.0, %i5.0, %i6.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 6) ^err.0()")

/-- info: (17, 9, 1) -/
#guard_msgs in
#eval run (main "      %i7.0 : py.Value = py.intLit(17)
      %i8.0 : py.Value = py.intLit(9)
      %i9.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.mkSet(%i7.0, %i8.0, %i9.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 3) ^err.0()")

/-- info: (2, 3) -/
#guard_msgs in
#eval run (main "      %i10.0 : py.Value = py.intLit(1)
      %i11.0 : py.Value = py.intLit(2)
      %i12.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i10.0, %i11.0, %i12.0) ^err.0()
      %i13.0 : py.Value = py.intLit(3)
      %i14.0 : py.Value = py.intLit(2)
      %i15.0 : py.Value = py.intLit(9)
      %b.0 : py.Value = py.mkSet(%i13.0, %i14.0, %i15.0) ^err.0()
      %s.0 : py.Value = py.bitAnd(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 2) ^err.0()")

-- `s & s` is a copy of `s`, whose table order differs from a walk's.
/-- info: (1, 33, 2, 17, 9, 25) -/
#guard_msgs in
#eval run (main "      %i16.0 : py.Value = py.intLit(1)
      %i17.0 : py.Value = py.intLit(9)
      %i18.0 : py.Value = py.intLit(17)
      %i19.0 : py.Value = py.intLit(25)
      %i20.0 : py.Value = py.intLit(33)
      %i21.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i16.0, %i17.0, %i18.0, %i19.0, %i20.0, %i21.0) ^err.0()
      %s.0 : py.Value = py.bitAnd(%a.0, %a.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 6) ^err.0()")

/-- info: (1, 2, 33, 9, 17, 25) -/
#guard_msgs in
#eval run (main "      %i22.0 : py.Value = py.intLit(1)
      %i23.0 : py.Value = py.intLit(9)
      %i24.0 : py.Value = py.intLit(17)
      %i25.0 : py.Value = py.intLit(25)
      %i26.0 : py.Value = py.intLit(33)
      %i27.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i22.0, %i23.0, %i24.0, %i25.0, %i26.0, %i27.0) ^err.0()
      %i28.0 : py.Value = py.intLit(1)
      %i29.0 : py.Value = py.intLit(9)
      %i30.0 : py.Value = py.intLit(17)
      %i31.0 : py.Value = py.intLit(25)
      %i32.0 : py.Value = py.intLit(33)
      %i33.0 : py.Value = py.intLit(2)
      %b.0 : py.Value = py.mkSet(%i28.0, %i29.0, %i30.0, %i31.0, %i32.0, %i33.0) ^err.0()
      %s.0 : py.Value = py.bitAnd(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 6) ^err.0()")

/-- info: (1, 2, 3, 17, 9) -/
#guard_msgs in
#eval run (main "      %i34.0 : py.Value = py.intLit(1)
      %i35.0 : py.Value = py.intLit(2)
      %i36.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i34.0, %i35.0, %i36.0) ^err.0()
      %i37.0 : py.Value = py.intLit(9)
      %i38.0 : py.Value = py.intLit(17)
      %b.0 : py.Value = py.mkSet(%i37.0, %i38.0) ^err.0()
      %s.0 : py.Value = py.bitOr(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 5) ^err.0()")

/-- info: (1, 2, 4, 5, 6, 7, 8, 9) -/
#guard_msgs in
#eval run (main "      %i39.0 : py.Value = py.intLit(1)
      %i40.0 : py.Value = py.intLit(2)
      %i41.0 : py.Value = py.intLit(3)
      %i42.0 : py.Value = py.intLit(4)
      %i43.0 : py.Value = py.intLit(5)
      %i44.0 : py.Value = py.intLit(6)
      %i45.0 : py.Value = py.intLit(7)
      %i46.0 : py.Value = py.intLit(8)
      %i47.0 : py.Value = py.intLit(9)
      %a.0 : py.Value = py.mkSet(%i39.0, %i40.0, %i41.0, %i42.0, %i43.0, %i44.0, %i45.0, %i46.0, %i47.0) ^err.0()
      %i48.0 : py.Value = py.intLit(3)
      %b.0 : py.Value = py.mkSet(%i48.0) ^err.0()
      %s.0 : py.Value = py.sub(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 8) ^err.0()")

/-- info: (1, 2) -/
#guard_msgs in
#eval run (main "      %i49.0 : py.Value = py.intLit(1)
      %i50.0 : py.Value = py.intLit(2)
      %i51.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i49.0, %i50.0, %i51.0) ^err.0()
      %i52.0 : py.Value = py.intLit(3)
      %i53.0 : py.Value = py.intLit(4)
      %b.0 : py.Value = py.mkSet(%i52.0, %i53.0) ^err.0()
      %s.0 : py.Value = py.sub(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 2) ^err.0()")

/-- info: (1, 2, 4) -/
#guard_msgs in
#eval run (main "      %i54.0 : py.Value = py.intLit(1)
      %i55.0 : py.Value = py.intLit(2)
      %i56.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i54.0, %i55.0, %i56.0) ^err.0()
      %i57.0 : py.Value = py.intLit(3)
      %i58.0 : py.Value = py.intLit(4)
      %b.0 : py.Value = py.mkSet(%i57.0, %i58.0) ^err.0()
      %s.0 : py.Value = py.bitXor(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 3) ^err.0()")

/-- info: (8, 16, 0, 24) -/
#guard_msgs in
#eval run (main "      %i59.0 : py.Value = py.intLit(8)
      %i60.0 : py.Value = py.intLit(16)
      %i61.0 : py.Value = py.intLit(0)
      %a.0 : py.Value = py.mkSet(%i59.0, %i60.0, %i61.0) ^err.0()
      %i62.0 : py.Value = py.intLit(24)
      %b.0 : py.Value = py.mkSet(%i62.0) ^err.0()
      %s.0 : py.Value = py.bitOr(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 4) ^err.0()")

-- `&=` replaces the set's table in place.
/-- info: (2, 3) -/
#guard_msgs in
#eval run (main "      %i63.0 : py.Value = py.intLit(1)
      %i64.0 : py.Value = py.intLit(2)
      %i65.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i63.0, %i64.0, %i65.0) ^err.0()
      %i66.0 : py.Value = py.intLit(2)
      %i67.0 : py.Value = py.intLit(3)
      %i68.0 : py.Value = py.intLit(4)
      %b.0 : py.Value = py.mkSet(%i66.0, %i67.0, %i68.0) ^err.0()
      %s.0 : py.Value = py.iBitAnd(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %i69.0 : py.Value = py.intLit(1)
      %i70.0 : py.Value = py.intLit(2)
      %i71.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i69.0, %i70.0, %i71.0) ^err.0()
      %i72.0 : py.Value = py.intLit(2)
      %i73.0 : py.Value = py.intLit(3)
      %i74.0 : py.Value = py.intLit(4)
      %b.0 : py.Value = py.mkSet(%i72.0, %i73.0, %i74.0) ^err.0()
      %s.0 : py.Value = py.iBitAnd(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.is(%s.0, %a.0)")

/-- info: (1, 9, 17) -/
#guard_msgs in
#eval run (main "      %i75.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.mkSet(%i75.0) ^err.0()
      %i76.0 : py.Value = py.intLit(9)
      %i77.0 : py.Value = py.intLit(17)
      %b.0 : py.Value = py.mkSet(%i76.0, %i77.0) ^err.0()
      %s.0 : py.Value = py.iBitOr(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 3) ^err.0()")

/-- info: (1, 3) -/
#guard_msgs in
#eval run (main "      %i78.0 : py.Value = py.intLit(1)
      %i79.0 : py.Value = py.intLit(2)
      %i80.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i78.0, %i79.0, %i80.0) ^err.0()
      %i81.0 : py.Value = py.intLit(2)
      %b.0 : py.Value = py.mkSet(%i81.0) ^err.0()
      %s.0 : py.Value = py.iSub(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

/-- info: (1, 3) -/
#guard_msgs in
#eval run (main "      %i82.0 : py.Value = py.intLit(1)
      %i83.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i82.0, %i83.0) ^err.0()
      %i84.0 : py.Value = py.intLit(2)
      %i85.0 : py.Value = py.intLit(3)
      %b.0 : py.Value = py.mkSet(%i84.0, %i85.0) ^err.0()
      %s.0 : py.Value = py.iBitXor(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

/-- info: () -/
#guard_msgs in
#eval run (main "      %i86.0 : py.Value = py.intLit(1)
      %i87.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i86.0, %i87.0) ^err.0()
      %s.0 : py.Value = py.iSub(%a.0, %a.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 0) ^err.0()")

/-- info: (1, 2, 3) -/
#guard_msgs in
#eval run (main "      %i90.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.mkSet(%i90.0) ^err.0()
      %i88.0 : py.Value = py.intLit(3)
      %i89.0 : py.Value = py.intLit(2)
      %t.0 : py.Value = py.mkTuple(%i88.0, %i89.0)
      %u.0 : base.Unit = py.setUpdate(%a.0, %t.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 3) ^err.0()")

-- Equal numbers are one member: the first one stays.
/-- info: (1.0,) -/
#guard_msgs in
#eval run (main "      %f.0 : py.Value = py.floatLit(1.0)
      %o.0 : py.Value = py.intLit(1)
      %s.0 : py.Value = py.mkSet(%f.0, %o.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 1) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %i91.0 : py.Value = py.intLit(1)
      %i92.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i91.0, %i92.0) ^err.0()
      %i93.0 : py.Value = py.intLit(1)
      %i94.0 : py.Value = py.intLit(2)
      %i95.0 : py.Value = py.intLit(3)
      %b.0 : py.Value = py.mkSet(%i93.0, %i94.0, %i95.0) ^err.0()
      %v.0 : py.Value = py.lt(%a.0, %b.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %i96.0 : py.Value = py.intLit(1)
      %i97.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i96.0, %i97.0) ^err.0()
      %i98.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.mkSet(%i98.0) ^err.0()
      %v.0 : py.Value = py.ltE(%a.0, %b.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %i99.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.mkSet(%i99.0) ^err.0()
      %v.0 : py.Value = py.gt(%a.0, %a.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %i100.0 : py.Value = py.intLit(1)
      %i101.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i100.0, %i101.0) ^err.0()
      %i102.0 : py.Value = py.intLit(2)
      %i103.0 : py.Value = py.intLit(1)
      %b.0 : py.Value = py.mkSet(%i102.0, %i103.0) ^err.0()
      %v.0 : py.Value = py.eq(%a.0, %b.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %i104.0 : py.Value = py.intLit(1)
      %i105.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i104.0, %i105.0) ^err.0()
      %k.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.in(%k.0, %a.0) ^err.0()")

-- A set of strs has an order that depends on the hash seed: `in` works, iterating gaps.
/-- info: True -/
#guard_msgs in
#eval run (main "      %x.0 : py.Value = py.strLit(\"a\")
      %y.0 : py.Value = py.strLit(\"b\")
      %a.0 : py.Value = py.mkSet(%x.0, %y.0) ^err.0()
      %v.0 : py.Value = py.in(%x.0, %a.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "iterating a set whose order is not CPython's" -/
#guard_msgs in
#eval run (main "      %x.0 : py.Value = py.strLit(\"a\")
      %y.0 : py.Value = py.strLit(\"b\")
      %a.0 : py.Value = py.mkSet(%x.0, %y.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

/-- info: exception TypeError("unhashable type: 'list'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %l.0 : py.Value = py.mkList()
      %v.0 : py.Value = py.mkSet(%l.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for +: 'set' and 'set'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i106.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.mkSet(%i106.0) ^err.0()
      %v.0 : py.Value = py.add(%a.0, %a.0) ^err.0()")

/-- info: exception TypeError("unsupported operand type(s) for |: 'set' and 'list'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %i107.0 : py.Value = py.intLit(1)
      %a.0 : py.Value = py.mkSet(%i107.0) ^err.0()
      %l.0 : py.Value = py.mkList()
      %v.0 : py.Value = py.bitOr(%a.0, %l.0) ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.mkSet() ^err.0()
      %v.0 : py.Value = py.not(%a.0) ^err.0()")

-- A set built by walking a set whose order is not CPython's has an inexact order too.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "iterating a set whose order is not CPython's" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"a\")
      %i101.0 : py.Value = py.intLit(7)
      %i102.0 : py.Value = py.intLit(15)
      %src.0 : py.Value = py.mkSet(%a.0, %i101.0, %i102.0) ^err.0()
      %r.0 : py.Value = py.mkSet(%a.0) ^err.0()
      %u.0 : py.Value = py.iSub(%src.0, %r.0) ^err.0()
      %i103.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkSet(%i103.0) ^err.0()
      %w.0 : py.Value = py.iBitOr(%t.0, %src.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%t.0, 3) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "iterating a set whose order is not CPython's" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.strLit(\"a\")
      %i104.0 : py.Value = py.intLit(7)
      %i105.0 : py.Value = py.intLit(15)
      %src.0 : py.Value = py.mkSet(%a.0, %i104.0, %i105.0) ^err.0()
      %r.0 : py.Value = py.mkSet(%a.0) ^err.0()
      %u.0 : py.Value = py.iSub(%src.0, %r.0) ^err.0()
      %i106.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkSet(%i106.0) ^err.0()
      %w.0 : py.Value = py.iBitXor(%t.0, %src.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%t.0, 3) ^err.0()")

-- `a | a` is a copy of `a`.
/-- info: (8, 1, 2) -/
#guard_msgs in
#eval run (main "      %i107.0 : py.Value = py.intLit(8)
      %i108.0 : py.Value = py.intLit(1)
      %i109.0 : py.Value = py.intLit(2)
      %a.0 : py.Value = py.mkSet(%i107.0, %i108.0, %i109.0) ^err.0()
      %s.0 : py.Value = py.bitOr(%a.0, %a.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 3) ^err.0()")

-- `-=` resizes the dummies away when they fill more than a quarter of the table.
/-- info: (1, 8) -/
#guard_msgs in
#eval run (main "      %i110.0 : py.Value = py.intLit(8)
      %i111.0 : py.Value = py.intLit(1)
      %i112.0 : py.Value = py.intLit(2)
      %i113.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i110.0, %i111.0, %i112.0, %i113.0) ^err.0()
      %i114.0 : py.Value = py.intLit(2)
      %i115.0 : py.Value = py.intLit(3)
      %b.0 : py.Value = py.mkSet(%i114.0, %i115.0) ^err.0()
      %s.0 : py.Value = py.iSub(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

-- A merge into a set that holds only dummies copies the other set's slots.
/-- info: (15, 7) -/
#guard_msgs in
#eval run (main "      %i116.0 : py.Value = py.intLit(1)
      %i117.0 : py.Value = py.intLit(2)
      %i118.0 : py.Value = py.intLit(3)
      %a.0 : py.Value = py.mkSet(%i116.0, %i117.0, %i118.0) ^err.0()
      %i119.0 : py.Value = py.intLit(1)
      %i120.0 : py.Value = py.intLit(2)
      %i121.0 : py.Value = py.intLit(3)
      %b.0 : py.Value = py.mkSet(%i119.0, %i120.0, %i121.0) ^err.0()
      %s.0 : py.Value = py.iBitXor(%a.0, %b.0) ^err.0()
      %i122.0 : py.Value = py.intLit(7)
      %i123.0 : py.Value = py.intLit(15)
      %c.0 : py.Value = py.mkSet(%i122.0, %i123.0) ^err.0()
      %t.0 : py.Value = py.iBitOr(%a.0, %c.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%a.0, 2) ^err.0()")

-- `|` of a class asks `type.__or__`, or `type.__ror__` of a class on the right, which make a
-- `types.UnionType`.
/-- info: 'int | str' -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %b.0 : py.Value = py.loadGlobal(\"m\", \"str\") ^err.0()
      %u.0 : py.Value = py.bitOr(%a.0, %b.0) ^err.0()
      %v.0 : py.Value = py.repr(%u.0) ^err.0()")

/-- info: 'None | int' -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %b.0 : py.Value = py.noneLit()
      %u.0 : py.Value = py.bitOr(%b.0, %a.0) ^err.0()
      %v.0 : py.Value = py.repr(%u.0) ^err.0()")

-- A NaN is equal to itself inside a container in CPython; the model doesn't know identity.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "comparing values whose identity is unknown and that are not equal (a NaN)" -/
#guard_msgs in
#eval run (main "      %big.0 : py.Value = py.floatLit(1e308)
      %ten.0 : py.Value = py.floatLit(10.0)
      %inf.0 : py.Value = py.mult(%big.0, %ten.0) ^err.0()
      %x.0 : py.Value = py.sub(%inf.0, %inf.0) ^err.0()
      %l.0 : py.Value = py.mkList(%x.0)
      %m.0 : py.Value = py.mkList(%x.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "comparing values whose identity is unknown and that are not equal (a NaN)" -/
#guard_msgs in
#eval run (main "      %big.0 : py.Value = py.floatLit(1e308)
      %ten.0 : py.Value = py.floatLit(10.0)
      %inf.0 : py.Value = py.mult(%big.0, %ten.0) ^err.0()
      %x.0 : py.Value = py.sub(%inf.0, %inf.0) ^err.0()
      %l.0 : py.Value = py.mkList(%x.0)
      %v.0 : py.Value = py.in(%x.0, %l.0) ^err.0()")

-- The same NaN one level down, in a tuple: comparing the two tuples skips `is`, and the gap comes
-- from their members.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "comparing values whose identity is unknown and that are not equal (a NaN)" -/
#guard_msgs in
#eval run (main "      %big.0 : py.Value = py.floatLit(1e308)
      %ten.0 : py.Value = py.floatLit(10.0)
      %inf.0 : py.Value = py.mult(%big.0, %ten.0) ^err.0()
      %x.0 : py.Value = py.sub(%inf.0, %inf.0) ^err.0()
      %t.0 : py.Value = py.mkTuple(%x.0)
      %l.0 : py.Value = py.mkList(%t.0)
      %m.0 : py.Value = py.mkList(%t.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "comparing values whose identity is unknown and that are not equal (a NaN)" -/
#guard_msgs in
#eval run (main "      %big.0 : py.Value = py.floatLit(1e308)
      %ten.0 : py.Value = py.floatLit(10.0)
      %inf.0 : py.Value = py.mult(%big.0, %ten.0) ^err.0()
      %x.0 : py.Value = py.sub(%inf.0, %inf.0) ^err.0()
      %t.0 : py.Value = py.mkTuple(%x.0)
      %l.0 : py.Value = py.mkList(%t.0)
      %v.0 : py.Value = py.in(%t.0, %l.0) ^err.0()")

/-- info: False -/
#guard_msgs in
#eval run (main "      %big.0 : py.Value = py.floatLit(1e308)
      %ten.0 : py.Value = py.floatLit(10.0)
      %inf.0 : py.Value = py.mult(%big.0, %ten.0) ^err.0()
      %x.0 : py.Value = py.sub(%inf.0, %inf.0) ^err.0()
      %o.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%x.0)
      %m.0 : py.Value = py.mkList(%o.0, %o.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

-- A repetition count beyond a C index raises `OverflowError`; an empty sequence stays empty.
/-- info: exception OverflowError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"a\")
      %n.0 : py.Value = py.intLit(-1267650600228229401496703205376)
      %v.0 : py.Value = py.mult(%s.0, %n.0) ^err.0()")

/-- info: exception OverflowError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"\")
      %n.0 : py.Value = py.intLit(1267650600228229401496703205376)
      %v.0 : py.Value = py.mult(%s.0, %n.0) ^err.0()")

/-- info: list [], resizes 0 -/
#guard_msgs in
#eval run (main "      %l.0 : py.Value = py.mkList()
      %n.0 : py.Value = py.intLit(1099511627776)
      %v.0 : py.Value = py.mult(%l.0, %n.0) ^err.0()")

/-- info: list [], resizes 0 -/
#guard_msgs in
#eval run (main "      %v.0 : py.Value = py.mkList()
      %n.0 : py.Value = py.intLit(1099511627776)
      %r.0 : py.Value = py.iMult(%v.0, %n.0) ^err.0()")

-- Item deletion and assignment on a tuple convert an index key first.
/-- info: exception TypeError("'tuple' object does not support item deletion",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkTuple(%a.0)
      %k.0 : py.Value = py.strLit(\"a\")
      %u.0 : base.Unit = py.delItem(%t.0, %k.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception IndexError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkTuple(%a.0)
      %k.0 : py.Value = py.intLit(1267650600228229401496703205376)
      %u.0 : base.Unit = py.setItem(%t.0, %k.0, %a.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception IndexError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.intLit(0)
      %t.0 : py.Value = py.mkTuple(%a.0)
      %k.0 : py.Value = py.intLit(1267650600228229401496703205376)
      %u.0 : base.Unit = py.delItem(%t.0, %k.0) ^err.0()
      %v.0 : py.Value = py.noneLit()")

/-- info: exception TypeError('byte indices must be integers or slices, not str',), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %b.0 : py.Value = py.bytesLit(\"ab\")
      %k.0 : py.Value = py.strLit(\"x\")
      %v.0 : py.Value = py.getItem(%b.0, %k.0) ^err.0()")

-- An ASCII `str` is indexed by byte; another `str` by code point.
/-- info: 'é' -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"aéb\")
      %k.0 : py.Value = py.intLit(-2)
      %v.0 : py.Value = py.getItem(%s.0, %k.0) ^err.0()")

/-- info: 'c' -/
#guard_msgs in
#eval run (main "      %s.0 : py.Value = py.strLit(\"abc\")
      %k.0 : py.Value = py.intLit(2)
      %v.0 : py.Value = py.getItem(%s.0, %k.0) ^err.0()")

-- Only a sequence converts the count: a huge int times a value that is not one is a `TypeError`.
/-- info: exception TypeError("unsupported operand type(s) for *: 'int' and 'NoneType'",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n.0 : py.Value = py.intLit(1267650600228229401496703205376)
      %x.0 : py.Value = py.noneLit()
      %v.0 : py.Value = py.mult(%n.0, %x.0) ^err.0()")

/-- info: exception OverflowError("cannot fit 'int' into an index-sized integer",), context None, traceback <traceback>, fields [] -/
#guard_msgs in
#eval run (main "      %n.0 : py.Value = py.intLit(1267650600228229401496703205376)
      %a.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.mult(%l.0, %n.0) ^err.0()")

-- `{*d}` resizes the set for the dict's size, then adds its keys in order.
/-- info: (17, 1, 2, 3, 4) -/
#guard_msgs in
#eval run (main "      %n.0 : py.Value = py.noneLit()
      %a.0 : py.Value = py.intLit(17)
      %b.0 : py.Value = py.intLit(1)
      %c.0 : py.Value = py.intLit(2)
      %d.0 : py.Value = py.intLit(3)
      %f.0 : py.Value = py.intLit(4)
      %m.0 : py.Value = py.mkDict(%a.0, %n.0, %b.0, %n.0, %c.0, %n.0, %d.0, %n.0, %f.0, %n.0) ^err.0()
      %s.0 : py.Value = py.mkSet() ^err.0()
      %u.0 : base.Unit = py.setUpdate(%s.0, %m.0) ^err.0()
      %v.0 : py.Value = py.unpackSeq(%s.0, 5) ^err.0()")

-- `mkClosure` makes a function object that holds the closure, its `__name__`, and its `__module__`,
-- the module's `__name__` global: `None` here, where the module has none.
/-- info: function f of None -/
#guard_msgs in
#eval run "module m {
  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %v.0 : py.Value = py.mkClosure[[]](@m.f, \"f\", \"m\")
      ret(%v.0)
  }
}"

-- A closure over a cell is a function object.  The calls of RuleTheoremsTest/Runs3.lean check that the cell
-- is bound into the code.
/-- info: function g of None -/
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
      %v.0 : py.Value = py.mkClosure[[base.Ref(py.Value)]](@m.g, \"g\", \"m\", %c.0)
      ret(%v.0)
  }
}"

-- After `__name__ = "renamed"`, a new function's `__module__` is `'renamed'`; after `del __name__`,
-- it is `None`, as in CPython.
/-- info: function f of 'renamed' -/
#guard_msgs in
#eval run "module m {
  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"__name__\")
      %n.0 : py.Value = py.strLit(\"renamed\")
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %n.0) ^err.0()
      %v.0 : py.Value = py.mkClosure[[]](@m.f, \"f\", \"m\")
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- info: function f of None -/
#guard_msgs in
#eval run "module m {
  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"__name__\")
      %n.0 : py.Value = py.strLit(\"m\")
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %n.0) ^err.0()
      %x.0 : base.Unit = py.delItem(%d.0, %k.0) ^err.0()
      %v.0 : py.Value = py.mkClosure[[]](@m.f, \"f\", \"m\")
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- A module whose body sets the global `x`, with functions that read it, raise, and gap. -/
def fnsModule : String := "module m {
  func @m.body() -> base.Except(py.Value, py.Value) {
    entry.0():
      %i.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"x\")
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %i.0) ^err.0()
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.get() -> base.Except(py.Value, py.Value) {
    entry.0():
      %v.0 : py.Value = py.loadGlobal(\"m\", \"x\") ^err.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.boom() -> base.Except(py.Value, py.Value) {
    entry.0():
      %v.0 : py.Value = py.loadGlobal(\"m\", \"nope\") ^err.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.fn(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
  func @m.stop() -> base.Except(py.Value, py.Value) {
    entry.0():
      %n.0 : py.Value = py.noneLit
      %f.0 : py.Value = py.mkClosure[[]](@m.fn, \"fn\", \"m\")
      %s.0 : py.Value = py.repr(%f.0) ^err.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
}"

/-- The trace of `fnsModule`'s body, then of the functions `fns`. -/
def runFns (fns : List String) : IO Unit := do
  match ← Module.read Py.env fnsModule "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m (.str (.str .base "m") "body") "m"
      (fns.map fun f => .str (.str .base "m") f))

-- Each function runs where the previous run ended: `get` reads the body's `x`.  An exception is
-- the function's result, and the next function runs; after a gap, no function runs.
/-- info: --- stdout 0

--- outcome
ok
--- globals
x = 1
--- result m.get
1
--- result m.boom
raised NameError: name 'nope' is not defined
--- result m.get
1
--- result m.stop
--- gap a repr that shows an object's address is not modelled yet
--- result m.get
--- gap a repr that shows an object's address is not modelled yet
--- result m.none
--- fault no function m.none
-/
#guard_msgs in
#eval runFns ["get", "boom", "get", "stop", "get", "none"]

/-- A module whose body makes the class `E = type("a\nb", (Exception,), {"__module__": "m"})`,
whose name holds a line break, and the exceptions `%call.1 = ValueError("x")` and
`%call.2 = E("y")`, then runs `raise_`, IR lines that define `%exc.0`, and raises `%exc.0`. -/
def lineBreakModule (raise_ : String) : String := s!"module m \{
  func @m.body() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %type.0 : py.Value = py.loadGlobal(\"m\", \"type\") ^err.0()
      %str.1 : py.Value = py.strLit(\"a\\nb\")
      %Exception.0 : py.Value = py.loadGlobal(\"m\", \"Exception\") ^err.0()
      %tuple.0 : py.Value = py.mkTuple(%Exception.0)
      %str.2 : py.Value = py.strLit(\"__module__\")
      %str.3 : py.Value = py.strLit(\"m\")
      %dict.0 : py.Value = py.mkDict(%str.2, %str.3) ^err.0()
      %tuple.1 : py.Value = py.mkTuple(%str.1, %tuple.0, %dict.0)
      %kwargs.0 : py.Value = py.mkKwargs
      %E.0 : py.Value = py.call(%type.0, %tuple.1, %kwargs.0) ^err.0()
      %ValueError.0 : py.Value = py.loadGlobal(\"m\", \"ValueError\") ^err.0()
      %str.4 : py.Value = py.strLit(\"x\")
      %tuple.2 : py.Value = py.mkTuple(%str.4)
      %call.1 : py.Value = py.call(%ValueError.0, %tuple.2, %kwargs.0) ^err.0()
      %str.5 : py.Value = py.strLit(\"y\")
      %tuple.3 : py.Value = py.mkTuple(%str.5)
      %call.2 : py.Value = py.call(%E.0, %tuple.3, %kwargs.0) ^err.0()
{raise_}
      jump ^err.0(%exc.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.get() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
}"

/-- The trace of `lineBreakModule raise_`'s body, then of its function `get`. -/
def runLineBreak (raise_ : String) : IO Unit := do
  match ← Module.read Py.env (lineBreakModule raise_) "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m (.str (.str .base "m") "body") "m" [.str (.str .base "m") "get"])

-- A gap in the body's outcome ends the trace: the exception's type, then the gap, and no globals
-- and no function after it. Here `raise ValueError("x") from E("y")` gaps, since the name of the
-- cause's type holds a line break, which would split its chain line.
/-- info: --- stdout 0

--- outcome
raised ValueError
--- gap an exception type whose name has a line break
-/
#guard_msgs in
#eval runLineBreak "      %exc.0 : py.Value = py.toException(%call.1) ^err.0()
      %cause.0 : base.Unit = py.setCause(%exc.0, %call.2) ^err.0()"

-- `raise E("y")` gaps before its type's line, since the type's name holds a line break.
/-- info: --- stdout 0

--- outcome
--- gap an exception type whose name has a line break
-/
#guard_msgs in
#eval runLineBreak "      %exc.0 : py.Value = py.toException(%call.2) ^err.0()"

/-- The trace of a body that stores the global `key` (an IR value, `%k.0`) and then raises a
`NameError`. -/
def nameErrorAfterStore (key : String) : IO Unit := do
  match ← Module.read Py.env s!"module m \{
  func @m.body() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      {key}
      %i.0 : py.Value = py.intLit(2)
      %s.0 : base.Unit = py.setItem(%d.0, %k.0, %i.0) ^err.0()
      %u.0 : py.Value = py.undef(\"x\")
      %v.0 : py.Value = py.requireDefined(%u.0, \"x\", \"NameError\", \"no x\") ^err.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
}" "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m (.str (.str .base "m") "body") "m" [])

-- A module's dict that has held a key that is not an exact `str` may hold `__getattr__`, which
-- CPython's traceback printer may call for the suggestion of an uncaught `NameError`: a gap.
/-- info: --- stdout 0

--- outcome
raised NameError
--- gap the traceback's suggestion for a NameError whose hasattr(self, name) may run code is not modelled yet
-/
#guard_msgs in
#eval nameErrorAfterStore "%k.0 : py.Value = py.intLit(1)"

-- With only `str` keys and no `__getattr__`, the outcome is the exception.
/-- info: --- stdout 0

--- outcome
raised NameError: no x
--- globals
y = 2
-/
#guard_msgs in
#eval nameErrorAfterStore "%k.0 : py.Value = py.strLit(\"y\")"

-- So does a gap in the globals: a global `int` too long to print.
/-- info: --- stdout 0

--- outcome
ok
--- globals
--- gap the repr of an int with too many digits
-/
#guard_msgs in
#eval do
  match ← Module.read Py.env s!"module m \{
  func @m.body() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %s.0 : py.Value = py.intLit({String.ofList (List.replicate 5000 '9')})
      %d.0 : py.Value = py.moduleDict(\"m\")
      %k.0 : py.Value = py.strLit(\"x\")
      %u.0 : base.Unit = py.setItem(%d.0, %k.0, %s.0) ^err.0()
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @m.get() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
}" "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m (.str (.str .base "m") "body") "m" [.str (.str .base "m") "get"])

/-! ## The outcome's lines of an exception -/

/-- The lines of an outcome, or the gap's message. -/
def outcomeText (r : RenderM (List String)) : String :=
  match r with
  | .ok ls => "\n".intercalate ls
  | .error msg => s!"gap: {msg}"

/-- An exception object of the built-in class `b` with the one argument `msg`. -/
def excObj (b : Builtin) (msg : String) (e : ExcState := {}) : Obj Run :=
  { cls := .builtin b, payload := .exc { e with args := .tuple #[.ofString msg] } }

/-- A `ValueError("outer")` raised from a `KeyError("inner")`, whose context is the
`ValueError`: a chain with a cycle. -/
def chainStore : ObjStore Run :=
  { objs := #[excObj .ValueError "outer" { cause := .obj 1, suppressContext := true },
      excObj .KeyError "inner" { context := .obj 0 }] }

-- A cause is printed as `cause`, a context as `context`, and the walk stops at an exception
-- it has already printed, as CPython's traceback printer does.
/-- info: raised ValueError: outer
  cause KeyError -/
#guard_msgs in #eval IO.println (outcomeText (excLines chainStore 100 (.obj 0)))

/-- info: raised KeyError: 'inner'
  context ValueError -/
#guard_msgs in #eval IO.println (outcomeText (excLines chainStore 100 (.obj 1)))

-- A message's backslashes and line breaks are escaped, so that it stays on its line and can't
-- forge a section's header.
/-- info: raised ValueError: x\n--- gap g \\n \\\\ -/
#guard_msgs in
#eval IO.println
  (outcomeText (excLines { objs := #[excObj .ValueError "x\n--- gap g \\n \\\\"] } 100 (.obj 0)))

#guard escapeLine "a\nb" == "a\\nb"
#guard escapeLine "a\\nb" == "a\\\\nb"
#guard escapeLine "a\\\nb" == "a\\\\\\nb"
#guard escapeLine "" == ""

/-- A store whose class 0, named `S`, has the MRO `mro` after itself and the empty namespace 1,
and subclasses `str`; object 2 is an `S` with the text `k`, and object 3 a `KeyError` whose
argument is object 2. Class 4, named `E`, has the MRO `emro` after itself and subclasses
`ValueError`; object 5 is an `E` whose argument is the text `v`. -/
def mroStateStore (mro emro : ClassMro Value) : ObjStore Run :=
  { objs := #[{ cls := .builtin .type, payload := .cls { (default : ClassObj) with
        name := "S", qualname := "S", module := "m", bases := #[.builtin .str], mro, ns := 1,
        solidBase := .builtin .str } },
      { cls := .builtin .dict, payload := .dict .empty },
      { cls := .obj 0, payload := .str (.ofString "k") },
      { cls := .builtin .KeyError, payload := .exc { args := .tuple #[.obj 2] } },
      { cls := .builtin .type, payload := .cls { (default : ClassObj) with
        name := "E", qualname := "E", module := "m", bases := #[.builtin .ValueError],
        mro := emro, ns := 1, solidBase := .builtin .ValueError } },
      { cls := .obj 4, payload := .exc { args := .tuple #[.ofString "v"] } }] }

/-- The MRO after a class of `str` or of `ValueError`. -/
def strTail : ClassMro Value := .custom #[.builtin .str, .builtin .object]
def valueErrorTail : ClassMro Value :=
  .c3 #[.builtin .ValueError, .builtin .Exception, .builtin .BaseException, .builtin .object]

-- The text of an argument that is an instance of a subclass of `str`, and the text of an exception
-- of a user class, come from the built-in class when the class's MRO is finished. While the
-- class's `mro()` runs, after it raised, or while a running `__bases__` write has recomputed
-- its MRO (its type slots still follow the old one), the outcome is a gap.
/-- info: raised KeyError: 'k'
raised E: v -/
#guard_msgs in
#eval do
  IO.println (outcomeText (excLines (mroStateStore strTail valueErrorTail) 100 (.obj 3)))
  IO.println (outcomeText (excLines (mroStateStore strTail valueErrorTail) 100 (.obj 5)))

/-- info: gap: the str() of an uncaught KeyError
gap: the str() of an uncaught KeyError
gap: the str() of an uncaught KeyError
gap: the str() of an uncaught E
gap: the str() of an uncaught E
gap: the str() of an uncaught E -/
#guard_msgs in
#eval do
  for m in [(ClassMro.readying : ClassMro Value), .failed,
      .reset #[.builtin .str, .builtin .object]] do
    IO.println (outcomeText (excLines (mroStateStore m valueErrorTail) 100 (.obj 3)))
  for m in [(ClassMro.readying : ClassMro Value), .failed,
      .reset #[.builtin .ValueError, .builtin .Exception, .builtin .BaseException,
        .builtin .object]] do
    IO.println (outcomeText (excLines (mroStateStore strTail m) 100 (.obj 5)))

-- With the MRO of the exception's class unknown, the report's checks answer "may", so that
-- `reportGap?` stops with a gap; with a finished MRO (`c3` for `E`, `custom` for `S`), they are exact.
#guard [(ClassMro.readying : ClassMro Value), .failed,
    .reset #[.builtin .ValueError, .builtin .Exception, .builtin .BaseException,
      .builtin .object]].all fun m =>
  isSubBuiltin (mroStateStore strTail m) (.obj 4) .SystemExit &&
    excMayHave (mroStateStore strTail m) (.obj 4) none "__notes__"
#guard isSubBuiltin (mroStateStore strTail valueErrorTail) (.obj 4) .ValueError
#guard !isSubBuiltin (mroStateStore strTail valueErrorTail) (.obj 4) .SystemExit
#guard !excMayHave (mroStateStore strTail valueErrorTail) (.obj 4) none "__notes__"
#guard isSubBuiltin (mroStateStore strTail valueErrorTail) (.obj 0) .str

/-! ## The checks of the report of an uncaught exception -/

/-- `n` `ValueError`s, object `i + 1` raised while handling object `i`, so that object `n - 1` is
the last one; with `cycle`, object 0 was raised while handling object `n - 1`. -/
def contextChain (n : Nat) (cycle : Bool) : ObjStore Run :=
  { objs := (Array.range n).map fun i =>
      excObj .ValueError "v"
        { context := if i != 0 then .obj (i - 1) else if cycle then .obj (n - 1) else .none } }

/-- The number of lines of an outcome, or the gap's message. -/
def outcomeSize (r : RenderM (List String)) : String :=
  match r with
  | .ok ls => toString ls.length
  | .error msg => s!"gap: {msg}"

-- The report prints a chain of up to 1,000 exceptions, a cycle included, and stops on a longer
-- one; the outcome lists the same chain.
#guard (printedChain (contextChain 1000 false) 1000 [] 999).map (·.length) == some 1000
#guard (printedChain (contextChain 1000 true) 1000 [] 999).map (·.length) == some 1000
#guard printedChain (contextChain 1001 false) 1000 [] 1000 == none
#guard printedChain (contextChain 3 true) 1000 [] 2 == some [2, 1, 0]
/-- info: 1000
1000
gap: an exception chain longer than the trace prints -/
#guard_msgs in
#eval do
  IO.println (outcomeSize (excLines (contextChain 1000 false) 1000 (.obj 999)))
  IO.println (outcomeSize (excLines (contextChain 1000 true) 1000 (.obj 999)))
  IO.println (outcomeSize (excLines (contextChain 1001 false) 1000 (.obj 1000)))

-- `dir` of a value that isn't an object runs no code, but a marker's, an undefined value's and a
-- model module attribute's `dir` may, and so may a bound method's whose function is a bound method.
#guard [Value.int 1, .ofString "s", .none, .tuple #[]].all fun v => !dirRunsCode {} [] v
#guard [Value.marker "m", .undef "u", .model "m" "x" 0,
  .method (.method (.int 0) (.int 0)) (.int 0)].all (dirRunsCode {} [] ·)
#guard !dirRunsCode {} [] (.method (.int 0) (.int 1))
-- `dir` of the class `S` and of its instance runs no code while `S`'s MRO is finished, and may
-- while it isn't.
#guard !dirRunsCode (mroStateStore strTail valueErrorTail) [] (.obj 0)
#guard !dirRunsCode (mroStateStore strTail valueErrorTail) [] (.obj 2)
#guard [(ClassMro.readying : ClassMro Value), .failed,
    .reset #[.builtin .str, .builtin .object]].all fun m =>
  dirRunsCode (mroStateStore m valueErrorTail) [] (.obj 0) &&
    dirRunsCode (mroStateStore m valueErrorTail) [] (.obj 2)

/-- `mroStateStore strTail valueErrorTail` with the namespace of `S` and `E` holding the key `k`
with the value `v`. -/
def nsStore (k v : Value) : ObjStore Run :=
  let st := mroStateStore strTail valueErrorTail
  let cls : KeyClass := if k matches .obj _ then .user else .builtin
  let h : Hash := match k with
    | .str s => strHash s
    | _ => .symbolic (.addr 2)
  let ns : Obj Run :=
    { cls := .builtin .dict, payload := .dict (DictTable.empty.insertNew ⟨h, k, cls⟩ v) }
  { st with objs := st.objs.set! 1 ns }

-- A class's own `__dir__`, or a key that isn't plain in its namespace, may run code in `dir` of
-- the class or of its instance.
#guard dirRunsCode (nsStore (.ofString "__dir__") (.int 0)) [] (.obj 0)
#guard dirRunsCode (nsStore (.ofString "__dir__") (.int 0)) [] (.obj 2)
#guard dirRunsCode (nsStore (.obj 2) (.int 0)) [] (.obj 0)
#guard !dirRunsCode (nsStore (.ofString "x") (.int 0)) [] (.obj 0)
-- So may a metaclass of `S` that isn't built in, here the class `E`.
#guard let st := mroStateStore strTail valueErrorTail
  let st : ObjStore Run := { st with objs := st.objs.modify 0 ({ · with cls := .obj 4 }) }
  dirRunsCode st [] (.obj 0) && dirRunsCode st [] (.obj 2)

-- The printer reads the `__module__` of the class `E` without running code when `E`'s namespace
-- holds a `str` there; an object there, or a key that isn't plain, or an unfinished MRO may run
-- code.
#guard !moduleRunsCode (mroStateStore strTail valueErrorTail) (.obj 4)
#guard !moduleRunsCode (nsStore (.ofString "__module__") (.ofString "m")) (.obj 4)
#guard moduleRunsCode (nsStore (.ofString "__module__") (.obj 2)) (.obj 4)
#guard moduleRunsCode (nsStore (.obj 2) (.int 0)) (.obj 4)
#guard moduleRunsCode (mroStateStore strTail .readying) (.obj 4)

-- Notes print without running code when they are a tuple of values with a plain `str`, or a value
-- that isn't a sequence and has a plain `repr`; an object among them, a `range` and a `bytes` may
-- run code in the check's view.
#guard [Value.tuple #[.ofString "a", .int 3, .none, .tuple #[.ofString "x"]], .ofString "abc",
  .none, .int 5].all (notesPlain {} ·)
#guard ![Value.tuple #[.obj 0], .range 0 1 1, .bytes #[]].any (notesPlain {} ·)

-- The model of `pyhard`: its `loop_invariant` and `OLD` are marker values. Each import gives the
-- same `OLD`, and the module's attribute is the value that `from pyhard import` reads.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %v.0 : py.Value = py.is(%a.0, %b.0)")

/-- info: True -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %a.0 : py.Value = py.attr(%m.0, \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.is(%a.0, %b.0)")

/-- A module whose `main` returns `True` when the `base.Bool` `%c.0` of `body` is true, `False` when
it is false, or the exception that `body` raises. -/
def mainTest (body : String) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      branch(%c.0) ^yes.0() ^no.0()
    yes.0():
      %t.0 : py.Value = py.boolLit(true)
      ret(%t.0)
    no.0():
      %f.0 : py.Value = py.boolLit(false)
      ret(%f.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- `py.isMarker`, the guard's test before a loop with invariants: true for pyhard's `loop_invariant`;
-- for any other value, a gap, since the guard's false branch stands for CPython's call of it.
/-- info: True -/
#guard_msgs in
#eval run (mainTest "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %c.0 : base.Bool = py.isMarker(%a.0)")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call of a loop_invariant other than PyHard's is not modelled yet" -/
#guard_msgs in
#eval run (mainTest "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %c.0 : base.Bool = py.isMarker(%a.0)")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call of a loop_invariant other than PyHard's is not modelled yet" -/
#guard_msgs in
#eval run (mainTest "      %a.0 : py.Value = py.noneLit
      %d.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %c.0 : base.Bool = py.isMarker(%a.0)")

-- An object of the store, too. (The unused import keeps `mainTest`'s error block in use.)
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call of a loop_invariant other than PyHard's is not modelled yet" -/
#guard_msgs in
#eval run (mainTest "      %a.0 : py.Value = py.mkList()
      %d.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %c.0 : base.Bool = py.isMarker(%a.0)")

-- The second import finds the module of the first: the same markers.
/-- info: True -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %n.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %v.0 : py.Value = py.is(%m.0, %n.0)")

/-- info: 'pyhard' -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"__name__\") ^err.0()")

-- An attribute that `pyhard` doesn't define raises `AttributeError`, as in CPython.
/-- info: exception AttributeError("module 'pyhard' has no attribute 'invariant'",), context None, traceback <traceback>, fields [(name, 'invariant'), (obj, <object 3>)] -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"invariant\") ^err.0()")

-- `from pyhard import invariant` stops with a gap, since CPython's `ImportError` names pyhard's
-- file, and so does a dunder that the model doesn't hold, such as `__file__`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "from pyhard import invariant of a name that the module lacks is not modelled yet" -/
#guard_msgs in
#eval run (main "      %v.0 : py.Value = py.importFrom(\"pyhard\", \"invariant\") ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute pyhard.__file__ is not modelled yet" -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"__file__\") ^err.0()")

-- A write to the module stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the module pyhard is not modelled yet" -/
#guard_msgs in
#eval run (main "      %m.0 : py.Value = py.importModule(\"pyhard\") ^err.0()
      %n.0 : py.Value = py.noneLit
      %u.0 : base.Unit = py.setAttr(%m.0, \"loop_invariant\", %n.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- Loop-invariant marker values, from pyhard's model: only identity is modelled.
-- A loop-invariant marker is the same object at each evaluation, as `pyhard.loop_invariant` is.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.is(%a.0, %b.0)")

-- The two markers are different objects.
/-- info: False -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %v.0 : py.Value = py.is(%a.0, %b.0)")

-- A marker isn't any other value.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.isNot(%a.0, %b.0)")

-- `in` on a list and on a tuple, and `==` and ordering on containers that hold a marker, stop with a
-- gap: the comparison of two members first asks whether both are tuples, which a marker can't answer.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %l.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.in(%a.0, %l.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %t.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.in(%a.0, %t.0) ^err.0()")

-- Every other use of a marker stops with a gap: `==` ...
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.eq(%a.0, %a.0) ^err.0()")

-- ... a truth test ...
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %c.0 : base.Bool = py.truthy(%a.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- ... hashing, as a set's member ...
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the hash of this value is not modelled yet" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.mkSet(%a.0) ^err.0()")

-- ... `type()` and `isinstance` ...
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %t.0 : py.Value = py.loadGlobal(\"m\", \"type\") ^err.0()
      %x.0 : py.Value = py.mkTuple(%a.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%t.0, %x.0, %k.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %f.0 : py.Value = py.loadGlobal(\"m\", \"isinstance\") ^err.0()
      %t.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %x.0 : py.Value = py.mkTuple(%a.0, %t.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %x.0, %k.0) ^err.0()")

-- ... an attribute read ...
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.attr(%a.0, \"__name__\") ^err.0()")

-- ... and a call.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %x.0 : py.Value = py.mkTuple()
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%a.0, %x.0, %k.0) ^err.0()")


-- `==` on two lists that hold one marker.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %l.0 : py.Value = py.mkList(%a.0)
      %m.0 : py.Value = py.mkList(%a.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

-- Two lists that hold two different markers stop with a gap too.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %l.0 : py.Value = py.mkList(%a.0)
      %m.0 : py.Value = py.mkList(%b.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

-- A rule that asks what a marker is, such as `__build_class__` of a marker, stops with a gap: in
-- CPython the marker is a function of `pyhard`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %s.0 : py.Value = py.strLit(\"C\")
      %f.0 : py.Value = py.loadGlobal(\"m\", \"__build_class__\") ^err.0()
      %x.0 : py.Value = py.mkTuple(%a.0, %s.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %x.0, %k.0) ^err.0()")

-- A marker that a class holds is a function in CPython, which a read through an instance binds as
-- a method: the machine stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %t.0 : py.Value = py.loadGlobal(\"m\", \"type\") ^err.0()
      %n.0 : py.Value = py.strLit(\"C\")
      %b.0 : py.Value = py.mkTuple()
      %mk.0 : py.Value = py.strLit(\"__module__\")
      %mv.0 : py.Value = py.strLit(\"m\")
      %d.0 : py.Value = py.mkDict(%mk.0, %mv.0) ^err.0()
      %x.0 : py.Value = py.mkTuple(%n.0, %b.0, %d.0)
      %k.0 : py.Value = py.mkKwargs
      %c.0 : py.Value = py.call(%t.0, %x.0, %k.0) ^err.0()
      %u.0 : base.Unit = py.setAttr(%c.0, \"f\", %a.0) ^err.0()
      %i.0 : py.Value = py.call(%c.0, %b.0, %k.0) ^err.0()
      %v.0 : py.Value = py.attr(%i.0, \"f\") ^err.0()")

-- `==` on two tuples and on two dicts that hold one marker.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %l.0 : py.Value = py.mkTuple(%a.0)
      %m.0 : py.Value = py.mkTuple(%a.0)
      %v.0 : py.Value = py.eq(%l.0, %m.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %i.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkDict(%i.0, %a.0) ^err.0()
      %d.1 : py.Value = py.mkDict(%i.0, %a.0) ^err.0()
      %v.0 : py.Value = py.eq(%d.0, %d.1) ^err.0()")

-- An `except` tuple that holds a marker: CPython checks every element and raises TypeError.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %c.0 : py.Value = py.loadGlobal(\"m\", \"ValueError\") ^err.0()
      %x.0 : py.Value = py.mkTuple()
      %k.0 : py.Value = py.mkKwargs
      %ex.0 : py.Value = py.call(%c.0, %x.0, %k.0) ^err.0()
      %t.0 : py.Value = py.mkTuple(%c.0, %a.0)
      %b.0 : base.Bool = py.excMatch(%ex.0, %t.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- `isinstance(1, (int, m))` stops at `int`, as CPython does.
/-- info: True -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %f.0 : py.Value = py.loadGlobal(\"m\", \"isinstance\") ^err.0()
      %t.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %i.0 : py.Value = py.intLit(1)
      %p.0 : py.Value = py.mkTuple(%t.0, %a.0)
      %x.0 : py.Value = py.mkTuple(%i.0, %p.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %x.0, %k.0) ^err.0()")

-- `isinstance("a", (int, m))` reaches the marker: CPython raises TypeError.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %f.0 : py.Value = py.loadGlobal(\"m\", \"isinstance\") ^err.0()
      %t.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %i.0 : py.Value = py.strLit(\"a\")
      %p.0 : py.Value = py.mkTuple(%t.0, %a.0)
      %x.0 : py.Value = py.mkTuple(%i.0, %p.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%f.0, %x.0, %k.0) ^err.0()")

-- `(1, m) < (1, m, 0)`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %i.0 : py.Value = py.intLit(1)
      %z.0 : py.Value = py.intLit(0)
      %l.0 : py.Value = py.mkTuple(%i.0, %a.0)
      %r.0 : py.Value = py.mkTuple(%i.0, %a.0, %z.0)
      %v.0 : py.Value = py.lt(%l.0, %r.0) ^err.0()")

-- `(1, m) < (1, OLD)` compares two markers: CPython raises TypeError.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %i.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkTuple(%i.0, %a.0)
      %r.0 : py.Value = py.mkTuple(%i.0, %b.0)
      %v.0 : py.Value = py.lt(%l.0, %r.0) ^err.0()")

-- `m in [1, m]` compares 1 with the marker first, which stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %i.0 : py.Value = py.intLit(1)
      %l.0 : py.Value = py.mkList(%i.0, %a.0)
      %v.0 : py.Value = py.in(%a.0, %l.0) ^err.0()")


-- `loop_invariant == OLD` and `loop_invariant != loop_invariant` are rich comparisons, not `is`:
-- both stop with a gap (CPython gives False for each).
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %b.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %v.0 : py.Value = py.eq(%a.0, %b.0) ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (main "      %a.0 : py.Value = py.importFrom(\"pyhard\", \"loop_invariant\") ^err.0()
      %v.0 : py.Value = py.notEq(%a.0, %a.0) ^err.0()")


section
variable {σ : Type} [Strata.Dyn.Exec.Store σ] [Strata.Dyn.Exec.Decode σ]
-- For every marker: `type()`, the view of an immediate, the view of an object and the hash stop
-- with a gap.
example (n : String) : Prim.classOf (σ := σ) (.marker n) = PyM.gap markerGap := rfl
example (n : String) : Prim.immView (σ := σ) (.marker n) = PyM.gap markerGap := rfl
example (n : String) : Prim.objView (σ := σ) (.marker n) = PyM.gap markerGap := rfl
example (n : String) :
    Prim.immHash (σ := σ) (.marker n) = PyM.gap "the hash of this value is not modelled yet" := by
  simp [Prim.immHash, Value.deeperThan, Value.immHash]
end

end StrataPython.Dyn.Sem.RunTest
