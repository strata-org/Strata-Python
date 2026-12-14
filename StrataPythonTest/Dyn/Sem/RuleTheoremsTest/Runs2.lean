/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPythonTest.Dyn.Sem.RuleTheoremsTest
meta import all StrataPythonTest.Dyn.Sem.RuleTheoremsTest
import StrataPython.Dyn.Sem.Table
import StrataDyn.DSL
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run

set_option autoImplicit false

/-! # Runs of the test rules, part 2 of 3

Runs of `PyT`'s rules on Dyn's machine, with `run`, `runText` and `runModule'` of
`StrataPythonTest/Dyn/Sem/RuleTheoremsTest.lean`.  The runs are split over three modules,
so that Lake checks them in parallel. -/

namespace StrataPython.Dyn.Sem.RuleTheoremsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

-- A frozenset is a value only once closed: hashing an open one, or writing to a closed one, is a
-- model invariant; every maker closes what it makes.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a read of the frozenset 2, which is still open" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenSeal(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a write to the closed frozenset 2" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenSeal(1) ^err.0()"

-- The makers' results hash as CPython 3.12's do.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int (-1826646154956904602), StrataPython.Dyn.Sem.Value.int (-558064481276695278),
    StrataPython.Dyn.Sem.Value.int 4774279697163166305, StrataPython.Dyn.Sem.Value.int 4774279697163166305,
    StrataPython.Dyn.Sem.Value.int (-558064481276695278)]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenSeal(2) ^err.0()"

-- A native of kind `function` is a Python frame: its own recursion stops at the Python depth limit.
-- A native of another kind counts none, and stops at the bound of nested built-in calls.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "Python call depth over 900" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeDepth(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "built-in calls nested deeper than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeDepth(1) ^err.0()"

-- A native's gapped attribute stops with a gap when it is read; its other attributes read as usual.
/-- info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.function) -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeGapped(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute __doc__ of the built-in f is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeGapped(1) ^err.0()"

-- A class-method descriptor checks its class, called and in `__get__`, as CPython 3.12 does.
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' requires a subtype of 'dict' but received 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' for type 'dict' needs a type, not a 'int' as arg 2", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(1) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' of 'dict' object needs an argument", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(2) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' requires a subtype of 'dict' but received 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(3) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' requires a subtype of 'dict' but received 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(4) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bound
  (StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.dict))
  (StrataPython.Dyn.Sem.Builtin.dict)
  "fromkeys"
  (StrataPython.Dyn.Sem.DescrKind.classMethod)
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classDescr(5) ^err.0()"

-- `{*S}` merges a set subclass's members without calling its `__iter__`.
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.setUpdateSub ^err.0()"

-- The checks that run before a step machine starts raise CPython 3.12's `TypeError`s.
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "tuple.__new__(int): int is not a subtype of tuple", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'extend' for 'list' objects doesn't apply to a 'int' object", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(1) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'fromkeys' requires a subtype of 'dict' but received 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(2) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(3) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "tuple.__new__(int): int is not a subtype of tuple", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(4) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a type's tp_new outside a class call" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startCheck(5) ^err.0()"

/-- No entry of a built-in type's table is a `tp_new`: `AttrKind.descr?`, which gives the kind of
each descriptor that `builtinEntry` makes, never gives `.tpNew`. -/
example (k : AttrKind) : k.descr? ≠ some .tpNew := by
  cases k <;> simp [AttrKind.descr?]

-- The hooks that pieces of the built-in library fill (`pt.hooks`).
/--
info: fault: Strata.Dyn.Exec.Fault.gap "union args is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.partHooks(0) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "subscripting the class type is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.partHooks(1) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method list.__class_getitem__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.partHooks(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "built-in method type.__or__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.partHooks(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a C recursion depth over 9000" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.partHooks(4) ^err.0()"

-- The static method `str.maketrans`, through the class and through an instance (`pt.staticDescr`).
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "a", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "b", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(0) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "a", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "b", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(1) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "a", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "b", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(2) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(3) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(4) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.int 7 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(5) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(6) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staticDescr(7) ^err.0()"

-- The attributes of heap types and of class namespaces, and a write to a type that is not immutable
-- (`pt.heapAttrs`): each stops with a gap, but a class's never-set `__annotations__`, which is a new
-- empty dict in its namespace that a second read gives again.
/--
info: fault: Strata.Dyn.Exec.Fault.gap "the __annotations__ of the heap type ExceptionGroup is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.heapAttrs(0) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.int 0]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.heapAttrs(1) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "a class's __annotations__ entry that is not a dict is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.heapAttrs(2) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the attribute BuiltinImporter.create_module is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.heapAttrs(3) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the mutable built-in type ExceptionGroup is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.heapAttrs(4) ^err.0()"

-- The dict views' operations through their tables, with test bodies (`pt.viewOps`) and without
-- (`pt.viewBare`).
/--
info: StrataPython.Dyn.Sem.Value.int 7
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(0) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(1) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(2) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(3) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "and", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(4) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "rand", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(5) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "eq", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(6) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "eq", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(7) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "'<' not supported between instances of 'dict_keys' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(8) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "bad operand type for unary -: 'dict_keys'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(9) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for +: 'dict_keys' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(10) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *=: 'int' and 'dict_keys'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(11) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "ror", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(12) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "and", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(13) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *=: 'dict_keys' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(14) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *=: 'dict_keys' and 'tuple'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(15) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(16) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(17) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "'dict_keys' object is not an iterator", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(18) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "unhashable type: 'dict_keys'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(19) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the hash of a dict_values is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(20) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "mp", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(21) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.mapping is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(22) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(23) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.int 7
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(24) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "object of type 'tuple_iterator' has no len()", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(25) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(26) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(27) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__len__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(0) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__len__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(1) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__contains__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(2) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__and__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(4) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__rand__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(5) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__eq__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(6) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "getset mapping is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(21) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(26) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(27) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for @: 'dict_keys' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(28) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_items.__len__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(29) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "or", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(30) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "or", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(31) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(32) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__ne__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(33) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.dict_keys)
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(34) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(35) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(36) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewOps(37) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__ror__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(12) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__and__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(13) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_items.__len__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(29) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool false
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(32) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "built-in method dict_keys.__ne__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.viewBare(33) ^err.0()"

-- A mappingproxy of a plain dict (`pt.dictProxyCase`).
/--
info: StrataPython.Dyn.Sem.Value.int 2
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.KeyError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 9] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(1) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "unhashable type: 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(2) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.mappingproxy)
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(3) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(4) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.int 4
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(5) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "a mappingproxy of an instance of a subclass of dict is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictProxyCase(6) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.int 7
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(0) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "import of module m is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(1) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "type 'U' is not an acceptable base type", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(5) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "a subclass of U is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(6) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.int 3
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(7) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "import of module nosuch is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(8) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "object.__new__ of the C type types.A is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(10) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "len() takes exactly one argument (0 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(11) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a slot wrapper bound to an object of another type is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(12) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "method-wrapper", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(13) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "object of type 'types.A' has no len()", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(14) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "types", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(15) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.len) -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(16) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.KeyError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "nope", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(17) ^err.0()"

/-- info: object 2 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(18) ^err.0()"

end StrataPython.Dyn.Sem.RuleTheoremsTest
