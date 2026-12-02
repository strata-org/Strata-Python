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

/-! # Runs of the test rules, part 3 of 3

Runs of `PyT`'s rules on Dyn's machine, with `run`, `runText` and `runModule'` of
`StrataPythonTest/Dyn/Sem/RuleTheoremsTest.lean`.  This part also checks that a computation at
`reads` can't use a `writes` primitive (Lean finds no instance), and that `#dyn_coverage Py
(complete)` holds: every instruction of `Py` has a rule.  The runs are split over three modules,
so that Lake checks them in parallel. -/

namespace StrataPython.Dyn.Sem.RuleTheoremsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

-- `import m` in the translated program `m`, whose globals are cells, stops with a gap.
/--
info: fault: Strata.Dyn.Exec.Fault.gap "import of the translated module m is not modelled yet"
-/
#guard_msgs in
#eval run "      %c.0 : base.Ref(py.Value) = py.globalCell(\"m\", \"x\")
      %v.0 : py.Value = py.importModule(\"m\") ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "isinstance() arg 2 must be a type, a tuple of types, or a union", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(19) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "descriptor 'm' for 'types.A' objects doesn't apply to a 'int' object", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(20) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "object.__new__ of the C type types.A is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(21) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the operators of this built-in type are not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(22) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the attribute G.g is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(23) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the __dict__ that a user class's namespace holds is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(24) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "object.__new__ of the C type types.A is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(25) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(26) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.AttributeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "'types.A' object has no attribute 'x'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(27) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "a class's __dict__ subscripted by a key that is not a str is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(28) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "'types.B' object is not callable", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(29) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.AttributeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "type object 'types.B' has no attribute 'nope'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(30) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "cannot set 'x' attribute of immutable type 'types.B'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(31) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "types.B() takes no arguments", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(32) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "cast", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "cast", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "typing", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(33) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.str { s := "method", ascii := true, ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(34) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "method", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(35) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(36) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class's __dict__ subscripted by a key that is not a str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.hooks(37) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(0) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "isinstance with a second argument that is an object, not a class"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(1) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubIssubclass(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "issubclass() arg 2 must be a class, a tuple of classes, or a union", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubIssubclass(1) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "union args is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubIssubclass(2) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "callable() of this object is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.callableOpaque ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "whether a mappingproxy is a sequence is not modelled"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.sequenceCheckProxy ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: callable() of a class call's own callee"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.callableTpNew ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for |: 'type' and 'type'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(2) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.int 3
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(3) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "from q import b of a name that the module lacks is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(4) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.bool true
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(5) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute q.__name__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(6) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.AttributeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "module 'q' has no attribute 'b'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(7) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute g.x is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(8) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute h.x is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(9) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute p.s is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(10) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "import of module z is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(11) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.int 1 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(12) ^err.0()"

/--
info: fault: Strata.Dyn.Exec.Fault.gap "the failed import of r is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(13) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.ValueError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "r2", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(14) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(15) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(16) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute T.__doc__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(17) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.KeyError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "x", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(18) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute T.__doc__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(19) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute U.__doc__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(20) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute U.__doc__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(21) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute U.__doc__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(22) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute U.__module__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(23) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute U.__module__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(24) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute T.__module__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.stubHooks(25) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.setExactCase ^err.0()"

-- `next()` of a dict view raises CPython's `TypeError`: its class has no `__next__`.
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "'dict_keys' object is not an iterator", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nextView ^err.0()"

-- `pop` of an inexact set of two members gives a member that depends on the hash seed: a gap. With
-- one member, it has one answer.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "set.pop of a set whose order is not CPython's is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.popInexact(2) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "a", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.popInexact(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a slot of a set whose layout is inexact" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.slotInexact ^err.0()"

-- A preallocation of `0` doesn't move the resize counter; one of `3` does.
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 0, StrataPython.Dyn.Sem.Value.int 1] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.listPrims ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.int 5 -/
#guard_msgs in
#eval run "      %h.0 : py.Value = pt.hashOf(0)
      %v.0 : py.Value = pt.pick(%h.0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "hash(x) depends on an address" -/
#guard_msgs in
#eval run "      %h.0 : py.Value = pt.hashOf(1)
      %v.0 : py.Value = pt.pick(%h.0) ^err.0()"

-- A hash of a value nested deeper than the model follows is a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a hash of values nested deeper than the model follows" -/
#guard_msgs in
#eval run "      %i.0 : py.Value = py.intLit(0)
      %h.0 : py.Value = pt.hashDeep(%i.0)
      %v.0 : py.Value = pt.pick(%h.0) ^err.0()"

-- A walk of sets whose members are frozensets, which may run user code when compared, walks the
-- live table.
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenWalk ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a walk of a set whose comparisons may run user code is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenMerge ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a write to the frozenset 2" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenAdd ^err.0()"

-- A frozenset's `|=` makes a new frozenset, `frozenset({1, 2})`, and leaves the old one as it is.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.frozenset),
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 2],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.frozenOr ^err.0()"

-- A closure made by `mkClosure` runs its code on the cells it captured: late binding reads the
-- cell when the call runs (`c = 1`, then `c = 2`, then the call gives `2`).
/-- info: StrataPython.Dyn.Sem.Value.int 2 -/
#guard_msgs in
#eval runModule' "module m {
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
      %j.0 : py.Value = py.intLit(2)
      %s.0 : base.Unit = base.refSet[py.Value](%c.0, %j.0)
      %v.0 : py.Value = pt.callNew(%f.0) ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- Two cells are bound in operand order: the code gets `(1, 2)`.
/--
info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 2]
-/
#guard_msgs in
#eval runModule' "module m {
  func @m.g(%a.0 : base.Ref(py.Value), %b.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : base.Ref(py.Value), %b.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = base.refGet[py.Value](%a.0)
      %y.0 : py.Value = base.refGet[py.Value](%b.0)
      %t.0 : py.Value = py.mkTuple(%x.0, %y.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%t.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value {
    entry.0():
      %i.0 : py.Value = py.intLit(1)
      %j.0 : py.Value = py.intLit(2)
      %a.0 : base.Ref(py.Value) = base.refNew[py.Value](%i.0)
      %b.0 : base.Ref(py.Value) = base.refNew[py.Value](%j.0)
      %f.0 : py.Value = py.mkClosure[[base.Ref(py.Value), base.Ref(py.Value)]](@m.g, \"g\", \"m\", %a.0, %b.0)
      %v.0 : py.Value = pt.callNew(%f.0) ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

-- A call of a value or object that is not a function object is not modelled yet.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call of a value other than a function object is not modelled yet" -/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.noneLit
      %v.0 : py.Value = pt.callNew(%x.0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call of an object that is not a function object is not modelled yet" -/
#guard_msgs in
#eval run "      %d.0 : py.Value = py.mkDict ^err.0()
      %v.0 : py.Value = pt.callNew(%d.0) ^err.0()"

/--
error: failed to synthesize instance of type class
  PyWrites (PyM σ Effects.Level.reads true) ?m.5

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example {σ : Type} [Store σ] [Decode σ] : PyM σ .reads true Unit := PyWrites.write "x"

-- `BaseExceptionGroup.__new__` stops with a gap where CPython would run a user length hint.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a length hint of user code inside BaseExceptionGroup.__new__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.groupLenHint ^err.0()"

-- The import rules stop with a gap where CPython would call a replaced `__import__`, or read a
-- module that the model doesn't hold.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an import after builtins.__import__ was replaced is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.importGaps(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an import after builtins.__import__ was deleted is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.importGaps(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a reference into module math is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.importGaps(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "builtins.nope is missing" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.importGaps(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "from builtins import __dict__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.importGaps(4) ^err.0()"

-- Every instruction of `Py` has a rule.
#guard_msgs in
#dyn_coverage Py (complete)

-- A step machine that the call dispatch reaches suspends and resumes across activations: `sum`
-- directly; `tuple.__new__` through `tuple()`, with a `typeNew` frame; and `object.__init__`
-- through `object()`, with a `typeInit` frame, whose result `1` raises `type.__call__`'s
-- `TypeError` after the last resume.
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %f.0 : py.Value = py.qualifiedRef(\"builtins\", \"sum\") ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %f.0 : py.Value = py.qualifiedRef(\"builtins\", \"tuple\") ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"
-- A resumed `__new__` runs one C level deeper, as the class call that suspended it: the test
-- machine for `list.__new__` gives the C depth that it resumes at.
/-- info: StrataPython.Dyn.Sem.Value.int 1 -/
#guard_msgs in
#eval run "      %f.0 : py.Value = py.qualifiedRef(\"builtins\", \"list\") ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "__init__() should return None, not 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %f.0 : py.Value = py.qualifiedRef(\"builtins\", \"object\") ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "suspend", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.int 1],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "done", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.int 3]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resumeDirect ^err.0()"

-- One step of it gives two frames: the `callLevel` frame of the instance's call, over `sum`'s.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "suspend", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.int 2]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.callLevelStep ^err.0()"

-- Through `callResumable`, a call of a C type that a piece makes stops with the gap of a C type's
-- `object.__new__`, and a call of an object with opaque state goes through its class's `__call__`.
/--
info: fault: Strata.Dyn.Exec.Fault.gap "object.__new__ of the C type types.A is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.cTypeStep(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "len() takes exactly one argument (0 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.cTypeStep(1) ^err.0()"

-- A call of an instance whose `__call__` is a machine suspends as a `callLevel` frame, and resumes
-- through it to the machine's result.
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %f.0 : py.Value = pt.callInst ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"

-- A `typeInit` frame without the frame of its inner call stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a frame list that doesn't fit the call" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resumeNoFit ^err.0()"

-- A first step that calls through `callResumable` reaches a second machine that suspends: `min`'s
-- first step calls `sum`, whose machine runs over the activations.
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %f.0 : py.Value = py.qualifiedRef(\"builtins\", \"min\") ^err.0()
      %v.0 : py.Value = pt.resumeCase(%f.0) ^err.0()"

-- A slice assignment fits the slice to the list as it is after the items are read.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 2, StrataPython.Dyn.Sem.Value.int 7]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.staleSlice ^err.0()"

-- The container constructors' machines keep no callee of the internal kind `.tpNew` in their
-- frames or results (nor in a tuple or a list there), over the activations that an iterator of
-- one item per activation needs; the last call is of a subclass of `tuple`.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false],
    StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.bool false]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.tpNewNoLeak ^err.0()"

-- `machinesStart` with no fuel left stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a call dispatch nested deeper than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.startZero ^err.0()"

-- The walk bounds of `zip`, `enumerate` and the reverse iterators, and of a nest past the budget
-- or the depth.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 3, StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 3,
    StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.int 4,
    StrataPython.Dyn.Sem.Value.int 4, StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 3,
    StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 1]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.iterBounds ^err.0()"

-- `zip`, `enumerate` and the reverse iterators step by their type's `__next__`: a `zip` and an
-- `enumerate` over `iter([1, 2, 3])` give `(1,)` and `(0, 1)`, the reverse iterators the list's
-- last item, and the one over an empty dict ends.
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.zipNext ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 0, StrataPython.Dyn.Sem.Value.int 1] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.enumNext ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.revNext ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.int 3 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.listRevNext ^err.0()"
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.StopIteration) StrataPython.Dyn.Sem.Value.tuple #[] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictRevNext ^err.0()"

-- A built-in container's fast paths run only for its own type's `__iter__` and `__len__`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a slot wrapper bound to an object of another type is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.foreignIter ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a slot wrapper bound to an object of another type is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.foreignLen ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.str_iterator) -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubIter ^err.0()"

-- A region handle stops with a model-invariant gap on values that its region doesn't take, and
-- runs the region on the values that it takes.
/-- A run of `pt.regionArity k`, whose body returns at once. -/
def regionArityRun (k : Nat) : IO Unit :=
  run s!"      %v.0 : py.Value = pt.regionArity({k}) ^err.0() \{
        body.0(%x.0 : py.Value):
          %unit.0 : base.Unit = base.unit
          %ok.0 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
          ret(%ok.0)
      }"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a region called with 0 values, which it doesn't take" -/
#guard_msgs in
#eval regionArityRun 0

/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a region called with 2 values, which it doesn't take" -/
#guard_msgs in
#eval regionArityRun 1

/-- info: StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval regionArityRun 2

-- The rules of `list.sort` and `str.lower` on Lean values, as CPython 3.12 gives them:
-- `[1, True, 1.0, 2, 3]`, `[2.0, nan, 1.0]` and `'ας'`.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.float 4607182418800017408, StrataPython.Dyn.Sem.Value.int 2,
    StrataPython.Dyn.Sem.Value.int 3]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.sortInts ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.float 4611686018427387904, StrataPython.Dyn.Sem.Value.float 9221120237041090560,
    StrataPython.Dyn.Sem.Value.float 4607182418800017408]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.sortNaN ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.str { s := "ας", ascii := false, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strLowerSigma ^err.0()"
-- `{97: 99, 98: 100, 101: None}` and `{97: 1, 98: 'x'}`; and the gap of a bytearray.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 97, StrataPython.Dyn.Sem.Value.int 99],
        StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 98, StrataPython.Dyn.Sem.Value.int 100],
        StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 101, StrataPython.Dyn.Sem.Value.none]],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 97, StrataPython.Dyn.Sem.Value.int 1],
        StrataPython.Dyn.Sem.Value.tuple
          #[StrataPython.Dyn.Sem.Value.int 98,
            StrataPython.Dyn.Sem.Value.str { s := "x", ascii := true, ascii_eq := _ }]]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.maketransRule ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a UnicodeDecodeError of a bytes-like object other than bytes is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.decodeBytearray ^err.0()"

end StrataPython.Dyn.Sem.RuleTheoremsTest
