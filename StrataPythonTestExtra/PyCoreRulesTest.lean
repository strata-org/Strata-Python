/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Dyn.PyCoreEnv.Table
meta import StrataPython.Dyn.PyCoreEnv.Rows
meta import StrataPython.Dyn.Sem.Run
meta import StrataDyn.DDM
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF
meta import StrataDyn.Exec.Run
meta import StrataPythonTest.Dyn.TestUtil

/-! # The typed operations' rules, at their edges

Each function of `probe` applies typed operations where CPython 3.12 does something particular,
and returns what it saw.  Its expected outcome is pinned: CPython 3.12's, as the Python semantics
renders it, written here; the test runs the semantics only.  A raising form's expected exception
is read off its row.  The cases, which the fixtures do not reach:

* an iterator that a failed `next` exhausted stays exhausted after its list grows, and one made
  with it and not stepped yields the new element;
* a sequence index past a C `Py_ssize_t` raises another `IndexError` than one out of range, and
  is outside the index domain even of a list longer than that, which no probe builds; a negative
  index counts from the end;
* Python's signed remainder; formatting at the digit limit and past it, with the domain asked
  first, and at the C recursion limit;
* a dict's members, `None` among them, its `.get` default and the `KeyError` of an absent key;
* `except` matches by the MRO;
* a total form off its domain, a downcast off its class and a dict with a key that is not a
  `str` are failures, and a total form fails before any effect, its store as it was;
* whether a value is an instance object reads the state. A symbolic hash has type `int`, so
  `isClass` returns false, while downcasting it to read its number stops at a gap;
* a builtin class is a class, `pyc.isClass`, whose type is exactly `type`, and a class made by a
  metaclass of its own is a class whose type is not;
* a name of no class, of a global that holds no class, or of a model's class that is a
  metaclass, is a failure of `pyc.typeIs` whatever the other names and their order, and so is a
  model's class name bound to a builtin class;
* each raising form off its domain raises the class and argument its row says;
* a list, a dict and `object()` are no instance objects, `pyc.isInstanceObject`, and an
  exception, an instance of a class of the module, of one whose base is `list` (no `list` to
  `pyc.typeIs`), and `list[int]` are;
* the list quantifier holds of an empty list, does not of a list with an element it is false of,
  and raises the first element's error even after a false;
* a dict comprehension keeps a key's first position and takes its last value, and raises its key
  region's error; a later `for` clause walks each inner list, and `len` counts what it appended;
* `==` with a `str` of a value of each class `pyc.strEqual` takes, an `int` whose number the
  model does not know among them, is a comparison, also at the C recursion limit, and of a list or
  a `bytes`, outside them, a failure.

And every row's operation has a rule exactly where its row says it is executable, but the call,
which the machine runs, and one without a rule is for contracts only. -/

namespace StrataPython.PyCoreRulesTest

open Strata.Dyn Strata.Dyn.Exec
open StrataPython.Dyn StrataPython.Dyn.Sem

/-- The probes, a module over `PyCoreEnv` that is not typed: it makes a dict with an `int` key
with `py.mkDict`, so that `pyc.asDict` sees one. -/
private meta def probe : String := "module probe {
  func @probe.sticky() -> base.Except(py.Value, py.Value) {
    entry.0():
      %l.0 : pyc.ListRef = pyc.listNew
      %it.0 : pyc.IterRef = pyc.listIter(%l.0)
      %x.0 : py.Value = pyc.iterNext(%it.0) ^stop.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    stop.0(%e.0 : py.Value):
      %one.0 : py.Value = py.intLit(1)
      %a.0 : base.Unit = pyc.listAppend(%l.0, %one.0)
      %old.0 : base.Bool = pyc.iterHasNext(%it.0)
      %it.1 : pyc.IterRef = pyc.listIter(%l.0)
      %new.0 : base.Bool = pyc.iterHasNext(%it.1)
      %oldV.0 : py.Value = py.boolLit(%old.0)
      %newV.0 : py.Value = py.boolLit(%new.0)
      %t.0 : pyc.TupleRef = pyc.tupleNew(%oldV.0, %newV.0)
      %v.0 : py.Value = pyc.tupleVal(%t.0)
      %r.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.1)
  }
  func @probe.listGet(%i.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%i.0 : base.Int):
      %one.0 : py.Value = py.intLit(1)
      %two.0 : py.Value = py.intLit(2)
      %l.0 : pyc.ListRef = pyc.listNew(%one.0, %two.0)
      %x.0 : py.Value = pyc.listGet(%l.0, %i.0) ^raised.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.listSet(%i.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%i.0 : base.Int):
      %one.0 : py.Value = py.intLit(1)
      %l.0 : pyc.ListRef = pyc.listNew(%one.0)
      %nine.0 : py.Value = py.intLit(9)
      %s.0 : base.Unit = pyc.listSet(%l.0, %i.0, %nine.0) ^raised.0()
      %v.0 : py.Value = pyc.listVal(%l.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.tupleGet(%i.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%i.0 : base.Int):
      %one.0 : py.Value = py.intLit(1)
      %t.0 : pyc.TupleRef = pyc.tupleNew(%one.0)
      %x.0 : py.Value = pyc.tupleGet(%t.0, %i.0) ^raised.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.mod(%a.0 : base.Int, %b.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %m.0 : base.Int = pyc.intMod(%a.0, %b.0) ^raised.0()
      %v.0 : py.Value = py.intLit(%m.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.modTotal(%a.0 : base.Int, %b.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %m.0 : base.Int = pyc.intModTotal(%a.0, %b.0)
      %v.0 : py.Value = py.intLit(%m.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
  }
  func @probe.format(%x.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : base.Int):
      %n.0 : base.Bool = pyc.intFormatDefined(%x.0)
      %s.0 : base.String = pyc.intFormat(%x.0) ^raised.0()
      %v.0 : py.Value = py.strLit(%s.0)
      %nv.0 : py.Value = py.boolLit(%n.0)
      %t.0 : pyc.TupleRef = pyc.tupleNew(%v.0, %nv.0)
      %tv.0 : py.Value = pyc.tupleVal(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %ok.0 : base.Bool = pyc.excMatch(%e.0, \"ValueError\")
      %okv.0 : py.Value = py.boolLit(%ok.0)
      %nv.1 : py.Value = py.boolLit(%n.0)
      %t.1 : pyc.TupleRef = pyc.tupleNew(%okv.0, %nv.1)
      %tv.1 : py.Value = pyc.tupleVal(%t.1)
      %r.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.1)
      ret(%r.1)
  }
  func @probe.dict(%k.0 : base.String) -> base.Except(py.Value, py.Value) {
    entry.0(%k.0 : base.String):
      %d.0 : pyc.DictRef = pyc.dictNew
      %one.0 : py.Value = py.intLit(1)
      %s.0 : base.Unit = pyc.dictSet(%d.0, \"a\", %one.0)
      %none.0 : py.Value = py.noneLit
      %s.1 : base.Unit = pyc.dictSet(%d.0, \"n\", %none.0)
      %has.0 : base.Bool = pyc.dictHas(%d.0, %k.0)
      %zero.0 : py.Value = py.intLit(0)
      %or.0 : py.Value = pyc.dictGetOr(%d.0, %k.0, %zero.0)
      %hv.0 : py.Value = py.boolLit(%has.0)
      %x.0 : py.Value = pyc.dictGet(%d.0, %k.0) ^raised.0()
      %t.0 : pyc.TupleRef = pyc.tupleNew(%hv.0, %or.0, %x.0)
      %tv.0 : py.Value = pyc.tupleVal(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %c.0 : base.Bool = pyc.excMatch(%e.0, \"KeyError\")
      %cv.0 : py.Value = py.boolLit(%c.0)
      %t.2 : pyc.TupleRef = pyc.tupleNew(%hv.0, %or.0, %cv.0)
      %tv.2 : py.Value = pyc.tupleVal(%t.2)
      %r.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.2)
      ret(%r.1)
  }
  func @probe.foreignKey() -> base.Except(py.Value, py.Value) {
    entry.0():
      %one.0 : py.Value = py.intLit(1)
      %d.0 : py.Value = py.mkDict(%one.0, %one.0) ^raised.0()
      %r.0 : pyc.DictRef = pyc.asDict(%d.0)
      %v.0 : py.Value = pyc.dictVal(%r.0)
      %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%ok.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.match(%cls.0 : base.String) -> base.Except(py.Value, py.Value) {
    entry.0(%cls.0 : base.String):
      %e.0 : py.Value = pyc.newError(\"KeyError\", \"k\")
      %m.0 : base.Bool = pyc.excMatch(%e.0, %cls.0)
      %v.0 : py.Value = py.boolLit(%m.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
  }
  func @probe.sticky2() -> base.Except(py.Value, py.Value) {
    entry.0():
      %l.0 : pyc.ListRef = pyc.listNew
      %it.0 : pyc.IterRef = pyc.listIter(%l.0)
      %it.1 : pyc.IterRef = pyc.listIter(%l.0)
      %x.0 : py.Value = pyc.iterNext(%it.0) ^stop.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    stop.0(%e.0 : py.Value):
      %one.0 : py.Value = py.intLit(1)
      %a.0 : base.Unit = pyc.listAppend(%l.0, %one.0)
      %y.0 : py.Value = pyc.iterNext(%it.1) ^stop.1()
      %z.0 : py.Value = pyc.iterNext(%it.0) ^stop.2()
      %r.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%z.0)
      ret(%r.1)
    stop.1(%e.1 : py.Value):
      %s.0 : py.Value = py.strLit(\"the fresh iterator is exhausted\")
      %r.2 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%s.0)
      ret(%r.2)
    stop.2(%e.2 : py.Value):
      %c.0 : base.Bool = pyc.excMatch(%e.2, \"StopIteration\")
      %cv.0 : py.Value = py.boolLit(%c.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%y.0, %cv.0)
      %v.0 : py.Value = pyc.tupleVal(%u.0)
      %r.3 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.3)
  }
  func @probe.asInt(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %is.0 : base.Bool = pyc.typeIs(%v.0, \"int\")
      %i.0 : base.Int = pyc.asInt(%v.0)
      %iv.0 : py.Value = py.intLit(%i.0)
      %isv.0 : py.Value = py.boolLit(%is.0)
      %t.0 : pyc.TupleRef = pyc.tupleNew(%isv.0, %iv.0)
      %tv.0 : py.Value = pyc.tupleVal(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
  }
  func @probe.unknownAfter(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %t.0 : base.Bool = pyc.typeIs(%v.0, \"int\", \"probe.Nope\")
      %tv.0 : py.Value = py.boolLit(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
  }
  func @probe.unknownBefore(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %t.0 : base.Bool = pyc.typeIs(%v.0, \"probe.Nope\", \"int\")
      %tv.0 : py.Value = py.boolLit(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
  }
  func @probe.dictRaises(%k.0 : base.String) -> base.Except(py.Value, py.Value) {
    entry.0(%k.0 : base.String):
      %d.0 : pyc.DictRef = pyc.dictNew
      %x.0 : py.Value = pyc.dictGet(%d.0, %k.0) ^raised.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.nextRaises() -> base.Except(py.Value, py.Value) {
    entry.0():
      %l.0 : pyc.ListRef = pyc.listNew
      %it.0 : pyc.IterRef = pyc.listIter(%l.0)
      %x.0 : py.Value = pyc.iterNext(%it.0) ^raised.0()
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.formatRaises(%x.0 : base.Int) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : base.Int):
      %s.0 : base.String = pyc.intFormat(%x.0) ^raised.0()
      %v.0 : py.Value = py.strLit(%s.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
  func @probe.dictComp() -> base.Except(py.Value, py.Value) {
    entry.0():
      %a.0 : py.Value = py.strLit(\"a\")
      %b.0 : py.Value = py.strLit(\"b\")
      %one.0 : py.Value = py.intLit(1)
      %two.0 : py.Value = py.intLit(2)
      %three.0 : py.Value = py.intLit(3)
      %p.0 : pyc.TupleRef = pyc.tupleNew(%a.0, %one.0)
      %p.1 : pyc.TupleRef = pyc.tupleNew(%b.0, %two.0)
      %p.2 : pyc.TupleRef = pyc.tupleNew(%a.0, %three.0)
      %pv.0 : py.Value = pyc.tupleVal(%p.0)
      %pv.1 : py.Value = pyc.tupleVal(%p.1)
      %pv.2 : py.Value = pyc.tupleVal(%p.2)
      %l.0 : pyc.ListRef = pyc.listNew(%pv.0, %pv.1, %pv.2)
      %d.0 : pyc.DictRef = pyc.dictComp(%l.0) ^raised.0() {
        each.0(%out.0 : py.DictAcc, %item.0 : py.Value):
          %t.0 : pyc.TupleRef = pyc.asTuple(%item.0, 2)
          %k.0 : py.Value = pyc.tupleGetTotal(%t.0, 0)
          %v.0 : py.Value = pyc.tupleGetTotal(%t.0, 1)
          %s.0 : base.Unit = pyc.compStore(%out.0) ^bad.0() {
            key.0():
              %ks.0 : base.String = pyc.asStr(%k.0)
              %ok.0 : base.Except(py.Value, base.String) = base.ok[py.Value, base.String](%ks.0)
              ret(%ok.0)
          } {
            value.0():
              %ok.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
              ret(%ok.1)
          }
          %u.0 : base.Unit = base.unit
          %ok.2 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%u.0)
          ret(%ok.2)
        bad.0(%e.0 : py.Value):
          %er.0 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.0)
          ret(%er.0)
      }
      %dv.0 : py.Value = pyc.dictVal(%d.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%dv.0)
      ret(%r.0)
    raised.0(%e.1 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.1)
      ret(%r.1)
  }
  func @probe.keyRaises() -> base.Except(py.Value, py.Value) {
    entry.0():
      %one.0 : py.Value = py.intLit(1)
      %l.0 : pyc.ListRef = pyc.listNew(%one.0)
      %d.0 : pyc.DictRef = pyc.dictComp(%l.0) ^raised.0() {
        each.0(%out.0 : py.DictAcc, %item.0 : py.Value):
          %s.0 : base.Unit = pyc.compStore(%out.0) ^bad.0() {
            key.0():
              %exc.0 : py.Value = pyc.newError(\"ValueError\", \"k\")
              %er.1 : base.Except(py.Value, base.String) = base.error[py.Value, base.String](%exc.0)
              ret(%er.1)
          } {
            value.0():
              %ok.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
              ret(%ok.1)
          }
          %u.0 : base.Unit = base.unit
          %ok.2 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%u.0)
          ret(%ok.2)
        bad.0(%e.0 : py.Value):
          %er.0 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.0)
          ret(%er.0)
      }
      %dv.0 : py.Value = pyc.dictVal(%d.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%dv.0)
      ret(%r.0)
    raised.0(%e.1 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.1)
      ret(%r.1)
  }
  func @probe.flatten() -> base.Except(py.Value, py.Value) {
    entry.0():
      %one.0 : py.Value = py.intLit(1)
      %two.0 : py.Value = py.intLit(2)
      %three.0 : py.Value = py.intLit(3)
      %x.0 : pyc.ListRef = pyc.listNew(%one.0, %two.0)
      %x.1 : pyc.ListRef = pyc.listNew(%three.0)
      %xv.0 : py.Value = pyc.listVal(%x.0)
      %xv.1 : py.Value = pyc.listVal(%x.1)
      %l.0 : pyc.ListRef = pyc.listNew(%xv.0, %xv.1)
      %f.0 : pyc.ListRef = pyc.listComp(%l.0) ^raised.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
          %inner.0 : pyc.ListRef = pyc.asList(%item.0)
          %for.0 : base.Unit = pyc.compFor(%inner.0) ^bad.0() {
            each.1(%item.1 : py.Value):
              %a.0 : base.Unit = py.compAppend(%out.0) ^bad.1() {
                elt.0():
                  %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.1)
                  ret(%ok.0)
              }
              %u.0 : base.Unit = base.unit
              %ok.1 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%u.0)
              ret(%ok.1)
            bad.1(%e.0 : py.Value):
              %er.0 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.0)
              ret(%er.0)
          }
          %u.1 : base.Unit = base.unit
          %ok.2 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%u.1)
          ret(%ok.2)
        bad.0(%e.1 : py.Value):
          %er.1 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.1)
          ret(%er.1)
      }
      %n.0 : base.Int = pyc.listLen(%f.0)
      %nv.0 : py.Value = py.intLit(%n.0)
      %fv.0 : py.Value = pyc.listVal(%f.0)
      %t.0 : pyc.TupleRef = pyc.tupleNew(%fv.0, %nv.0)
      %tv.0 : py.Value = pyc.tupleVal(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.2 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.2)
      ret(%r.1)
  }
  func @probe.strEqual(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %b.0 : base.Bool = pyc.strEqual(%v.0, \"ACTIVE\")
      %bv.0 : py.Value = py.boolLit(%b.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%bv.0)
      ret(%r.0)
  }
  func @probe.strEqualList() -> base.Except(py.Value, py.Value) {
    entry.0():
      %l.0 : pyc.ListRef = pyc.listNew
      %lv.0 : py.Value = pyc.listVal(%l.0)
      %b.0 : base.Bool = pyc.strEqual(%lv.0, \"ACTIVE\")
      %bv.0 : py.Value = py.boolLit(%b.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%bv.0)
      ret(%r.0)
  }
  func @probe.isNone(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %c.0 : base.Bool = pyc.typeIs(%v.0, \"NoneType\")
      %t.0 : base.Bool = pyc.typeIs(%v.0, \"str\")
      %cv.0 : py.Value = py.boolLit(%c.0)
      %tv.0 : py.Value = py.boolLit(%t.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%cv.0, %tv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
  }
  func @probe.instances() -> base.Except(py.Value, py.Value) {
    entry.0():
      %l.0 : pyc.ListRef = pyc.listNew
      %lv.0 : py.Value = pyc.listVal(%l.0)
      %d.0 : pyc.DictRef = pyc.dictNew
      %dv.0 : py.Value = pyc.dictVal(%d.0)
      %e.0 : py.Value = pyc.newError(\"ValueError\", \"m\")
      %five.0 : py.Value = py.intLit(5)
      %a.0 : base.Bool = pyc.isInstanceObject(%lv.0)
      %b.0 : base.Bool = pyc.isInstanceObject(%dv.0)
      %c.0 : base.Bool = pyc.isInstanceObject(%e.0)
      %f.0 : base.Bool = pyc.isInstanceObject(%five.0)
      %av.0 : py.Value = py.boolLit(%a.0)
      %bv.0 : py.Value = py.boolLit(%b.0)
      %cv.0 : py.Value = py.boolLit(%c.0)
      %fv.0 : py.Value = py.boolLit(%f.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%av.0, %bv.0, %cv.0, %fv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
  }
  func @probe.isClass(%v.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%v.0 : py.Value):
      %c.0 : base.Bool = pyc.isClass(%v.0)
      %t.0 : base.Bool = pyc.typeIs(%v.0, \"type\")
      %cv.0 : py.Value = py.boolLit(%c.0)
      %tv.0 : py.Value = py.boolLit(%t.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%cv.0, %tv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
  }
}"

/-- An argument of a probe. -/
private meta inductive Arg where
  | int (i : Int)
  | str (s : String)
  | val (v : Value)

private meta def Arg.toArg : Arg → PyCoreSem.model.Arg
  | .int i => PyCoreSem.model.arg i
  | .str s => PyCoreSem.model.arg s
  | .val v => PyCoreSem.model.arg v

/-- The instructions that make a metaclass `M` of the module `probe` (`%meta.0`) and a class `E`
of it (`%cls.0`), for a probe whose raising instructions go to `raised.0`. -/
private meta def metaclassSetup : String :=
"      %m.0 : base.String = const \"probe\"
      %n.0 : base.String = const \"type\"
      %type.0 : py.Value = py.loadGlobal(%m.0, %n.0) ^raised.0()
      %n.1 : base.String = const \"Exception\"
      %exc.0 : py.Value = py.loadGlobal(%m.0, %n.1) ^raised.0()
      %s.0 : base.String = const \"M\"
      %sv.0 : py.Value = py.strLit(%s.0)
      %b.0 : py.Value = py.mkTuple(%type.0)
      %mk.0 : base.String = const \"__module__\"
      %mkv.0 : py.Value = py.strLit(%mk.0)
      %mv.0 : py.Value = py.strLit(%m.0)
      %d.0 : py.Value = py.mkDict(%mkv.0, %mv.0) ^raised.0()
      %a.0 : py.Value = py.mkTuple(%sv.0, %b.0, %d.0)
      %k.0 : py.Value = py.mkKwargs
      %meta.0 : py.Value = py.call(%type.0, %a.0, %k.0) ^raised.0()
      %s.1 : base.String = const \"E\"
      %sv.1 : py.Value = py.strLit(%s.1)
      %b.1 : py.Value = py.mkTuple(%exc.0)
      %d.1 : py.Value = py.mkDict(%mkv.0, %mv.0) ^raised.0()
      %a.1 : py.Value = py.mkTuple(%sv.1, %b.1, %d.1)
      %cls.0 : py.Value = py.call(%meta.0, %a.1, %k.0) ^raised.0()
"

/-- A probe that makes a metaclass `M` and a class `%cls.0` of it, then returns
`(pyc.isClass(%cls.0), pyc.typeIs(%cls.0, "type"))`. -/
private meta def metaclassProbe : String :=
  s!"  func @probe.metaclass() -> base.Except(py.Value, py.Value) \{
    entry.0():
{metaclassSetup}      %c.0 : base.Bool = pyc.isClass(%cls.0)
      %t.0 : base.Bool = pyc.typeIs(%cls.0, \"type\")
      %cv.0 : py.Value = py.boolLit(%c.0)
      %tv.0 : py.Value = py.boolLit(%t.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%cv.0, %tv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
"

/-- A probe that makes a metaclass `M` of the module `probe`, a class `%cls.0` of it, and the
`int` `%five.0`, then returns `pyc.typeIs(test)`. -/
private meta def metaclassNamed (name test : String) : String :=
  s!"  func @probe.{name}() -> base.Except(py.Value, py.Value) \{
    entry.0():
{metaclassSetup}      %n.2 : base.String = const \"M\"
      %gd.0 : py.Value = py.moduleDict(%m.0)
      %gk.0 : py.Value = py.strLit(%n.2)
      %set.0 : base.Unit = py.setItem(%gd.0, %gk.0, %meta.0) ^raised.0()
      %five.0 : py.Value = py.intLit(5)
      %t.0 : base.Bool = pyc.typeIs({test})
      %tv.0 : py.Value = py.boolLit(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
"

/-- A probe that binds the global `g` of the module `probe` to the `int` `5`, which is no class,
then returns `pyc.typeIs(%five.0, classes)` of the `int` `%five.0`. -/
private meta def globalNamed (name classes : String) : String :=
  s!"  func @probe.{name}() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %m.0 : base.String = const \"probe\"
      %n.0 : base.String = const \"g\"
      %gd.0 : py.Value = py.moduleDict(%m.0)
      %gk.0 : py.Value = py.strLit(%n.0)
      %five.0 : py.Value = py.intLit(5)
      %set.0 : base.Unit = py.setItem(%gd.0, %gk.0, %five.0) ^raised.0()
      %t.0 : base.Bool = pyc.typeIs(%five.0, {classes})
      %tv.0 : py.Value = py.boolLit(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
"

/-- A probe of `pyc.listAll` over a list of `elems`, whose predicate is `x == 1` of an `int` and
raises `ValueError(x)` of a `str`. -/
private meta def listAllProbe (name : String) (elems : List String) : String :=
  let defs := String.join (elems.zipIdx.map fun (e, k) => s!"      %e.{k} : py.Value = {e}\n")
  let args := if elems.isEmpty then "" else s!"({", ".intercalate (elems.zipIdx.map (s!"%e.{·.2}"))})"
  s!"  func @probe.{name}() -> base.Except(py.Value, py.Value) \{
    entry.0():
{defs}      %l.0 : pyc.ListRef = pyc.listNew{args}
      %all.0 : base.Bool = pyc.listAll(%l.0) ^raised.0() \{
        el.0(%x.0 : py.Value):
          %k.0 : base.Bool = pyc.typeIs(%x.0, \"int\")
          branch(%k.0) ^int.0() ^other.0()
        int.0():
          %i.0 : base.Int = pyc.asInt(%x.0)
          %one.0 : base.Int = const 1
          %b.0 : base.Bool = pyc.intEq(%i.0, %one.0)
          %r.0 : base.Except(py.Value, base.Bool) = base.ok[py.Value, base.Bool](%b.0)
          ret(%r.0)
        other.0():
          %s.0 : base.String = pyc.asStr(%x.0)
          %exc.0 : py.Value = pyc.newError(\"ValueError\", %s.0)
          %r.1 : base.Except(py.Value, base.Bool) = base.error[py.Value, base.Bool](%exc.0)
          ret(%r.1)
      }
      %v.0 : py.Value = py.boolLit(%all.0)
      %r.2 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.2)
    raised.0(%e.9 : py.Value):
      %r.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.9)
      ret(%r.3)
  }
"

/-- A probe that makes an object, of a class `probe.K` of the module whose base is the builtin
`base` if `sub`, else of `base` itself, and returns `(pyc.isInstanceObject, pyc.typeIs(own))` of
it. -/
private meta def kind (name base : String) (sub : Bool) (own : String) : String :=
  let mk := if sub then "
      %s.0 : base.String = const \"K\"
      %sv.0 : py.Value = py.strLit(%s.0)
      %b.0 : py.Value = py.mkTuple(%base.0)
      %mk.0 : base.String = const \"__module__\"
      %mkv.0 : py.Value = py.strLit(%mk.0)
      %mv.0 : py.Value = py.strLit(%m.0)
      %d.0 : py.Value = py.mkDict(%mkv.0, %mv.0) ^raised.0()
      %a.0 : py.Value = py.mkTuple(%sv.0, %b.0, %d.0)
      %cls.0 : py.Value = py.call(%type.0, %a.0, %k.0) ^raised.0()
      %gd.0 : py.Value = py.moduleDict(%m.0)
      %gk.0 : py.Value = py.strLit(%s.0)
      %set.0 : base.Unit = py.setItem(%gd.0, %gk.0, %cls.0) ^raised.0()" else ""
  s!"  func @probe.{name}() -> base.Except(py.Value, py.Value) \{
    entry.0():
      %m.0 : base.String = const \"probe\"
      %n.0 : base.String = const \"type\"
      %type.0 : py.Value = py.loadGlobal(%m.0, %n.0) ^raised.0()
      %n.1 : base.String = const \"{base}\"
      %base.0 : py.Value = py.loadGlobal(%m.0, %n.1) ^raised.0()
      %k.0 : py.Value = py.mkKwargs{mk}
      %a.1 : py.Value = py.mkTuple
      %x.0 : py.Value = py.call({if sub then "%cls.0" else "%base.0"}, %a.1, %k.0) ^raised.0()
      %i.0 : base.Bool = pyc.isInstanceObject(%x.0)
      %t.0 : base.Bool = pyc.typeIs(%x.0, \"{own}\")
      %iv.0 : py.Value = py.boolLit(%i.0)
      %tv.0 : py.Value = py.boolLit(%t.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%iv.0, %tv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
    raised.0(%e.9 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.9)
      ret(%r.1)
  }
"

/-- `list[int]`, an object of a class the semantics' `types` module makes, whose payload has a
view of its own, bound as the model's class `probe.G`: `(pyc.isInstanceObject, pyc.typeIs)`. -/
private meta def genericAlias : String := "  func @probe.genericAlias() -> base.Except(py.Value, py.Value) {
    entry.0():
      %m.0 : base.String = const \"probe\"
      %n.0 : base.String = const \"list\"
      %list.0 : py.Value = py.loadGlobal(%m.0, %n.0) ^raised.0()
      %n.1 : base.String = const \"int\"
      %int.0 : py.Value = py.loadGlobal(%m.0, %n.1) ^raised.0()
      %x.0 : py.Value = py.getItem(%list.0, %int.0) ^raised.0()
      %n.2 : base.String = const \"type\"
      %type.0 : py.Value = py.loadGlobal(%m.0, %n.2) ^raised.0()
      %a.0 : py.Value = py.mkTuple(%x.0)
      %k.0 : py.Value = py.mkKwargs
      %cls.0 : py.Value = py.call(%type.0, %a.0, %k.0) ^raised.0()
      %n.3 : base.String = const \"G\"
      %gd.0 : py.Value = py.moduleDict(%m.0)
      %gk.0 : py.Value = py.strLit(%n.3)
      %set.0 : base.Unit = py.setItem(%gd.0, %gk.0, %cls.0) ^raised.0()
      %i.0 : base.Bool = pyc.isInstanceObject(%x.0)
      %t.0 : base.Bool = pyc.typeIs(%x.0, \"probe.G\")
      %iv.0 : py.Value = py.boolLit(%i.0)
      %tv.0 : py.Value = py.boolLit(%t.0)
      %u.0 : pyc.TupleRef = pyc.tupleNew(%iv.0, %tv.0)
      %w.0 : py.Value = pyc.tupleVal(%u.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%w.0)
      ret(%r.0)
    raised.0(%e.9 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.9)
      ret(%r.1)
  }
  func @probe.builtinNamed() -> base.Except(py.Value, py.Value) {
    entry.0():
      %m.0 : base.String = const \"probe\"
      %n.0 : base.String = const \"int\"
      %int.0 : py.Value = py.loadGlobal(%m.0, %n.0) ^raised.0()
      %n.1 : base.String = const \"I\"
      %gd.0 : py.Value = py.moduleDict(%m.0)
      %gk.0 : py.Value = py.strLit(%n.1)
      %set.0 : base.Unit = py.setItem(%gd.0, %gk.0, %int.0) ^raised.0()
      %three.0 : py.Value = py.intLit(3)
      %t.0 : base.Bool = pyc.typeIs(%three.0, \"probe.I\")
      %tv.0 : py.Value = py.boolLit(%t.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%tv.0)
      ret(%r.0)
    raised.0(%e.9 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.9)
      ret(%r.1)
  }
"

/-- What `iterNext`'s probes make: an iterator over an empty list. -/
private meta def iterSetup : String :=
  "%l.0 : pyc.ListRef = pyc.listNew\n      %it.0 : pyc.IterRef = pyc.listIter(%l.0)"

/-- Each total form off its domain: the name of its probes, the operation, what it needs made,
its application to the operand `%x.0`, and the operand. -/
private meta def offDomain : Array (String × Name × String × String × Int) := #[
  ("mod", PyCoreEnv.intModTotal.name, "", "%m.0 : base.Int = pyc.intModTotal(%x.0, %x.0)", 0),
  ("format", PyCoreEnv.intFormatTotal.name, "", "%s.0 : base.String = pyc.intFormatTotal(%x.0)",
    10 ^ 4300),
  ("dictGet", PyCoreEnv.dictGetTotal.name, "%d.0 : pyc.DictRef = pyc.dictNew",
    "%v.0 : py.Value = pyc.dictGetTotal(%d.0, \"k\")", 0),
  ("listGet", PyCoreEnv.listGetTotal.name, "%l.0 : pyc.ListRef = pyc.listNew",
    "%v.0 : py.Value = pyc.listGetTotal(%l.0, %x.0)", 0),
  ("listSet", PyCoreEnv.listSetTotal.name,
    "%l.0 : pyc.ListRef = pyc.listNew\n      %n.1 : py.Value = py.noneLit",
    "%s.0 : base.Unit = pyc.listSetTotal(%l.0, %x.0, %n.1)", 0),
  ("tupleGet", PyCoreEnv.tupleGetTotal.name, "%t.0 : pyc.TupleRef = pyc.tupleNew",
    "%v.0 : py.Value = pyc.tupleGetTotal(%t.0, %x.0)", 0),
  ("iterNext", PyCoreEnv.iterNextTotal.name, iterSetup, "%v.0 : py.Value = pyc.iterNextTotal(%it.0)", 0)]

-- Every raising row's total form has its probes.
#guard (PyCoreEnv.rows.filterMap (·.raising)).map (·.total.ref.name) == offDomain.map (·.2.1)

/-- A probe that makes what `setup` makes, then applies `apply`, if any, and returns `None`. -/
private meta def totalProbe (name setup : String) (apply : Option String) : String :=
  s!"  func @probe.{name}(%x.0 : base.Int) -> base.Except(py.Value, py.Value) \{
    entry.0(%x.0 : base.Int):
      {setup}
      {apply.getD ""}
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
"

/-- The list quantifier's probes, the class test's of a model's metaclass and of a global that
holds no class, each named alone, after a class that matches, and before it, and the instance
test's of objects of each kind. -/
private meta def generatedProbes : String :=
  kind "userInstance" "object" true "probe.K" ++ kind "subListAsList" "list" true "list" ++
    kind "objectItself" "object" false "int" ++
    genericAlias ++ metaclassProbe ++
  metaclassNamed "metaclassNamed" "%cls.0, \"probe.M\"" ++
    metaclassNamed "metaclassAfter" "%five.0, \"int\", \"probe.M\"" ++
    metaclassNamed "metaclassBefore" "%five.0, \"probe.M\", \"int\"" ++
    globalNamed "globalNamed" "\"probe.g\"" ++ globalNamed "globalAfter" "\"int\", \"probe.g\"" ++
    globalNamed "globalBefore" "\"probe.g\", \"int\"" ++
    listAllProbe "allEmpty" [] ++ listAllProbe "allOnes" ["py.intLit(1)", "py.intLit(1)"] ++
    listAllProbe "allFalse" ["py.intLit(1)", "py.intLit(2)"] ++
    listAllProbe "falseThenErrors" ["py.intLit(2)", "py.strLit(\"a\")", "py.strLit(\"b\")"] ++
    String.join (offDomain.toList.map fun (k, _, setup, apply, _) =>
      totalProbe s!"{k}Off" setup (some apply) ++ totalProbe s!"{k}Skip" setup none) ++
    -- A change before the fault, which the comparison of the stores must see.
    totalProbe "iterNextChangedOff" iterSetup
      (some "%u.0 : base.Unit = pyc.iterExhaust(%it.0)\n      %v.0 : py.Value = pyc.iterNextTotal(%it.0)")

/-- What CPython raises where the raising form `op` is off its domain, as `expected` says it,
read off its row (`Row.raising`): its class, and its argument, `operand` where that is one. -/
private meta def raisedBy (op : Name) (operand : String := "") : String :=
  match (PyCoreEnv.Operation.ofName? op).bind (·.row.raising) with
  | some { raises, arg := .message m, .. } => s!"raised {raises} ('{m}',)"
  | some { raises, arg := .operand _, .. } => s!"raised {raises} ({operand},)"
  | some { raises, arg := .none, .. } => s!"raised {raises} ()"
  | none => s!"--- {op.escaped} is no raising form"

/-- Each probe: its function, its arguments, and CPython's outcome, as the Python semantics
renders the value it returns or the exception it raises, by class and `args`; a failure is the
fault's line. -/
private meta def expected : Array (String × Array Arg × String) := #[
  ("sticky", #[], "(False, True)"),
  ("sticky2", #[], "(1, True)"),
  ("listGet", #[.int (-1)], "2"),
  ("listGet", #[.int 2], raisedBy PyCoreEnv.listGet.name),
  ("listGet", #[.int (2 ^ 63)], "raised IndexError (\"cannot fit 'int' into an index-sized integer\",)"),
  ("listGet", #[.int (-(2 ^ 63) - 1)], "raised IndexError (\"cannot fit 'int' into an index-sized integer\",)"),
  ("listGet", #[.int (2 ^ 63 - 1)], raisedBy PyCoreEnv.listGet.name),
  ("listSet", #[.int (-1)], "[9]"),
  ("listSet", #[.int 1], raisedBy PyCoreEnv.listSet.name),
  ("tupleGet", #[.int 3], raisedBy PyCoreEnv.tupleGet.name),
  ("mod", #[.int 7, .int (-3)], "-2"),
  ("mod", #[.int (-7), .int 3], "2"),
  ("mod", #[.int 7, .int 0], raisedBy PyCoreEnv.intMod.name),
  ("modTotal", #[.int 7, .int 0], "--- fault failure pyc.intModTotal: off its domain"),
  ("format", #[.int (-12)], "('-12', True)"),
  ("format", #[.int (10 ^ 4299)], s!"('1{String.ofList (List.replicate 4299 '0')}', True)"),
  ("format", #[.int (10 ^ 4300)], "(True, False)"),
  ("dict", #[.str "a"], "(True, 1, 1)"),
  ("dict", #[.str "n"], "(True, None, None)"),
  ("dict", #[.str "b"], "(False, 0, True)"),
  ("foreignKey", #[], "--- fault failure pyc.asDict: the value is not of its class"),
  ("match", #[.str "LookupError"], "True"),
  ("match", #[.str "KeyError"], "True"),
  ("match", #[.str "TypeError"], "False"),
  ("asInt", #[.val (.int 5)], "(True, 5)"),
  ("asInt", #[.val (.bool true)], "--- fault failure pyc.asInt: the value is not exactly an int"),
  ("asInt", #[.val (.symHash (.buffer ByteArray.empty))],
    "--- gap pyc.asInt: an int whose number the model does not know"),
  ("instances", #[], "(False, False, True, False)"),
  ("userInstance", #[], "(True, True)"),
  ("subListAsList", #[], "(True, False)"),
  ("objectItself", #[], "(False, False)"),
  ("genericAlias", #[], "(True, True)"),
  ("builtinNamed", #[], "--- fault failure pyc.typeIs: the model's class probe.I is a builtin class"),
  ("isClass", #[.val (.builtin .int)], "(True, True)"),
  ("isNone", #[.val .none], "(True, False)"),
  ("isClass", #[.val (.int 5)], "(False, False)"),
  ("isClass", #[.val (.symHash (.buffer "abc".toUTF8))], "(False, False)"),
  ("isClass", #[.val (.symHash (.addr 3))],
    s!"--- gap {modelInvariantPrefix}a symbolic int whose source holds an object's address"),
  ("metaclass", #[], "(True, False)"),
  ("metaclassNamed", #[], "--- fault failure pyc.typeIs: the model's class probe.M is a metaclass"),
  ("metaclassAfter", #[], "--- fault failure pyc.typeIs: the model's class probe.M is a metaclass"),
  ("metaclassBefore", #[], "--- fault failure pyc.typeIs: the model's class probe.M is a metaclass"),
  ("unknownAfter", #[.val (.int 5)], "--- fault failure pyc.typeIs: probe.Nope names no class"),
  ("globalNamed", #[], "--- fault failure pyc.typeIs: probe.g names no class"),
  ("globalAfter", #[], "--- fault failure pyc.typeIs: probe.g names no class"),
  ("globalBefore", #[], "--- fault failure pyc.typeIs: probe.g names no class"),
  ("dictRaises", #[.str "b"], raisedBy PyCoreEnv.dictGet.name "'b'"),
  ("nextRaises", #[], raisedBy PyCoreEnv.iterNext.name),
  ("formatRaises", #[.int (10 ^ 4300)], raisedBy PyCoreEnv.intFormat.name),
  ("unknownBefore", #[.val (.int 5)], "--- fault failure pyc.typeIs: probe.Nope names no class"),
  ("allEmpty", #[], "True"),
  ("allOnes", #[], "True"),
  ("allFalse", #[], "False"),
  ("falseThenErrors", #[], "raised ValueError ('a',)"),
  ("dictComp", #[], "{'a': 3, 'b': 2}"),
  ("keyRaises", #[], "raised ValueError ('k',)"),
  ("flatten", #[], "([1, 2, 3], 3)"),
  ("strEqual", #[.val (Value.ofString "ACTIVE")], "True"),
  ("strEqual", #[.val (Value.ofString "active")], "False"),
  ("strEqual", #[.val .none], "False"),
  ("strEqual", #[.val (.int 1)], "False"),
  ("strEqualList", #[], "--- fault failure pyc.strEqual: the value is not exactly None, a bool, an int, a float or a str"),
  ("strEqual", #[.val (.bytes #[97])], "--- fault failure pyc.strEqual: the value is not exactly None, a bool, an int, a float or a str")]

/-- A value of each class `pyc.strEqual` takes, in the order of `eqScalars`, its row's bound:
each is `==` to no `str` but its own text. -/
private meta def scalarSamples : List (String × Value) :=
  [("NoneType", .none), ("bool", .bool true), ("int", .int 1), ("float", .float (1.5 : Float).toBits),
   ("str", Value.ofString "active")]

#guard scalarSamples.map (·.1) == PyCoreEnv.eqScalars && scalarSamples.all (PyCoreRules.eqScalar ·.2)

/-- `strEqual` of each sample, and of an `int` whose number the model does not know, a hash. -/
private meta def scalarProbes : Array (String × Array Arg × String) :=
  (scalarSamples.map Prod.snd ++ [Value.symHash (.buffer ByteArray.empty)]).toArray.map fun v =>
    ("strEqual", #[.val v], "False")

/-- An object's state, for comparing two runs' stores: its class, dict and slots, and the
contents of a list, a dict, a set, an iterator or an exception, which an operation may change; of
any other object its kind, which no probe's operation changes. -/
private meta def objState (o : Obj Run) : String :=
  let payload := match o.payload with
    | .list es r => s!"list {reprStr es} {r}"
    | .dict d => s!"dict {reprStr d.entries} {reprStr d.values}"
    | .set s => s!"set {reprStr s.slots}"
    | .frozenset s c => s!"frozenset {reprStr s.slots} {c}"
    | .iter it pos => s!"iter {reprStr it} {reprStr pos}"
    | .exc e => s!"exc {reprStr e}"
    | _ => "other"
  s!"{reprStr o.cls} {reprStr o.dict} {reprStr o.slots} {payload}"

/-- The states of the objects of `o`'s store, in order. -/
private meta def storeState (o : Outcome PyCoreSem.model) : Array String :=
  o.snapshot.world.store.objs.map objState

/-- A probe's outcome, as `expected` says it. -/
private meta def outcomeLine (o : Outcome PyCoreSem.model) : String :=
  let st := o.snapshot.world.store
  match o.result with
  | .fault (.failure msg) => s!"--- fault failure {msg}"
  | .fault f => faultLine f
  | .ok _ => match o.read? (Except Value Value) with
    | some (.ok v) => renderOr (render o.snapshot.world v)
    | some (.error (.obj id)) => match st.get? id with
      | some { cls, payload := .exc e, .. } => s!"raised {className st cls} {renderOr (render o.snapshot.world e.args)}"
      | _ => "--- fault an exception that is not an exception object"
    | some (.error _) => "--- fault an exception that is not an object"
    | none => "--- fault a result that is not an Except"

#eval show IO Unit from do
  let m ← match ← Module.read PyCoreEnv.env (probe.replace "module probe {" s!"module probe \{\n{generatedProbes}") "probe" with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"probe: does not read:\n{e}"
  let mut failures := #[]
  for (f, args, want) in expected ++ scalarProbes do
    let o := runModule PyCoreSem.model m (.str (.str .base "probe") f) (args.map (·.toArg)) 1000000
    let got := outcomeLine o
    if got != want then failures := failures.push s!"probe.{f}: expected {want}, got {got}"
  let total := expected.size + scalarProbes.size
  IO.println s!"PyCoreRulesTest: {total - failures.size}/{total} probes"
  let mut faulted := 0
  let run (f : String) (x : Int) :=
    runModule PyCoreSem.model m (.str (.str .base "probe") f) #[(Arg.int x).toArg] 1000000
  -- The rule names the operation as the module text does, without the root's leading mark.
  let offLine (op : Name) := s!"--- fault failure {op.escaped.drop 1}: off its domain"
  for (k, op, _, _, x) in offDomain do
    let (off, skip) := (run s!"{k}Off" x, run s!"{k}Skip" x)
    if outcomeLine off != offLine op then
      failures := failures.push s!"probe.{k}Off: expected {offLine op}, got {outcomeLine off}"
    else if outcomeLine skip != "None" then
      failures := failures.push s!"probe.{k}Skip: expected None, got {outcomeLine skip}"
    else if storeState off != storeState skip then
      failures := failures.push s!"probe.{k}Off: the store at the fault is not the store without the operation"
    else faulted := faulted + 1
  -- The comparison sees a change made before the fault: there, an iterator exhausted first.
  let changed := run "iterNextChangedOff" 0
  unless outcomeLine changed == offLine PyCoreEnv.iterNextTotal.name &&
      storeState changed != storeState (run "iterNextSkip" 0) do
    failures := failures.push "probe.iterNextChangedOff: the store comparison misses a change before the fault"
  IO.println s!"PyCoreRulesTest: {faulted}/{offDomain.size} total forms fault off their domain with the \
    store unchanged"
  -- At the C recursion limit an `int` formats as it does anywhere: the rule reads no depth.
  let .ok ⟨_, hw, i⟩ := prepare PyCoreSem.model m (.str (.str .base "probe") "format")
    | throw <| IO.userError "probe.format: does not link"
  let start : Snapshot PyCoreSem.model.at := Snapshot.initial
  let deep := { start with world := { start.world with depth := { c := cDepthLimit } } }
  let atLimit := outcomeLine (runPrepared hw i #[(Arg.int (-12)).toArg Run] 1000000 (fun _ => 0) deep)
  if atLimit != "('-12', True)" then
    failures := failures.push s!"probe.format at the C recursion limit: expected ('-12', True), got {atLimit}"
  -- So does `pyc.strEqual`, which is `pure`: it reads no depth either.
  let .ok ⟨_, hwe, ie⟩ := prepare PyCoreSem.model m (.str (.str .base "probe") "strEqual")
    | throw <| IO.userError "probe.strEqual: does not link"
  for (v, want) in (Value.ofString "ACTIVE", "True") :: scalarProbes.toList.filterMap fun
      | (_, #[.val v], w) => some (v, w)
      | _ => none do
    let got := outcomeLine (runPrepared hwe ie #[(Arg.val v).toArg Run] 1000000 (fun _ => 0) deep)
    if got != want then
      failures := failures.push s!"probe.strEqual at the C recursion limit: expected {want}, got {got}"
  unless failures.isEmpty do
    for f in failures do IO.println f
    throw <| IO.userError s!"PyCoreRulesTest: {failures.size} failure(s)"

#guard PyCoreEnv.rows.all fun r =>
  (PyCoreSem.table.ops.any (·.1 == r.name) || r.name == Strata.Dyn.Base.callCode.name) == r.executable &&
    (r.admit != .anywhere || r.executable)

-- Whether a value is an instance object reads the state, which says what an object is and whether
-- its class is a metaclass.
#guard PyCoreEnv.Operation.isInstanceObject.row.op.isig.effect == .reads

-- Past a C `Py_ssize_t`, an index is outside the domain whatever the length.
#guard !PyCoreRules.indexInRange (2 ^ 63 + 1) (2 ^ 63)
#guard !PyCoreRules.indexInRange (2 ^ 63 + 2) (-(2 ^ 63) - 1)
#guard PyCoreRules.indexInRange (2 ^ 63 + 1) (2 ^ 63 - 1)
#guard PyCoreRules.indexInRange (2 ^ 63 + 1) (-(2 ^ 63))

end StrataPython.PyCoreRulesTest
