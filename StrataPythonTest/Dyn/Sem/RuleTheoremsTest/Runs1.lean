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

/-! # Runs of the test rules, part 1 of 3

Runs of `PyT`'s rules on Dyn's machine, with `run`, `runText` and `runModule'` of
`StrataPythonTest/Dyn/Sem/RuleTheoremsTest.lean`.  The runs are split over three modules,
so that Lake checks them in parallel. -/

namespace StrataPython.Dyn.Sem.RuleTheoremsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

-- An exception raised while another is handled has it as its `__context__`.
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.ValueError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "m", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.int 7
-/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.intLit(7)
      %v.0 : py.Value = pt.raiseIn(%x.0) ^err.0()"

-- `type()` of an exception object is read from the store.
/-- info: StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.AssertionError) -/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.assertionError
      %v.0 : py.Value = pt.classOfNew(%x.0) ^err.0()"

-- `probeOf`: a given hash must be the key's own, an object needs its hash, and the keys whose
-- hash is not modelled gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a given hash that differs from the key's own" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(0)"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an object key without its hash" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(1)"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an unhashable dict key is not modelled yet" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(2)"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the hash of this dict key is not modelled yet" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(3)"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the hash of a key that holds an object is not modelled yet" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(4)"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a key nested deeper than the model follows" -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(5)"

-- A key nested 900 deep is looked up (and not found).
/-- info: StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.probeCase(6)"

-- A check raised while another exception is handled takes it as its context.
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.NameError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "m", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.int 7
-/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.intLit(7)
      %v.0 : py.Value = pt.requireIn(%x.0) ^err.0()"

-- A value that `__eq__` changes during the lookup is read after it, as CPython reads it.
/-- info: StrataPython.Dyn.Sem.Value.str { s := "new", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %x.0 : py.Value = py.noneLit
      %v.0 : py.Value = pt.eqVal(%x.0)"

-- A write to an own object fails on an older one.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a write to an object older than the operation" -/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.setOld(%x.0)"

-- A write at `writes` changes any dict: it adds a key, and replaces the value of a key.
/-- info: StrataPython.Dyn.Sem.Value.str { s := "set", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %x.0 : py.Value = py.strLit(\"zz\")
      %v.0 : py.Value = pt.setAny(%x.0)"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "set", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %g.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %x.0 : py.Value = py.strLit(\"len\")
      %v.0 : py.Value = pt.setAny(%x.0)"

-- No object has a class whose values are always immediates.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an object of a class whose values are immediates" -/
#guard_msgs in
#eval run "      %x.0 : py.Value = py.intLit(7)
      %t.0 : py.Value = py.loadGlobal(\"m\", \"int\") ^err.0()
      %v.0 : py.Value = pt.classOfNew(%t.0) ^err.0()"

-- The primitives that the operations don't reach yet.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "b", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "hole", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "past", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.int 3,
    StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.int 3, StrataPython.Dyn.Sem.Value.str { s := "c", ascii := true, ascii_eq := _ }],
    StrataPython.Dyn.Sem.Value.int 2, StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictPrims ^err.0()"

-- `{1, 9}` holds 1 in slot 1 and 9 in slot 6; the pops start at the finger.  Then `setTrim`
-- shrinks a table of 32 slots to 8, and `setReserve` grows one of 8 slots to 32.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "hole", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.int 1,
    StrataPython.Dyn.Sem.Value.int 9, StrataPython.Dyn.Sem.Value.str { s := "past", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 9, StrataPython.Dyn.Sem.Value.none,
    StrataPython.Dyn.Sem.Value.str { s := "hole", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "past", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "hole", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.setPrims ^err.0()"

-- `popitem` gives the last entry, and `clear` empties the dict and clears its deletion flag; the
-- pops of what is left of `{1, 9}` give 9, then nothing; `setTrim` shrinks 32 slots to 8;
-- `clear` empties the set.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.int 2, StrataPython.Dyn.Sem.Value.str { s := "b", ascii := true, ascii_eq := _ }],
    StrataPython.Dyn.Sem.Value.int 0, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.int 9, StrataPython.Dyn.Sem.Value.none,
    StrataPython.Dyn.Sem.Value.str { s := "past", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.int 0]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.oldPrims ^err.0()"

-- The replaced set has one member and the inexact layout of `{'a'}`; cleared, it has none and an
-- exact layout.  `{1: 2}` has no key that runs user code, and an immediate has no view (only an instance of a subclass has one).
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.int 0,
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false,
    StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.newPrims ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 7, StrataPython.Dyn.Sem.Value.str { s := "unset", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "unset", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.str { s := "D", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "D", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "custom", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.tuple
          #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.int),
            StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]],
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.objPrims ^err.0()"

-- An MRO write finishes a readying class once, at both levels; every other write is refused, and
-- the MRO of a readying or failed class gaps.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "custom", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.int),
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(0) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(1) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(2) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(3) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the MRO of a class whose mro() has not returned yet is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(4) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the MRO of a class whose mro() raised is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(5) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: the instance layout of the class 3, whose MRO is not finished" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWritesNew(6) ^err.0()"
-- A class that an earlier operation made: its MRO write is refused at the pure level.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a write to an object older than the operation" -/
#guard_msgs in
#eval run "      %c.0 : py.Value = pt.mroWritesNew(7) ^err.0()
      %v.0 : py.Value = pt.mroWriteOld(%c.0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "custom", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.int),
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWrites(0) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWrites(1) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWrites(2) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroWrites(3) ^err.0()"

-- `type.__new__` and the model's classes link each class under its bases, and a class linked again
-- goes to the end; `type.__new__` knows whether its instances take weak references when every base
-- is `object` or such a class.
/--
info: StrataPython.Dyn.Sem.Value.str
  { s := "A [B C T] True; B [D] True; C [E D] True; D [] True; E [] True; S [T] False; T [] True; I [] None; _Final [ForwardRef] None; ForwardRef [] None; weakrefsOf (S, A) with __slots__: True",
    ascii := true,
    ascii_eq := _ }
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classLinks(0) ^err.0()"

-- A write to `__bases__` changes a class's bases, its finished MRO, its mark and its counts; an
-- unfinished MRO on either side, a count below 0 and a built-in type are refused.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.int)],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "custom", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.tuple
          #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.int),
            StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]],
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 2,
    StrataPython.Dyn.Sem.Value.int 3]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(0) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write to the class 3 from or to an unfinished MRO" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(1) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write to the class 3 from or to an unfinished MRO" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(2) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a count of running __bases__ writes below 0 for the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(3) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(4) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write to the class 3 from or to an unfinished MRO" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(5) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(6) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(7) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the MRO of a class during a __bases__ write that recomputes it is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.obj 9, StrataPython.Dyn.Sem.Value.obj 5,
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)],
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(1) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.obj 9, StrataPython.Dyn.Sem.Value.obj 5, StrataPython.Dyn.Sem.Value.obj 7,
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.obj 9, StrataPython.Dyn.Sem.Value.obj 5,
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(2) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "reset", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.obj 5,
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "c3", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.obj 5,
        StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(3) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.obj 9, StrataPython.Dyn.Sem.Value.obj 5,
    StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(4) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a lookup on a class during a __bases__ write that recomputes its MRO is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(5) ^err.0()"
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "a write to the special name __hash__ of a class during a write to __bases__ is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(6) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(7) ^err.0()"
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "the instance layout of a class during a __bases__ write that recomputes its MRO is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(8) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: an MRO write that doesn't finish the readying MRO of the class 11" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(9) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.resetReads(10) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(0) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(1) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "A", ascii := true, ascii_eq := _ },
    StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ }]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(2) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool false] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(3) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.str { s := "B", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(4) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.str { s := "compatible", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(5) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.str { s := "B", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(6) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.baseReads(7) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a __bases__ write that visits more subclasses than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(0) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a __bases__ write over a deeper tree of subclasses than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(1) ^err.0()"
/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "Cannot create a consistent method resolution\norder (MRO) for bases A, B", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkChoice(0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "D", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "B", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "A", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ }],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "E", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "C", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "D", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "A", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "B", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ }],
    StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "F", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "E", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "C", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "D", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "A", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "B", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ }]]
-/
#guard_msgs in
#eval runWith (fun _ => 1) "      %v.0 : py.Value = pt.walkChoice(0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.str { s := "X", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "C", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "A", ascii := true, ascii_eq := _ },
        StrataPython.Dyn.Sem.Value.str { s := "object", ascii := true, ascii_eq := _ }],
    StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval runWith (fun _ => 1) "      %v.0 : py.Value = pt.walkChoice(1) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.int 100000 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(2) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.int 2 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(3) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(4) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(5) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a write to a special name of a class over more subclasses than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(6) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(7) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(8) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a linked class that is not a class object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(9) ^err.0()"
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "a __bases__ write that recomputes the type slots of a class whose MRO holds X is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(10) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class in an MRO that is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(11) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class in an MRO that is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.walkCaps(12) ^err.0()"
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "an mro() result without a base of one of its classes, which a running __bases__ write leaves until it recomputes the class, is not modelled yet"
-/
#guard_msgs in
#eval runWith (fun _ => 1) "      %v.0 : py.Value = pt.walkChoice(2) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: object 2 is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(8) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: object 2 is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(9) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a __bases__ write over the class R, whose layout the model doesn't know, is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(10) ^err.0()"
/--
info: fault: Strata.Dyn.Exec.Fault.gap
  "a __bases__ write whose layout check reads an unknown weak-reference flag is not modelled yet"
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(11) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a count of classes in their mro() call below 0 for the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(12) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(13) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: object 2 is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(14) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a count of method-cache cuts below 0 for the class 3" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(15) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(16) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: object 2 is not a class" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.basesPrims(17) ^err.0()"

-- A built-in type keeps no links, so it can't be linked under a base.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "model invariant: a class that is not an object" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.classLinks(1) ^err.0()"

-- A walk into a dict subclass instance reads its dict part.
/-- info: StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictWalkSub(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a walk of a dict whose comparisons may run user code is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictWalkSub(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the function cast is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeWrite(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the function cast is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeWrite(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the function cast is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeWrite(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the function cast is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeWrite(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the function cast is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.nativeWrite(4) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the module m is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the module m is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the module m is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to a module is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to a module is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(4) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "attribute name must be string, not 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(5) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := " expected 2 arguments, got 1", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.moduleWrite(6) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "cannot set 'x' attribute of immutable type 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.immutableWrite() ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class __qualname__ that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class __qualname__ that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(1) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "type __qualname__ must be a str, not B", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class name that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a __slots__ item that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(4) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class __module__ that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(5) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute name that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(6) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute name that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(7) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute name that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(8) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class __module__ that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(9) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a keyword that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSubArg(10) ^err.0()"

/-- A module whose `main` runs `pt.buildClassName` with a class body and the case `k`. -/
def buildClassModule (k : Nat) : String := s!"module m \{
  func @m.body(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %n.0 : py.Value = py.intLit(0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value \{
    entry.0():
      %f.0 : py.Value = py.mkClosure[[]](@m.body, \"<body>\", \"m\")
      %v.0 : py.Value = pt.buildClassName(%f.0, {k}) ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a class name that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval runModule' (buildClassModule 0)

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "__build_class__: name is not a string", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval runText (buildClassModule 1) true

/-- A module whose `main` runs `pt.subclassCases` with the case `k`, a function of no arguments
that gives `pt.mkSubInst j`'s value, and one that raises `pt.mkExc e`'s exception, each captured in
a cell. -/
def subclassModule (k : Nat) (j e : Nat := 0) : String := s!"module m \{
  func @m.f(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = base.refGet[py.Value](%c.0)
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%r.0)
  }
  func @m.g(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%c.0 : base.Ref(py.Value), %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = base.refGet[py.Value](%c.0)
      %r.0 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%x.0)
      ret(%r.0)
  }
  func @m.main() -> py.Value \{
    entry.0():
      %i.0 : py.Value = pt.mkSubInst({j}) ^err.0()
      %c.0 : base.Ref(py.Value) = base.refNew[py.Value](%i.0)
      %f.0 : py.Value = py.mkClosure[[base.Ref(py.Value)]](@m.f, \"f\", \"m\", %c.0)
      %x.0 : py.Value = pt.mkExc({e}) ^err.0()
      %d.0 : base.Ref(py.Value) = base.refNew[py.Value](%x.0)
      %g.0 : py.Value = py.mkClosure[[base.Ref(py.Value)]](@m.g, \"g\", \"m\", %d.0)
      %v.0 : py.Value = pt.subclassCases(%f.0, %g.0, {k}) ^err.0()
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- info: StrataPython.Dyn.Sem.Value.int 9 -/
#guard_msgs in
#eval runText (subclassModule 0) true

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval runText (subclassModule 1) true

/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval runText (subclassModule 2) true

/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.obj 12, StrataPython.Dyn.Sem.Value.bool true] -/
#guard_msgs in
#eval runText (subclassModule 3) true

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a % format that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval runText (subclassModule 4) true

/-- info: StrataPython.Dyn.Sem.Value.str { s := "", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval runText (subclassModule 5 1 0) true

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.ValueError) StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.str { s := "v", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval runText (subclassModule 6 0 1) true

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval runText (subclassModule 7 0 0) true

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "__hash__ method should return an integer", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval runText (subclassModule 8 2 0) true

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "__hash__ method should return an integer", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval runText (subclassModule 9 3 0) true

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a | of a dict whose class overrides how its entries are read is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(0) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a | of a dict whose class overrides how its entries are read is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a | of a dict whose class overrides how its entries are read is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a | of a dict whose class overrides how its entries are read is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a | of a dict whose class overrides how its entries are read is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(4) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.int 1 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(5) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.int 1 -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.dictOrSub(6) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a keyword that is an instance of a subclass of str is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.kwargsStrSub ^err.0()"

-- `mergeKwargs` raises `TypeError` with nothing set, whether the key that is not a `str` comes
-- first or last, and sets both entries of `str` keys.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError), StrataPython.Dyn.Sem.Value.int 0]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mergeKwargsOrder(0) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError), StrataPython.Dyn.Sem.Value.int 0]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mergeKwargsOrder(1) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.none, StrataPython.Dyn.Sem.Value.int 2] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mergeKwargsOrder(2) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "list.append() takes exactly one argument (0 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(0) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "list.append() takes no keyword arguments", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(1) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "str.upper() takes no arguments (1 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(2) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "pop expected at most 1 argument, got 2", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(3) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "divmod expected 2 arguments, got 1", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(4) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "getattr expected at least 2 arguments, got 1", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(5) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "sum() takes at least 1 positional argument (0 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(6) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "sum() takes at most 2 arguments (3 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(7) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "'x' is an invalid keyword argument for sum()", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(8) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "argument for split() given by name ('sep') and position (1)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(9) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "round() missing required argument 'number' (pos 1)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(10) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "sort() takes no positional arguments", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(11) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "splitlines() takes at most 1 argument (2 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(12) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "expected 1 argument, got 0", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(13) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "wrapper __add__() takes no keyword arguments", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(14) ^err.0()"

/--
info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "sum() takes at most 2 keyword arguments (3 given)", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(15) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.tuple
      #[StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1], StrataPython.Dyn.Sem.Value.int 5],
    StrataPython.Dyn.Sem.Value.tuple #[]]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.bindCase(16) ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 6, StrataPython.Dyn.Sem.Value.int 6, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.int 5, StrataPython.Dyn.Sem.Value.int (-5), StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.int 5]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.subclassOps ^err.0()"

/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.int 3, StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.int 9, StrataPython.Dyn.Sem.Value.int 2,
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.str { s := "a", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.subclassContainers ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a list slot on an instance of a subclass of list with its own __radd__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotSub(0) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotSub(1) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a list slot on an instance of a subclass of list with its own __iadd__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotSub(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a list slot found as __mul__ on an instance of a subclass of list is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotSub(3) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for +: 'T' and 'U'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(0) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for +: 'L' and 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(1) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *: 'M' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(2) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *: 'TM' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(3) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *=: 'TM' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(4) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *: 'int' and 'TR'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(5) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.tuple #[StrataPython.Dyn.Sem.Value.int 1, StrataPython.Dyn.Sem.Value.int 2] -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(6) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "can't multiply sequence by non-int of type 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(7) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *=: 'int' and 'TR'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(8) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for +: 'S' and 'str'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(9) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for +: 'LT' and 'list'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(10) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "unsupported operand type(s) for *: 'TL' and 'int'", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.seqSlotCleared(11) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(0) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(1) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(2) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the repr of a set whose class defines __iter__ or __len__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(3) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the repr of a set whose class defines __iter__ or __len__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(4) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "P({1})", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(5) ^err.0()"

/-- info: StrataPython.Dyn.Sem.Value.str { s := "Q()", ascii := true, ascii_eq := _ } -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(6) ^err.0()"

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the repr of a set whose class defines __iter__ or __len__ is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(7) ^err.0()"

/-- info: exception StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.TypeError) StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str
      { s := "'in <string>' requires string as left operand, not I", ascii := true, ascii_eq := _ }] context StrataPython.Dyn.Sem.Value.none -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.strSetSubOps(8) ^err.0()"

-- The checks of a metaclass's own mro(): which bindings run code, the walk of tp_base, and the
-- acceptance of each result.
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool false,
    StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(0) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.bool true, StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true,
    StrataPython.Dyn.Sem.Value.bool false, StrataPython.Dyn.Sem.Value.bool true]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(1) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "c3", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.obj 5,
    StrataPython.Dyn.Sem.Value.obj 3, StrataPython.Dyn.Sem.Value.obj 7,
    StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(2) ^err.0()"
/--
info: StrataPython.Dyn.Sem.Value.tuple
  #[StrataPython.Dyn.Sem.Value.str { s := "custom", ascii := true, ascii_eq := _ }, StrataPython.Dyn.Sem.Value.obj 7,
    StrataPython.Dyn.Sem.Value.obj 5, StrataPython.Dyn.Sem.Value.obj 3,
    StrataPython.Dyn.Sem.Value.builtin (StrataPython.Dyn.Sem.Builtin.object)]
-/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(3) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result that doesn't start with the class is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(4) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result with other classes than C3's is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(5) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result with other classes than C3's is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(6) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result that reorders built-in types or classes with slots is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(7) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result that puts a class before one of its subclasses is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(8) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result that reorders built-in types or classes with slots is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(9) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a chain of bases longer than the model follows" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(10) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool false -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(11) ^err.0()"
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an mro() result that reorders built-in types or classes with slots is not modelled yet" -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(12) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(13) ^err.0()"
/-- info: StrataPython.Dyn.Sem.Value.bool true -/
#guard_msgs in
#eval run "      %v.0 : py.Value = pt.mroChecks(14) ^err.0()"

end StrataPython.Dyn.Sem.RuleTheoremsTest
