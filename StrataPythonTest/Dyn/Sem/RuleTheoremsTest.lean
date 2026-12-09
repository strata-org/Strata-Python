/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Table
import StrataDyn.DSL
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run

set_option autoImplicit false

/-!
# `#py_rule_theorems` and the record's effects

* A rule written over `PyM` gets its theorem; a rule written directly in `Sem`, without a lemma
  of its own, fails `#py_rule_theorems`; so does a `PyM` rule above its declared effect, and one
  that runs a region whose parameter is a ref (`pt.regionCell`; `pt.regionValue`, its twin on a
  `Value`, gets its theorem).
* At `writes`, a rule written directly in `Sem` gets its theorem from its parts when its updates
  keep the store (`pt.readClass`), and fails when one changes an object's class (`pt.reclass`),
  which no proof could give it the theorem: its tree is not within `writes`
  (`reclass_not_within`).

This module also defines `run`, `runText` and `runModule'`, which run a program on Dyn's machine
with `PyT`'s rules.  The runs are in `RuleTheoremsTest/Runs1.lean` to `Runs3.lean`, and new runs go
there too: a run in a module that imports this one is about five times faster than here, and Lake
checks the three modules in parallel.
-/

namespace StrataPython.Dyn.Sem.RuleTheoremsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

/-- Instructions over Python's values that test the record's primitives. -/
public environment PyT extends Py where
  namespace pt
  open py
  insn good (x : Value) : Value
  insn direct (x : Value) : Value
  insn tooHigh (x : Value) : Value
  insn reclass (v c : Value) : base.Unit
  insn readClass (v : Value) : base.Unit
  insn callNew (f : Value) (^err (exc : Value)) : Value
  insn raiseIn (x : Value) (^err (exc : Value)) : Value
  insn classOfNew (x : Value) (^err (exc : Value)) : Value
  insn setOld (k : Value) : Value
  insn probeCase (i : base.Int) : Value
  insn requireIn (x : Value) (^err (exc : Value)) : Value
  insn eqVal (x : Value) : Value
  insn setAny (k : Value) : Value
  insn pick (x : Value) (^err (exc : Value)) : Value
  insn dictPrims (^err (exc : Value)) : Value
  insn setPrims (^err (exc : Value)) : Value
  insn slotInexact (^err (exc : Value)) : Value
  insn popInexact (n : base.Int) (^err (exc : Value)) : Value
  insn nextView (^err (exc : Value)) : Value
  insn setUpdateSub (^err (exc : Value)) : Value
  insn frozenSeal (k : base.Int) (^err (exc : Value)) : Value
  insn nativeDepth (k : base.Int) (^err (exc : Value)) : Value
  insn nativeGapped (k : base.Int) (^err (exc : Value)) : Value
  insn classDescr (k : base.Int) (^err (exc : Value)) : Value
  insn startCheck (k : base.Int) (^err (exc : Value)) : Value
  insn hooks (k : base.Int) (^err (exc : Value)) : Value
  insn partHooks (k : base.Int) (^err (exc : Value)) : Value
  insn staticDescr (k : base.Int) (^err (exc : Value)) : Value
  insn heapAttrs (k : base.Int) (^err (exc : Value)) : Value
  insn dictProxyCase (k : base.Int) (^err (exc : Value)) : Value
  insn viewOps (k : base.Int) (^err (exc : Value)) : Value
  insn viewBare (k : base.Int) (^err (exc : Value)) : Value
  insn setExactCase (^err (exc : Value)) : Value
  insn stubHooks (k : base.Int) (^err (exc : Value)) : Value
  insn stubIssubclass (k : base.Int) (^err (exc : Value)) : Value
  insn callableOpaque (^err (exc : Value)) : Value
  insn callableTpNew (^err (exc : Value)) : Value
  insn sequenceCheckProxy (^err (exc : Value)) : Value
  insn regionValue (c : cell) (&body (x : Value) : raising base.Unit) (^err (exc : Value)) : Value
  insn regionCell (c : cell) (&body (r : cell) : raising base.Unit) (^err (exc : Value)) : Value
  insn regionArity (k : base.Int) (&body (x : Value) : raising base.Unit) (^err (exc : Value)) : Value
  insn listPrims (^err (exc : Value)) : Value
  insn oldPrims (^err (exc : Value)) : Value
  insn newPrims (^err (exc : Value)) : Value
  insn hashOf (i : base.Int) : Value
  insn frozenOr (^err (exc : Value)) : Value
  insn hashDeep (x : Value) : Value
  insn frozenWalk (^err (exc : Value)) : Value
  insn frozenMerge (^err (exc : Value)) : Value
  insn frozenAdd (^err (exc : Value)) : Value
  insn importGaps (k : base.Int) (^err (exc : Value)) : Value
  insn groupLenHint (^err (exc : Value)) : Value
  insn objPrims (^err (exc : Value)) : Value
  insn mroWritesNew (k : base.Int) (^err (exc : Value)) : Value
  insn mroWrites (k : base.Int) (^err (exc : Value)) : Value
  insn mroWriteOld (c : Value) (^err (exc : Value)) : Value
  insn classLinks (k : base.Int) (^err (exc : Value)) : Value
  insn basesPrims (k : base.Int) (^err (exc : Value)) : Value
  insn resetReads (k : base.Int) (^err (exc : Value)) : Value
  insn baseReads (k : base.Int) (^err (exc : Value)) : Value
  insn walkCaps (k : base.Int) (^err (exc : Value)) : Value
  insn walkChoice (k : base.Int) (^err (exc : Value)) : Value
  insn dictWalkSub (k : base.Int) (^err (exc : Value)) : Value
  insn nativeWrite (k : base.Int) (^err (exc : Value)) : Value
  insn moduleWrite (k : base.Int) (^err (exc : Value)) : Value
  insn immutableWrite (^err (exc : Value)) : Value
  insn mroChecks (k : base.Int) (^err (exc : Value)) : Value
  insn strSubArg (k : base.Int) (^err (exc : Value)) : Value
  insn mkSubInst (j : base.Int) (^err (exc : Value)) : Value
  insn mkExc (j : base.Int) (^err (exc : Value)) : Value
  insn subclassCases (f : Value) (g : Value) (k : base.Int) (^err (exc : Value)) : Value
  insn buildClassName (f : Value) (k : base.Int) (^err (exc : Value)) : Value
  insn dictOrSub (k : base.Int) (^err (exc : Value)) : Value
  insn kwargsStrSub (^err (exc : Value)) : Value
  insn mergeKwargsOrder (k : base.Int) (^err (exc : Value)) : Value
  insn bindCase (i : base.Int) (^err (exc : Value)) : Value
  insn subclassOps (^err (exc : Value)) : Value
  insn subclassContainers (^err (exc : Value)) : Value
  insn seqSlotSub (k : base.Int) (^err (exc : Value)) : Value
  insn seqSlotCleared (k : base.Int) (^err (exc : Value)) : Value
  insn strSetSubOps (k : base.Int) (^err (exc : Value)) : Value
  insn resumeCase (f : Value) (^err (exc : Value)) : Value
  insn callInst (^err (exc : Value)) : Value
  insn cTypeStep (k : base.Int) (^err (exc : Value)) : Value
  insn callLevelStep (^err (exc : Value)) : Value
  insn resumeDirect (^err (exc : Value)) : Value
  insn resumeNoFit (^err (exc : Value)) : Value
  insn foreignIter (^err (exc : Value)) : Value
  insn foreignLen (^err (exc : Value)) : Value
  insn strSubIter (^err (exc : Value)) : Value
  insn iterBounds (^err (exc : Value)) : Value
  insn zipNext (^err (exc : Value)) : Value
  insn enumNext (^err (exc : Value)) : Value
  insn revNext (^err (exc : Value)) : Value
  insn listRevNext (^err (exc : Value)) : Value
  insn dictRevNext (^err (exc : Value)) : Value
  insn startZero (^err (exc : Value)) : Value
  insn staleSlice (^err (exc : Value)) : Value
  insn tpNewNoLeak (^err (exc : Value)) : Value
  insn sortInts (^err (exc : Value)) : Value
  insn sortNaN (^err (exc : Value)) : Value
  insn strLowerSigma (^err (exc : Value)) : Value
  insn maketransRule (^err (exc : Value)) : Value
  insn decodeBytearray (^err (exc : Value)) : Value
  end pt

#dyn_types PyT

section
variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

/-- `x`, through `PyM`, after reading the start. -/
@[dyn_sem PyT.good, expose] public def good (x : Value) : Sem ε E Value :=
  runTotal "pt.good" #[] (pure x : PyM σ .pure false Value)

/-- `x`, after writing to the output, directly in `Sem`. -/
@[dyn_sem PyT.direct, expose] public def direct (x : Value) : Sem ε E Value := do
  modifyThe Output fun o => ⟨o.pieces.push "x"⟩
  pure x

/-- `x`, after writing to the output, through `PyM` at `writes`. -/
@[dyn_sem PyT.tooHigh, expose] public def tooHigh (x : Value) : Sem ε E Value :=
  runTotalFree "pt.tooHigh" #[] (do PyWrites.write "x"; pure x : PyM σ .writes true Value)

/-- `c` made the class of the object `v`, directly in `Sem`: an update that changes an existing
object's class, which no rule may make (`Frozen`, the effects' `step`). -/
@[dyn_sem PyT.reclass, expose] public def reclass (v c : Value) : Sem ε E Unit :=
  match v with
  | .obj id => modifyThe (ObjStore σ) fun st => st.update id fun o => { o with cls := c }
  | _ => pure ()

/-- `reclass`'s twin, which reads the store and keeps it. -/
@[dyn_sem PyT.readClass, expose] public def readClass (v : Value) : Sem ε E Unit :=
  match v with
  | .obj _ => do let _ ← getThe (ObjStore σ); pure ()
  | _ => pure ()

/-- A world whose only object is a tuple. -/
def oneTuple : World σ := { store := ⟨#[⟨.builtin .tuple, none, #[], .tuple #[]⟩]⟩ }

/-- **No proof gives `reclass` the `Within` of its theorem**, at any tags and any regions,
successors and state: from a world whose object `0` is a tuple, its update makes the object's
class `None`, which no `step` allows; so its tree is within `writes` neither from every start nor
from the world at its start. -/
theorem reclass_not_within (tg : Tags σ) {rs : List (List Ty × Ty)} {ps : List (List Ty)}
    {S : Type} :
    ¬ (StartWithin .writes (@reclass σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) (.obj 0) .none) ∨
      AnyStart .writes (@reclass σ _ _ (BEff σ rs) (Out (Dec σ) ps S) (bInst rs tg) (.obj 0) .none)) :=
  fun h => by
    have hf := (AnyStart.of_within h ⟨0⟩ (fun _ => False)).2.2.1 oneTuple
    obtain ⟨_, ho, hc, -⟩ := hf 0 _ rfl
    cases Option.some.inj ho.symm
    cases hc

/-- A new `()` and `{}`, then `f((), {})`: an allocation, then a call one Python call deeper. -/
@[dyn_sem PyT.callNew, expose]
public def callNew (f : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let kw ← PyPure.allocDict
    PyCalls.callFunc f (.tuple #[]) kw : PyM σ .calls false Value)

/-- `ValueError("m")`, raised while `x` is being handled, without reading the start. -/
@[dyn_sem PyT.raiseIn, expose]
public def raiseIn (x : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    PyWrites.setHandled x
    Proto.raiseBuiltin "ValueError" "m" : PyM σ .writes true Value)

/-- `type()` of a new exception of the class `x`. -/
@[dyn_sem PyT.classOfNew, expose]
public def classOfNew (x : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let l ← PyPure.allocExc x #[] #[] (PyPure.imm (m := PyM σ .reads true) Imm.none)
    PyReads.classOf l : PyM σ .reads true Value)

/-- The import rules' gaps: an import after `builtins.__import__` was replaced (`k = 0`) or deleted
(`k = 1`); a reference into another module than `builtins` (`2`) and to a name that `builtins`
lacks (`3`); and `from builtins import __dict__` (otherwise). -/
@[dyn_sem PyT.importGaps, expose] public def importGaps (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (do
    let imp := Value.ofString "__import__"
    if k == 0 then
      PyWrites.dictSet (Value.obj 0) imp Value.none none fun _ => pure false
      return ← Proto.importModule "builtins" false
    if k == 1 then
      discard <| PyWrites.dictDelete (Value.obj 0) imp none fun _ => pure false
      return ← Proto.importFrom "builtins" "len"
    if k == 2 then return ← Proto.qualifiedRef "math" "pi"
    if k == 3 then return ← Proto.qualifiedRef "builtins" "nope"
    Proto.importFrom "builtins" "__dict__"
    : PyM σ .writes true Value)

/-- An own-object write to the `builtins` dict, which is older than the operation. -/
@[dyn_sem PyT.setOld, expose] public def setOld (k : Value) : Sem ε E Value :=
  runTotal "pt.setOld" #[] (do
    PyNew.dictSetNew (Value.obj 0) k k none fun _ => pure false
    pure k : PyM σ .pure false Value)

/-- A write at `writes` to the `builtins` dict, which is older than the operation, then a lookup of
what it wrote. -/
@[dyn_sem PyT.setAny, expose] public def setAny (k : Value) : Sem ε E Value :=
  runTotalFree "pt.setAny" #[] (do
    PyWrites.dictSet (Value.obj 0) k (Value.ofString "set") none fun _ => pure false
    return (← PyReads.dictFind (Value.obj 0) k none fun _ => pure false).getD Value.none
    : PyM σ .writes true Value)

/-- A lookup in the `builtins` dict of the key that `i` picks, with or without a given hash:
the hash that doesn't match, an object without its hash, an unhashable key, a NaN, a tuple
that holds an object, and tuples nested 901 and 900 deep. -/
@[dyn_sem PyT.probeCase, expose] public def probeCase (i : Int) : Sem ε E Value :=
  runTotalFree "pt.probeCase" #[] (do
    let (k, h) : Value × Option Hash := match i with
      | 0 => (.int 1, some (.exact 99))
      | 1 => (.obj 0, none)
      | 2 => (.builtin .__spec__, none)
      | 3 => (.ofFloat (0.0 / 0.0), none)
      | 4 => (.tuple #[.obj 0], none)
      | 5 => ((List.range 901).foldl (fun v _ => .tuple #[v]) (.int 0), none)
      | _ => ((List.range 900).foldl (fun v _ => .tuple #[v]) (.int 0), none)
    let _ ← PyReads.dictFind (Value.obj 0) k h fun _ => pure false
    pure Value.none : PyM σ .reads true Value)

/-- `requireDefined` of an unassigned value while `x` is being handled. -/
@[dyn_sem PyT.requireIn, expose]
public def requireIn (x : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    PyWrites.setHandled x
    Proto.requireDefined (Value.undef "y") "y" "NameError" "m" : PyM σ .writes true Value)

/-- A lookup whose `__eq__` changes the found entry's value: the result is the new value.  The
key is an object of a class that is not built in (the `builtins` dict stands for it), so that
the lookup compares it through `eq`. -/
@[dyn_sem PyT.eqVal, expose] public def eqVal (x : Value) : Sem ε E Value :=
  runTotal "pt.eqVal" #[] (do
    let d ← PyPure.allocDict
    let k ← PyPure.allocExc (Value.obj 0) #[] #[] x
    let k' ← PyPure.allocExc (Value.obj 0) #[] #[] x
    PyNew.dictSetNew d k (Value.ofString "old") (some (.exact 7)) fun _ => pure false
    let r ← PyReads.dictFind d k' (some (.exact 7)) fun _ => do
      PyNew.dictSetNew d k (Value.ofString "new") (some (.exact 7)) fun _ => pure false
      pure true
    pure (r.getD Value.none) : PyM σ .calls false Value)

/-- `x`, after reading the start only when `x` is an object: `runRuleIf`, which the command
proves. -/
@[dyn_sem PyT.pick, expose] public def pick (x : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRuleIf (x matches .obj _) err #[] (pure x : PyM σ .pure false Value)
    (pure x : PyM σ .pure true Value)

/-- An entry of a dict's entry array as a value: its key and value, or `'hole'` or `'past'`. -/
public def atValue : EntryAt Value → Value
  | .entry k v _ => .tuple #[k, v]
  | .hole => .ofString "hole"
  | .past => .ofString "past"

/-- A slot of a set's table as a value: its key, or `'hole'` or `'past'`. -/
public def slotValue : SlotAt Value → Value
  | .entry k _ => k
  | .hole => .ofString "hole"
  | .past => .ofString "past"

/-- The dict primitives that the operations of this piece don't reach, on `{1: 'a', 2: 'b', 3: 'c'}`:
delete `2`, read positions 1 and 3, the array's size and the deletion flag, pop the last entry,
read the size again (CPython's `dk_nentries`, which keeps the hole), and copy the entries at
position 0. -/
@[dyn_sem PyT.dictPrims, expose] public def dictPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let d ← PyPure.allocDict
    for (k, v) in [(1, "a"), (2, "b"), (3, "c")] do
      PyNew.dictSetNew d (Value.int k) (Value.ofString v) none fun _ => pure false
    let del ← PyNew.dictDeleteNew d (Value.int 2) none fun _ => pure false
    let at1 ← PyReads.dictEntryAt d 1
    let at3 ← PyReads.dictEntryAt d 3
    let n ← PyReads.dictEntriesSize d
    let (deleted, _) ← PyReads.dictFlags d
    let pop ← PyNew.dictPopitemNew d
    let n' ← PyReads.dictEntriesSize d
    let c ← PyReads.allocDictFrom d (· == 0)
    let ce ← PyReads.dictEntries c
    pure (Value.tuple #[del.getD .none, atValue at1, atValue at3, .int n, .bool deleted,
      (pop.map fun (k, v) => Value.tuple #[k, v]).getD .none, .int n', .tuple (ce.map (·.1))])
    : PyM σ .reads false Value)

/-- The set primitives that the operations of this piece don't reach, on `{1, 9}`: slots 0, 1, 6
and 8, then three pops; `setTrim` on a set with two dummies; and `setReserve` on an empty set. -/
@[dyn_sem PyT.setPrims, expose] public def setPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let s ← PyPure.allocSet false false
    for k in [1, 9] do PyNew.setAddNew s (Value.int k) none fun _ => pure false
    let slots ← [0, 1, 6, 8].mapM (PyReads.setSlotAt s)
    let p1 ← PyNew.setPopNew s
    let p2 ← PyNew.setPopNew s
    let p3 ← PyNew.setPopNew s
    -- Ten members grow the table to 32 slots; with nine of them deleted, the dummies fill more
    -- than a quarter of it, and `setTrim` shrinks it to 8 slots: slot 31 is past the end.
    let t ← PyPure.allocSet false false
    for k in List.range 10 do PyNew.setAddNew t (Value.int k) none fun _ => pure false
    for k in List.range 9 do discard <| PyNew.setDiscardNew t (Value.int k) none fun _ => pure false
    let before ← PyReads.setSlotAt t 31
    PyNew.setTrimNew t
    let after ← PyReads.setSlotAt t 31
    -- `setReserve` for 10 more members grows 8 slots to 32: slot 31 exists.
    let r ← PyPure.allocSet false false
    PyNew.setReserveNew r 10
    let at31 ← PyReads.setSlotAt r 31
    pure (Value.tuple ((slots.map slotValue).toArray ++ #[p1.getD .none, p2.getD .none, p3.getD .none,
      slotValue before, slotValue after, slotValue at31]))
    : PyM σ .reads false Value)

/-- `checkKwargs` of a kwargs dict whose key is an instance of a subclass of `str`, which CPython
accepts: a gap. -/
@[dyn_sem PyT.kwargsStrSub, expose] public def kwargsStrSub (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "S", qualname := "S", «module» := "m", bases := #[.builtin .str],
        mro := .c3 #[.builtin .str, .builtin .object], ns, base := .builtin .str, solidBase := .builtin .str })
    let k ← PyReads.allocInstance c (.str (.ofString "a")) #[] #[]
    let kw ← PyPure.allocDict
    PyWrites.dictSet kw k (.int 1) (some (.exact 7)) fun _ => pure false
    Proto.checkKwargs kw
    pure Value.none
    : PyM σ .writes true Value)

/-- `Library.mergeKwargs` of a new dict and a kwargs dict whose keys are `1` and `'a'` (`0`), `'a'`
and `1` (`1`), or `'a'` and `'b'` (`2`): the class of the exception it raises, or `None`, and the
number of entries it set.  It checks every key before it sets the first, so `dict(**{'a': 3, 1: 2})`
sets nothing before its `TypeError`. -/
@[dyn_sem PyT.mergeKwargsOrder, expose] public def mergeKwargsOrder (k : Int)
    (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let kw ← PyPure.allocDict
    let entries : List (Value × Value) := match k with
      | 0 => [(.int 1, .int 2), (Value.ofString "a", .int 3)]
      | 1 => [(Value.ofString "a", .int 3), (.int 1, .int 2)]
      | _ => [(Value.ofString "a", .int 3), (Value.ofString "b", .int 4)]
    for (key, v) in entries do
      PyWrites.dictSet kw key v none fun _ => pure false
    let self ← PyPure.allocDict
    let cls ← tryCatch (do Library.mergeKwargs self kw; pure Value.none)
      fun x => PyReads.classOf x
    pure (Value.tuple #[cls, .int (← PyReads.dictLen self)])
    : PyM σ .writes true Value)

/-- `|` and `|=` of dicts with an instance `d` of a subclass `D` of `dict` that holds one entry:
`{} | d` (`0`) and `e |= d` (`1`) when `D` sets `__iter__`, which makes CPython's merge take its
slow path; `d | {}` with that `D` (`2`); `{} | d` when `D` sets `keys` (`3`) or
`__getattribute__` (`4`), which CPython's lookup of `keys` runs; `d | {}` when `D` sets
`__getattribute__`, which `PyDict_Copy` doesn't look at (`5`); and `{} | d` when `D` keeps
dict's reads (`6`). The cases that read the entries directly give the result's length. -/
@[dyn_sem PyT.dictOrSub, expose] public def dictOrSub (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let set? : Option String := match k with
      | 0 | 1 | 2 => some "__iter__"
      | 3 => some "keys"
      | 4 | 5 => some "__getattribute__"
      | _ => none
    if let some n := set? then
      PyNew.dictSetNew ns (Value.ofString n) (.builtin .tuple) none fun _ => pure false
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "D", qualname := "D", «module» := "m", bases := #[.builtin .dict],
        mro := .c3 #[.builtin .dict, .builtin .object], ns, base := .builtin .dict, solidBase := .builtin .dict })
    let d ← PyReads.allocInstance c .dict #[] #[]
    PyWrites.dictSet d (.int 1) (.int 10) none fun _ => pure false
    let e ← PyPure.allocDict
    let r ← match k with
      | 1 => Builtins.dictIorBody e (.tuple #[d]) (← PyPure.allocDict)
      | 2 | 5 => Builtins.dictOrBody "__or__" false d (.tuple #[e]) (← PyPure.allocDict)
      | _ => Builtins.dictOrBody "__or__" false e (.tuple #[d]) (← PyPure.allocDict)
    pure (Value.int (← PyReads.dictLen r))
    : PyM σ .writes true Value)

/-- A write of `__name__` (`0`) and of a plain name (`1`), a deletion of a plain name (`2`), and
`object.__setattr__` (`3`) and `object.__delattr__` (`4`) of a plain name, on a native function:
each stops with a gap. -/
@[dyn_sem PyT.nativeWrite, expose] public def nativeWrite (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let f ← PyPure.allocObj (.builtin .function) (.native
      { key := "k", kind := .function, name := "cast", qualname := "cast", «module» := "typing" })
    match k with
    | 0 => Proto.setAttr f "__name__" (some (Value.ofString "z"))
    | 1 => Proto.setAttr f "foo" (some (.int 1))
    | 2 => Proto.setAttr f "foo" none
    | 3 => discard <| Builtins.objectSetattr f (.tuple #[Value.ofString "foo", .int 1]) (← PyPure.allocDict)
    | _ => discard <| Builtins.objectDelattr f (.tuple #[Value.ofString "foo"]) (← PyPure.allocDict)
    pure Value.none
    : PyM σ .writes true Value)

/-- Writes of a plain name to a module whose `writesGap` flag is set (`0` to `2`) and to one whose
flag is not set (`3`, `4`), by `setattr` (`0`), `delattr` (`3`), `object.__setattr__` (`1`, `4`)
and `object.__delattr__` (`2`): each stops with a gap.  `object.__setattr__` with a name that is
not a `str` (`5`) or with one argument (`6`) raises CPython's `TypeError` first. -/
@[dyn_sem PyT.moduleWrite, expose] public def moduleWrite (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let gapped ← PyPure.allocObj (.builtin .module) (.module "m" #[] true #[])
    let plain ← PyPure.allocObj (.builtin .module) (.module "n" #[] false #[])
    match k with
    | 0 => Proto.setAttr gapped "foo" (some (.int 1))
    | 1 => discard <| Builtins.objectSetattr gapped (.tuple #[Value.ofString "foo", .int 1]) (← PyPure.allocDict)
    | 2 => discard <| Builtins.objectDelattr gapped (.tuple #[Value.ofString "foo"]) (← PyPure.allocDict)
    | 3 => Proto.setAttr plain "foo" none
    | 4 => discard <| Builtins.objectSetattr plain (.tuple #[Value.ofString "foo", .int 1]) (← PyPure.allocDict)
    | 5 => discard <| Builtins.objectSetattr gapped (.tuple #[.int 1, .int 1]) (← PyPure.allocDict)
    | _ => discard <| Builtins.objectSetattr gapped (.tuple #[Value.ofString "foo"]) (← PyPure.allocDict)
    pure Value.none
    : PyM σ .writes true Value)

/-- A write of a plain name to `int`, an immutable built-in type: CPython's `TypeError`. (The
message of a type whose C name differs from its name is `pt.hooks(31)`'s.) -/
@[dyn_sem PyT.immutableWrite, expose] public def immutableWrite (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    Proto.setAttr (.builtin .int) "x" (some (.int 1))
    pure Value.none
    : PyM σ .writes true Value)

/-- A class's MRO state as a value: a tuple of the state's name and its classes, or the name. -/
@[expose] public def mroShown (r : ClassMro Value) : Value := match r with
  | .c3 t => .tuple (#[Value.ofString "c3"] ++ t)
  | .custom t => .tuple (#[Value.ofString "custom"] ++ t)
  | .readying => Value.ofString "readying"
  | .failed => Value.ofString "failed"
  | .reset t => .tuple (#[Value.ofString "reset"] ++ t)

/-- The checks of a metaclass's own `mro()` on the case that `k` picks, with plain classes `A`,
`B(A)` and `X`:
* `0`: `bindCallsCodeN` on a property, a classmethod of a property, `type.__doc__`, a classmethod
  of `type.mro`, a staticmethod, `type.mro`, an instance of a class with `__get__` and
  `type.__annotations__`;
* `1`: `isSubtypeChain` of a readying class `C(B)` and `A`, `X` and `object`, and of a readying
  class `G(ExceptionGroup)` and `Exception` and `BaseExceptionGroup`;
* `2` to `9`: `acceptMro` for a class `C(B, X)`, whose C3 order is `(B, A, X, object)`, and the
  results `(C, B, A, X, object)`, `(C, X, B, A, object)`, `(B, C, A, X, object)`,
  `(C, B, A, object)`, `(C, B, A, B, object)`, `(C, B, A, object, X)` with `X` a class with
  slots, and `(C, A, B, X, object)`, of which the first is C3's order (`.c3`) and the second is
  accepted as a reorder (`.custom`); then (`9`) a class `D(A, ValueError)` and the result
  `(D, A, Exception, ValueError, BaseException, object)`. An accepted result shows as a tuple of
  its state's name and its classes;
* `12`: `acceptMro` for the class `C(B, X)` and the result `(C, B, A, object, X)`, which moves `X`, a
  C type that a piece makes (`cType`), after `object`, and which stops with a gap, as for a class with
  slots; only made-up data gives this, since no class has a C type as a base;
* `10`: `isSubtypeChain` of a readying class whose chain of bases holds more than `tpNewFuel`
  classes without an MRO, which only made-up data gives, and which stops with a gap;
* `11` and `13`: `isSubtypeChain` of a readying class `R(K)`, where `K(K(K(A)))` are three classes
  whose stored MROs hold only themselves, shorter than their chains of bases, as a running
  `__bases__` write can leave them, and of `X`, which is not on the chain (`11`), and of `A`, which
  is at its end (`13`): the walk goes on along the chain when an MRO is too short for it;
* `14`: the same as `13`, where each `K` has the state `reset` that a running `__bases__` write
  gives, with only itself. -/
@[dyn_sem PyT.mroChecks, expose] public def mroChecks (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let mk (name : String) (bases : Array Value) (mro : ClassMro Value) (slots : Array String := #[])
        (cType := false) : PyM σ .writes false Value := do
      let ns ← PyPure.allocDict
      PyPure.allocObj (.builtin .type) (.cls
        { name, qualname := name, «module» := "m", bases, mro, ns, base := bases.getD 0 object,
          solidBase := if slots.isEmpty && !cType then object else .none, slots, cType })
    let a ← mk "A" #[object] (.c3 #[object])
    let b ← mk "B" #[a] (.c3 #[a, object])
    let x ← mk "X" #[object] (.c3 #[object]) (if k == 7 then #["s"] else #[]) (cType := k == 12)
    if k == 0 then
      let prop ← PyPure.allocObj (.builtin .property) (.property .none .none .none .none)
      let cmProp ← PyPure.allocObj (.builtin .classmethod) (.classmethod (some prop))
      let typeMro := PyPure.imm (m := PyM σ .writes false) (.descr .type "mro" .method)
      let cmMro ← PyPure.allocObj (.builtin .classmethod) (.classmethod (some typeMro))
      let sm ← PyPure.allocObj (.builtin .staticmethod) (.staticmethod (some prop))
      let gns ← PyPure.allocDict
      PyNew.dictSetNew gns (Value.ofString "__get__") .none none fun _ => pure false
      let g ← PyPure.allocObj (.builtin .type) (.cls
        { name := "G", qualname := "G", «module» := "m", bases := #[object], mro := .c3 #[object],
          ns := gns, base := object, solidBase := object })
      let gi ← PyReads.allocInstance g .plain #[] #[]
      let doc := PyPure.imm (m := PyM σ .writes false) (.descr .type "__doc__" .getset)
      let ann := PyPure.imm (m := PyM σ .writes false) (.descr .type "__annotations__" .getset)
      let mut rs : Array Value := #[]
      for d in #[prop, cmProp, doc, cmMro, sm, typeMro, gi, ann] do
        rs := rs.push (.bool (← Proto.bindCallsCodeN Proto.dispatchDepth d))
      return Value.tuple rs
    if k == 1 then
      let c ← mk "C" #[b] .readying
      let eg := Value.builtin .ExceptionGroup
      let g ← mk "G" #[eg] .readying
      let mut rs : Array Value := #[]
      for (s, t) in #[(c, a), (c, x), (c, object), (g, .builtin .Exception), (g, .builtin .BaseExceptionGroup)] do
        rs := rs.push (.bool (← Proto.isSubtypeChain s t))
      return Value.tuple rs
    if k == 10 || k == 11 || k == 13 || k == 14 then
      let mut c := a
      for _ in [0:(if k == 10 then Proto.tpNewFuel else 3)] do
        c ← mk "K" #[c] (if k == 10 then .readying else if k == 14 then .reset #[] else .c3 #[])
      let r ← mk "R" #[c] .readying
      return .bool (← Proto.isSubtypeChain r (if k == 10 || k == 11 then x else a))
    if k == 9 then
      let ve := Value.builtin .ValueError
      let d ← mk "D" #[a, ve] .readying
      let exc := Value.builtin .Exception
      let be := Value.builtin .BaseException
      return mroShown (← Builtins.acceptMro d #[d, a, exc, ve, be, object] #[a, ve, exc, be, object])
    let c ← mk "C" #[b, x] .readying
    let c3 := #[b, a, x, object]
    let result := match k with
      | 2 => #[c, b, a, x, object]
      | 3 => #[c, x, b, a, object]
      | 4 => #[b, c, a, x, object]
      | 5 => #[c, b, a, object]
      | 6 => #[c, b, a, b, object]
      | 7 | 12 => #[c, b, a, object, x]
      | _ => #[c, a, b, x, object]
    return mroShown (← Builtins.acceptMro c result c3)
    : PyM σ .writes false Value)

/-- `guardDictWalk` of an empty dict into an instance of a subclass of `dict`, which it reads as a
dict: `None` when the instance is empty (`0`), and the gap of a walk that may run user code when
it holds a key of a user class with an exact hash (`1`). -/
@[dyn_sem PyT.dictWalkSub, expose] public def dictWalkSub (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "D", qualname := "D", «module» := "m", bases := #[.builtin .dict],
        mro := .c3 #[.builtin .dict, .builtin .object], ns, base := .builtin .dict, solidBase := .builtin .dict })
    let d ← PyReads.allocInstance c .dict #[] #[]
    if k == 1 then
      let kns ← PyPure.allocDict
      let kc ← PyPure.allocObj (.builtin .type) (.cls
        { name := "K", qualname := "K", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns := kns, base := .builtin .object, solidBase := .builtin .object })
      let key ← PyReads.allocInstance kc .plain #[] #[]
      PyNew.dictSetNew d key (.int 1) (some (.exact 7)) fun _ => pure false
    Proto.guardDictWalk (← PyPure.allocDict) d
    pure Value.none
    : PyM σ .reads false Value)

/-- The object primitives that the operations of this piece don't reach, or reach only in part, on a
new class `C` with the slots `a` and `b` and no instance dict, and an instance of it: set slot 1,
read slots 1 and 0, delete slot 1 and read it again; the instance's `__dict__` (none); rename the
class `D`; give a new class `R`, whose MRO is `readying`, the MRO `(R, int, object)`; add a module
`mm` and read it back; and set and read the count of running `__build_class__` calls; and the bytes
of an instance of a class `B(bytes)`. -/
@[dyn_sem PyT.objPrims, expose] public def objPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "C", qualname := "C", «module» := "m", bases := #[object], mro := .c3 #[object],
        ns := ← PyPure.allocDict, base := object, solidBase := .none, instanceDict := false, slots := #["a", "b"] })
    let o ← PyReads.allocInstance c .plain #[] #[none, none]
    PyWrites.slotSet o 1 (.int 7)
    let s1 ← PyReads.slotGet o 1
    let s0 ← PyReads.slotGet o 0
    PyWrites.slotDel o 1
    let s1' ← PyReads.slotGet o 1
    let d ← PyReads.objDict o
    PyWrites.classSetName c "D" "D"
    let some cd ← Proto.classData? c | pure (Value.ofString "not a class")
    let r ← PyPure.allocObj (.builtin .type) (.cls
      { name := "R", qualname := "R", «module» := "m", bases := #[object], mro := .readying,
        ns := ← PyPure.allocDict, base := object, solidBase := object })
    PyNew.classSetMroNew r (.custom #[.builtin .int, object])
    let some rd ← Proto.classData? r | pure (Value.ofString "not a class")
    let rTail : Value := match rd.mro with
      | .c3 t => .tuple #[.ofString "c3", .tuple t]
      | .custom t => .tuple #[.ofString "custom", .tuple t]
      | .readying => .ofString "readying"
      | .failed => .ofString "failed"
      | .reset t => .tuple #[.ofString "reset", .tuple t]
    let mo ← PyPure.allocObj (.builtin .module) (.module "mm" #[] false #[])
    PyReads.moduleAdd "mm" mo
    let back ← PyReads.moduleGet "mm"
    let bytes := Value.builtin .bytes
    let bc ← PyPure.allocObj (.builtin .type) (.cls
      { name := "B", qualname := "B", «module» := "m", bases := #[bytes], mro := .c3 #[bytes, object],
        ns := ← PyPure.allocDict, base := bytes, solidBase := bytes })
    let bv ← PyReads.bytesView (← PyReads.allocInstance bc (.bytes #[1]) #[] #[])
    pure (Value.tuple #[s1.getD (.ofString "unset"), s0.getD (.ofString "unset"),
      s1'.getD (.ofString "unset"), .bool d.isSome, .ofString cd.name, .ofString cd.qualname,
      rTail, .bool (back == some mo), .bool (bv == some #[1])])
    : PyM σ .writes false Value)

/-- The MRO write or read that `k` picks, on a new class `R`: `0` finishes a readying class with
the MRO `(R, int, object)` and reads it back with its kind; `1` writes to a class that C3 made;
`2` writes a second time; `3` writes `readying` over `readying`; `4` and `5` read the MRO of a
readying class and of a failed one; `6` makes an instance of a readying class; `7` returns a
new readying class, for `mroWriteOld` in a later operation. -/
@[expose] public def mroWriteCase {m : Type → Type 1} [PyWrites m Value] [PyNew m Value] (k : Int) : m Value := do
  let object := Value.builtin .object
  let mk (mro : ClassMro Value) : m Value := do
    PyPure.allocObj (.builtin .type) (.cls
      { name := "R", qualname := "R", «module» := "m", bases := #[object], mro,
        ns := ← PyPure.allocDict, base := object, solidBase := object })
  let custom : ClassMro Value := .custom #[.builtin .int, object]
  if k == 0 then
    let r ← mk .readying
    PyNew.classSetMroNew r custom
    let some rd ← Proto.classData? r | return Value.ofString "not a class"
    return match rd.mro with
      | .c3 t => .tuple #[.ofString "c3", .tuple t]
      | .custom t => .tuple #[.ofString "custom", .tuple t]
      | .readying => .ofString "readying"
      | .failed => .ofString "failed"
      | .reset t => .tuple #[.ofString "reset", .tuple t]
  if k == 1 then
    PyNew.classSetMroNew (← mk (.c3 #[object])) custom
    return Value.none
  let r ← mk .readying
  if k == 7 then return r
  if k == 2 then
    PyNew.classSetMroNew r custom
    PyNew.classSetMroNew r (.c3 #[object])
    return Value.none
  if k == 3 then
    PyNew.classSetMroNew r .readying
    return Value.none
  if k == 6 then
    discard <| PyReads.allocInstance r .plain #[] #[]
    return Value.none
  if k == 5 then PyNew.classSetMroNew r .failed
  return Value.tuple ((← Proto.mroOf r).getD #[])

/-- `mroWriteCase k` at the level where the MRO write must be to a class of the operation. -/
@[dyn_sem PyT.mroWritesNew, expose]
public def mroWritesNew (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (mroWriteCase k : PyM σ .writes false Value)

/-- `mroWriteCase k` at the level of `type.__new__`, which calls user code. -/
@[dyn_sem PyT.mroWrites, expose]
public def mroWrites (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (mroWriteCase k : PyM σ .writes true Value)

/-- `classSetMroNew` on the class `c`, which an earlier operation made: a model-invariant failure,
since an operation finishes only the MRO of a class that it made itself. -/
@[dyn_sem PyT.mroWriteOld, expose]
public def mroWriteOld (c : Value) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    PyNew.classSetMroNew c (.c3 #[Value.builtin .object])
    return Value.none
    : PyM σ .writes false Value)

/-- `k = 0`: the links and the weak-reference flags of the classes that `type.__new__` makes for
`A`, `B(A)`, `C(A)`, `D(B, C)`, `E(C)`, `S` with `__slots__ = ()`, `T(A, S)` with `__slots__ = ()`
and `I(int)`, after `D` is linked again under `B` and `C`; then those of the model's classes
`typing._Final` and its subclass `typing.ForwardRef`; then `weakrefsOf` for the bases `(S, A)` with
`__slots__`, where only `A`, which isn't the best base, gives weak references. `k = 1`: a link
of the built-in `int`. -/
@[dyn_sem PyT.classLinks, expose]
public def classLinks (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    if k == 1 then
      PyWrites.classRelink (.builtin .int) #[] #[.builtin .object]
      return Value.none
    let mk (name : String) (bases : Array Value) (slots : Bool) : PyM σ .writes false Value := do
      let ns ← PyPure.allocDict
      PyWrites.dictSet ns (.ofString "__module__") (.ofString "m") none fun _ => pure false
      if slots then PyWrites.dictSet ns (.ofString "__slots__") (.tuple #[]) none fun _ => pure false
      Builtins.typeNew (.builtin .type) (.tuple #[.builtin .type, .ofString name, .tuple bases, ns])
        (← PyPure.allocDict)
    let a ← mk "A" #[] false
    let b ← mk "B" #[a] false
    let c ← mk "C" #[a] false
    let d ← mk "D" #[b, c] false
    let e ← mk "E" #[c] false
    PyWrites.classRelink d #[b, c] #[b, c]
    let s ← mk "S" #[] true
    let t ← mk "T" #[a, s] true
    let i ← mk "I" #[.builtin .int] false
    let fwd ← Modules.forwardRefDecl.make
    let some fd ← Proto.classData? fwd | return Value.ofString "not a class"
    let flag : Option Bool → String
      | some true => "True" | some false => "False" | none => "None"
    let mut out := ""
    for x in [a, b, c, d, e, s, t, i] ++ fd.bases.toList ++ [fwd] do
      let some cd ← Proto.classData? x | return Value.ofString "not a class"
      let subs ← cd.subclasses.toList.mapM fun y => do
        let some yd ← Proto.classData? y | pure "?"
        pure yd.name
      out := out ++ s!"{cd.name} [{" ".intercalate subs}] {flag cd.weakrefs}; "
    let w ← Builtins.weakrefsOf #[s, a] true
    pure (Value.ofString s!"{out}weakrefsOf (S, A) with __slots__: {flag w}")
    : PyM σ .writes false Value)

/-- The primitives of a write to `__bases__`, on a new class `R` over `object` whose MRO is `mro`:
`k = 0` writes `R`'s bases, its finished MRO, its mark and its three counts, and reads them back;
`1` and `2` write an MRO from a readying one and to a readying one; `3` takes 1 from a count of 0
of running writes; `4` writes the bases of the built-in `int`; `5` writes a failed MRO; `6` and `7`
write the MRO and the count of `int`; `8` and `9` write the MRO and the count of a dict; `10` and
`11` read the layout facts of `R`, which no `weakrefs` flag gives; `12` takes 1 from a count of 0
of classes in their `mro()` call, and `13` and `14` write that count for `int` and for a dict;
`15` takes 1 from a count of 0 of method-cache cuts, and `16` and `17` write that count for `int`
and for a dict. -/
@[dyn_sem PyT.basesPrims, expose]
public def basesPrims (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let mk (mro : ClassMro Value) : PyM σ .writes false Value := do
      PyPure.allocObj (.builtin .type) (.cls
        { name := "R", qualname := "R", «module» := "m", bases := #[object], mro,
          ns := ← PyPure.allocDict, base := object, solidBase := object })
    if k == 1 then
      PyWrites.classSetMroState (← mk .readying) (.c3 #[object])
      return Value.none
    if k == 2 then
      PyWrites.classSetMroState (← mk (.c3 #[object])) .readying
      return Value.none
    if k == 3 then
      PyWrites.classCountNewBase (← mk (.c3 #[object])) false
      return Value.none
    if k == 4 then
      PyWrites.classSetBases (.builtin .int) #[object] object
      return Value.none
    if k == 5 then
      PyWrites.classSetMroState (← mk (.c3 #[object])) .failed
      return Value.none
    if k == 6 then
      PyWrites.classSetMroState (.builtin .int) (.c3 #[object])
      return Value.none
    if k == 7 then
      PyWrites.classCountNewBase (.builtin .int) true
      return Value.none
    if k == 8 then
      PyWrites.classSetMroState (← PyPure.allocDict) (.c3 #[object])
      return Value.none
    if k == 9 then
      PyWrites.classCountNewBase (← PyPure.allocDict) true
      return Value.none
    if k == 10 then
      Builtins.checkLayoutKnown #[← mk (.c3 #[object]), object]
      return Value.none
    if k == 11 then
      discard <| Builtins.layoutFlags (← mk (.c3 #[object]))
      return Value.none
    if k == 12 then
      PyWrites.classCountReadying (← mk (.c3 #[object])) false
      return Value.none
    if k == 13 then
      PyWrites.classCountReadying (.builtin .int) true
      return Value.none
    if k == 14 then
      PyWrites.classCountReadying (← PyPure.allocDict) true
      return Value.none
    if k == 15 then
      PyWrites.classCountCacheCut (← mk (.c3 #[object])) false
      return Value.none
    if k == 16 then
      PyWrites.classCountCacheCut (.builtin .int) true
      return Value.none
    if k == 17 then
      PyWrites.classCountCacheCut (← PyPure.allocDict) true
      return Value.none
    let r ← mk (.c3 #[object])
    PyWrites.classSetBases r #[.builtin .int] (.builtin .int)
    PyWrites.classSetMroState r (.custom #[.builtin .int, object])
    PyWrites.classMarkWrite r (some r)
    PyWrites.classCountNewBase r true
    PyWrites.classCountNewBase r true
    PyWrites.classCountNewBase r false
    PyWrites.classCountReadying r true
    PyWrites.classCountReadying r true
    PyWrites.classCountReadying r true
    PyWrites.classCountReadying r false
    PyWrites.classCountCacheCut r true
    PyWrites.classCountCacheCut r true
    PyWrites.classCountCacheCut r false
    PyWrites.classCountCacheCut r true
    PyWrites.classCountCacheCut r true
    let some rd ← Proto.classData? r | return Value.ofString "not a class"
    let mro : Value := match rd.mro with
      | .c3 t => .tuple #[.ofString "c3", .tuple t]
      | .custom t => .tuple #[.ofString "custom", .tuple t]
      | .readying => .ofString "readying"
      | .failed => .ofString "failed"
      | .reset t => .tuple #[.ofString "reset", .tuple t]
    let marked := match rd.basesWrite with
      | some w => w == r
      | none => false
    pure (Value.tuple #[.tuple rd.bases, mro, .bool marked, .int rd.newBaseOf,
      .int rd.readyingSubclasses, .int rd.cacheCuts])
    : PyM σ .writes false Value)

/-- The readers of a class `R` whose MRO a running `__bases__` write has recomputed: `R`'s bases are
`(B,)` and its MRO is `reset` to `(R, B, object)`, where its old MRO was `(R, A, object)`, and `R`
is held by that write. `k = 0` reads `R`'s MRO as lookups do (a gap); `1` reads it as CPython's
`tp_mro` (`mroRawOf`), and `issubclass` of `B` and `A`, and `isSubtypeChain` of `B`; `2` gives C3's
order over the bases `(R, X)` and over `(R,)`; `3` writes `R`'s MRO to `reset` from `c3` and back, and reads it
each time; `4` reads `R.__mro__`; `5` looks up an attribute of `R` (a gap); `6` writes `__hash__`
into `R` (a gap) and `7` writes `x`; `8` makes an instance of `R`, whose layout follows its old
MRO (a gap); `9` finishes a readying class `Q` with a `reset` MRO, which only a running write gives
(a model invariant); `10` tells whether the instances of `R` and of `B` have `object`'s layout by
their MROs alone (`plainMro?`), which a `reset` MRO never tells. -/
@[dyn_sem PyT.resetReads, expose]
public def resetReads (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let mk (name : String) (bases : Array Value) (mro : ClassMro Value) : PyM σ .writes true Value := do
      PyPure.allocObj (.builtin .type) (.cls
        { name, qualname := name, «module» := "m", bases, mro, ns := ← PyPure.allocDict,
          base := bases.getD 0 object, solidBase := object })
    let a ← mk "A" #[object] (.c3 #[object])
    let b ← mk "B" #[object] (.c3 #[object])
    let x ← mk "X" #[object] (.c3 #[object])
    let r ← mk "R" #[b] (.c3 #[a, object])
    if k == 3 then
      PyWrites.classSetMroState r (.reset #[b, object])
      let some m1 ← Proto.classData? r | return Value.ofString "not a class"
      PyWrites.classSetMroState r (.c3 #[b, object])
      let some m2 ← Proto.classData? r | return Value.ofString "not a class"
      return .tuple #[mroShown m1.mro, mroShown m2.mro]
    PyWrites.classSetMroState r (.reset #[b, object])
    PyWrites.classMarkWrite r (some r)
    if k == 0 then
      let some mro ← Proto.mroOf r | return Value.ofString "no MRO"
      return .tuple mro
    if k == 1 then
      let some raw ← Proto.mroRawOf r | return Value.ofString "no MRO"
      return .tuple #[.tuple raw, .bool (← Proto.isSubclass r b), .bool (← Proto.isSubclass r a),
        .bool (← Proto.isSubtypeChain r b)]
    if k == 2 then
      let order (bs : Array Value) : PyM σ .writes true Value := do
        match ← Builtins.c3Order bs with
        | .ok t => return .tuple t
        | .error _ => return Value.ofString "no C3 order"
      return .tuple #[← order #[r, x], ← order #[r]]
    if k == 4 then return ← Proto.builtinGetsetGet .type "__mro__" r
    if k == 5 then return ← Proto.getAttrRaw r "f"
    if k == 6 || k == 7 then
      Proto.typeSetAttr r (if k == 6 then "__hash__" else "x") (some .none)
      return Value.none
    if k == 10 then
      let plain (c : Value) : PyM σ .writes true Value := do
        return .bool (← (Prim.plainMro? c).lift (by decide)).isSome
      return .tuple #[← plain r, ← plain b]
    if k == 9 then
      let q ← mk "Q" #[object] .readying
      PyNew.classSetMroNew q (.reset #[object])
      return Value.none
    discard <| PyReads.allocInstance r .plain #[] #[]
    return Value.none
    : PyM σ .writes true Value)

/-- The readers of a class's stored `tp_base`, on classes whose stored base is one of their bases
but not the `bestBase` of them, so that a reader that computes the best base gives another
answer. `k = 0`: `isSubtypeChain` of a readying class `R(K)` and `A`, and of `R` and `B`, where
`K(A, B)` has the base `B` (`bestBase` gives `A`). `1`: the `tp_new` of `K2(A, I)`, where `I(int)`
and `K2` has the base `A` (`bestBase` gives `I`). `2`: the `staticbase` of `K3(A, I)`, which is
`K2` with a `__new__` of its own. `3`: the cycle check's walk from `K` for `B`, then for `A`. `4`:
the layout check's root from `K`. `5`: the layout check from `S2(B)` to `S1(A, B)`, two classes
with the same slots and the base `B` (`bestBase` gives `A` for `S1`). `6`: `K.__bases__ = (B,)`,
where only `B`'s instances don't take weak references, so the write's layout check from `K`'s
old base passes only for `B`. `7`: whether `noImplicitDescr` finds that `type.__new__` put no
`__dict__` into `K4(A, B)`, whose instances and `B`'s have a `__dict__` and `A`'s have none, and
which has the base `B` (`bestBase` gives `A`). -/
@[dyn_sem PyT.baseReads, expose]
public def baseReads (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let int := Value.builtin .int
    let mk (name : String) (bases : Array Value) (base : Value) (mro : ClassMro Value)
        (solidBase : Value := object) (slots : Array String := #[]) (weakrefs := some true)
        (instanceDict := true) : PyM σ .writes true Value := do
      PyPure.allocObj (.builtin .type) (.cls
        { name, qualname := name, «module» := "m", bases, base, mro, ns := ← PyPure.allocDict,
          solidBase, slots, weakrefs, instanceDict })
    let a ← mk "A" #[object] object (.c3 #[object])
    if k == 0 || k == 3 || k == 4 || k == 6 then
      let b ← mk "B" #[object] object (.c3 #[object]) (weakrefs := some (k != 6))
      let c ← mk "K" #[a, b] b (.c3 #[a, b, object])
      if k == 3 then
        return .tuple #[.bool (← Builtins.baseChainHas b Builtins.baseChainFuel c),
          .bool (← Builtins.baseChainHas a Builtins.baseChainFuel c)]
      if k == 4 then
        return Value.ofString (← Proto.classNameOf (← Builtins.layoutRoot Builtins.baseChainFuel c))
      if k == 6 then
        discard <| Builtins.typeSetBases c (.tuple #[.tuple #[b]]) (← PyPure.allocDict)
        let some cd ← Proto.classData? c | return Value.ofString "not a class"
        return Value.ofString (← Proto.classNameOf cd.base)
      let r ← mk "R" #[c] c .readying
      return .tuple #[.bool (← Proto.isSubtypeChain r a), .bool (← Proto.isSubtypeChain r b)]
    if k == 5 then
      let b ← mk "B" #[object] object (.c3 #[object])
      let s1 ← mk "S1" #[a, b] b (.c3 #[a, b, object]) (slots := #["x"])
      let s2 ← mk "S2" #[b] b (.c3 #[b, object]) (slots := #["x"])
      Builtins.checkLayoutCompatible s2 s1
      return Value.ofString "compatible"
    if k == 7 then
      let a0 ← mk "A" #[object] object (.c3 #[object]) (instanceDict := false)
      let b ← mk "B" #[object] object (.c3 #[object])
      let c ← mk "K4" #[a0, b] b (.c3 #[a0, b, object])
      return .bool (← Proto.noImplicitDescr "__dict__" c)
    let i ← mk "I" #[int] int (.c3 #[int, object]) int
    let c ← mk (if k == 1 then "K2" else "K3") #[a, i] a (.c3 #[a, i, int, object]) int
    if k == 1 then
      return match ← Proto.tpNewOf Proto.tpNewFuel c with
        | .builtin t => Value.ofString t.info.name
        | .slot _ => Value.ofString "slot_tp_new"
    let some cd ← Proto.classData? c | return Value.ofString "not a class"
    PyWrites.dictSet cd.ns (Value.ofString "__new__") Value.none none fun _ => pure false
    let (s, t) ← Proto.staticBaseOf Proto.tpNewFuel c
    return .tuple #[Value.ofString (← Proto.classNameOf s), Value.ofString t.info.name]
    : PyM σ .writes true Value)

/-- A class object `name` with the metaclass `mcls`, the bases `bases`, the first of them as its
`tp_base`, and the MRO `mro`, whose layout facts the model knows. -/
public def walkClass (name : String) (bases : Array Value) (mro : ClassMro Value)
    (mcls : Value := .builtin .type) : PyM σ .writes true Value := do
  PyPure.allocObj mcls (.cls
    { name, qualname := name, «module» := "m", bases, base := bases.getD 0 (.builtin .object), mro,
      ns := ← PyPure.allocDict, solidBase := .builtin .object, weakrefs := some true })

/-- The caps of the walks over the subclasses of `C(A)`, which has one subclass `K(C)`. `k = 0` to
`3`: the walk of a write to `C.__bases__`, from `C`, which the write holds, giving its number of
visits. `0`: from `subclassVisitFuel - 1` visits, so that only the cap on the visits can stop it,
at `K`; `1`: from the depth 1, so that only the cap on the depth can stop it, at `K`; `2` and `3`:
from one visit fewer, or one level more, so that neither cap stops it. `4` to `7`: `resetBelow`
of `[K, K]`, where `K` has one subclass `L(K)`, giving whether it finds a recomputed MRO. `4`: with
no recomputed MRO; `5`: where `L`'s MRO is a recomputed one; `6`: in 2 steps, which stop it; `7`:
in 3 steps, which are enough only because it looks at `K` once. `8` and `9`: a write to `C.x`, and
one to `C.__hash__`, where `C`'s list of subclasses also holds a dict, which no run puts there: only
the write to a special name reads the list, and it stops at the dict. `10` to `12`: the check that
the type slots follow from the class dicts (`checkSlotsFromDicts`) of the MRO `[K, X, object]`,
where `X` is a class whose layout the model doesn't know (no `weakrefs` flag), the `int` `1`, or a
dict. -/
@[dyn_sem PyT.walkCaps, expose]
public def walkCaps (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let a ← walkClass "A" #[object] (.c3 #[object])
    let c ← walkClass "C" #[a] (.c3 #[a, object])
    let s ← walkClass "K" #[c] (.c3 #[c, a, object])
    PyWrites.classRelink s #[] #[c]
    let fuel := Proto.subclassVisitFuel
    if k ≥ 10 then
      let x ← if k == 10 then
          PyPure.allocObj (.builtin .type) (.cls
            { name := "X", qualname := "X", «module» := "m", bases := #[object], base := object,
              mro := .c3 #[object], ns := ← PyPure.allocDict, solidBase := object })
        else if k == 11 then pure (.int 1) else PyPure.allocDict
      Builtins.checkSlotsFromDicts #[s, x, object]
      return .bool true
    if k ≥ 8 then
      PyWrites.classRelink (← PyPure.allocDict) #[] #[c]
      Proto.typeSetAttr c (if k == 8 then "x" else "__hash__") (some (.int 1))
      return .bool true
    if k ≥ 4 then
      let l ← walkClass "L" #[s] (.c3 #[s, c, a, object])
      PyWrites.classRelink l #[] #[s]
      if k == 5 then PyWrites.classSetMroState l (.reset #[s, c, a, object])
      let steps := if k == 6 then 2 else if k == 7 then 3 else fuel
      return .bool (← Proto.resetBelow #[s, s] steps)
    PyWrites.classMarkWrite c (some c)
    let wr : Builtins.BasesWrite Value :=
      { root := c, oldBases := #[a], oldBase := a, based := #[], cuts := #[] }
    let (depth, visits) := match k with
      | 0 => (Proto.tpNewFuel + 1, fuel - 1)
      | 1 => (1, 0)
      | 2 => (Proto.tpNewFuel + 1, fuel - 2)
      | _ => (2, 0)
    let w ← Builtins.visitSubclasses wr depth c {} { held := #[c], visits }
    return .int w.visits
    : PyM σ .writes true Value)

/-- The oracle's choice at a subclass whose recomputation a program can observe, which CPython
reaches only if the collector hasn't removed it: answer `0` visits it, and `1` skips it and the
classes under it. `k = 0`: `D.__bases__ = (B, A)`, where `D(A, B)` has the subclass `E(C, D)`,
with `C(A, B)`, and `E` has the subclass `F(E)`; C3 has no order for `E`'s bases after the write.
It gives the names of the MROs of `D`, `E` and `F` after the write. `1`: `C.__bases__ = (Y,)`,
where `C(A)` has the subclass `X(C)`, whose metaclass has its own `mro`, and `Y(Y1)`, `Y1(Y2)`.
It gives the names of `X`'s MRO after the write, and whether `Y2` is on the chain of `tp_base`s
of a class `R(X)` whose `mro()` hasn't returned: the chain `R`, `X`, `C`, `Y`, `Y1`, `Y2` is
longer than `X`'s MRO, which the write skipped. `2`: as `1`, then `acceptMro` of a result for `R`
that reorders `X`'s MRO, whose class `C` has the base `Y` outside it. -/
@[dyn_sem PyT.walkChoice, expose]
public def walkChoice (k : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let names (k : Value) : PyM σ .writes true Value := do
      let some mro ← Proto.mroOf k | return Value.ofString "no MRO"
      return .tuple (← mro.mapM fun x => return Value.ofString (← Proto.classNameOf x))
    let a ← walkClass "A" #[object] (.c3 #[object])
    if k == 1 || k == 2 then
      let type := Value.builtin .type
      let mns ← PyPure.allocDict
      PyWrites.dictSet mns (Value.ofString "mro") Value.none none fun _ => pure false
      let m ← PyPure.allocObj type (.cls
        { name := "M", qualname := "M", «module» := "m", bases := #[type], base := type,
          mro := .c3 #[type, object], ns := mns, solidBase := type, weakrefs := some true })
      let y2 ← walkClass "Y2" #[object] (.c3 #[object])
      let y1 ← walkClass "Y1" #[y2] (.c3 #[y2, object])
      let y ← walkClass "Y" #[y1] (.c3 #[y1, y2, object])
      let c ← walkClass "C" #[a] (.c3 #[a, object])
      let x ← walkClass "X" #[c] (.c3 #[c, a, object]) m
      for (k, bs) in [(c, #[a]), (x, #[c])] do
        PyWrites.classRelink k #[] bs
      discard <| Builtins.typeSetBases c (.tuple #[.tuple #[y]]) (← PyPure.allocDict)
      let r ← walkClass "R" #[x] .readying m
      if k == 2 then
        discard <| Builtins.acceptMro r #[r, x, c, object, a] #[x, c, a, object]
        return Value.none
      return .tuple #[← names x, .bool (← Proto.isSubtypeChain r y2)]
    let b ← walkClass "B" #[object] (.c3 #[object])
    let c ← walkClass "C" #[a, b] (.c3 #[a, b, object])
    let d ← walkClass "D" #[a, b] (.c3 #[a, b, object])
    let e ← walkClass "E" #[c, d] (.c3 #[c, d, a, b, object])
    let f ← walkClass "F" #[e] (.c3 #[e, c, d, a, b, object])
    for (k, bs) in [(c, #[a, b]), (d, #[a, b]), (e, #[c, d]), (f, #[e])] do
      PyWrites.classRelink k #[] bs
    discard <| Builtins.typeSetBases d (.tuple #[.tuple #[b, a]]) (← PyPure.allocDict)
    return .tuple #[← names d, ← names e, ← names f]
    : PyM σ .writes true Value)

/-- A signature for the binder's tests. -/
public def sigOf (name qualname : String) (style : Builtins.BindStyle) (posonly minpos maxpos : Nat)
    (kwnames : Array String := #[]) : Builtins.BuiltinSig :=
  { name, qualname, style, posonly, minpos, maxpos, kwnames }

/-- The signature of `sum`, with the message style of Argument Clinic with keywords. -/
public def sumSig : Builtins.BuiltinSig := sigOf "sum" "sum" .keywords 1 1 2 #["start"]

/-- The binder's case `i`: a built-in's signature, positional arguments and keywords, as in
CPython 3.12's calls `[].append()`, `[].append(x=1)`, `"a".upper(1)`, `[].pop(1, 2)`,
`divmod(1)`, `getattr(1)`, `sum()`, `sum(1, 2, 3)`, `sum([], x=1)`, `"a".split(" ", sep=" ")`,
`round()`, `[].sort(1)`, `"a".splitlines(1, 2)`, `(1).__add__()`, `(1).__add__(x=1)`,
`sum(a=1, b=2, c=3)` and `sum([1], start=5)`. -/
public def bindArgsOf (i : Int) : Builtins.BuiltinSig × Array Value × Array (String × Value) :=
  let one := Value.int 1
  let append := sigOf "append" "list.append" .methO 0 0 0
  let add := sigOf "__add__" "int.__add__" .wrapper 0 0 1
  match i with
  | 0 => (append, #[], #[])
  | 1 => (append, #[], #[("x", one)])
  | 2 => (sigOf "upper" "str.upper" .noArgs 0 0 0, #[one], #[])
  | 3 => (sigOf "pop" "list.pop" .posOnly 1 0 1, #[one, one], #[])
  | 4 => (sigOf "divmod" "divmod" .posOnly 2 2 2, #[one], #[])
  | 5 => (sigOf "getattr" "getattr" .posOnly 3 2 3, #[one], #[])
  | 6 => (sumSig, #[], #[])
  | 7 => (sumSig, #[one, one, one], #[])
  | 8 => (sumSig, #[one], #[("x", one)])
  | 9 => (sigOf "split" "str.split" .keywords 0 0 2 #["sep", "maxsplit"], #[.ofString " "],
      #[("sep", .ofString " ")])
  | 10 => (sigOf "round" "round" .keywords 0 1 2 #["number", "ndigits"], #[], #[])
  | 11 => (sigOf "sort" "list.sort" .keywords 0 0 0 #["key", "reverse"], #[one], #[])
  | 12 => (sigOf "splitlines" "str.splitlines" .keywords 0 0 1 #["keepends"], #[one, one], #[])
  | 13 => (add, #[], #[])
  | 14 => (add, #[], #[("x", one)])
  | 15 => (sumSig, #[], #[("a", one), ("b", one), ("c", one)])
  | _ => (sumSig, #[.tuple #[one]], #[("start", .int 5)])

/-- The binder on case `i` of `bindArgsOf`: the bound parameters (`'unset'` for one not given)
and the collected positional arguments, or the binder's `TypeError`. -/
@[dyn_sem PyT.bindCase, expose] public def bindCase (i : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let (sig, xs, kws) := bindArgsOf i
    let kw ← PyPure.allocDict
    for (k, v) in kws do PyNew.dictSetNew kw (Value.ofString k) v none fun _ => pure false
    let b ← Builtins.bindBuiltinArgs sig (Value.tuple xs) kw
    pure (Value.tuple #[.tuple (b.params.map (·.getD (.ofString "unset"))), .tuple b.rest])
    : PyM σ .reads false Value)

/-- The operators on `x = I(5)` for a class `I(int)` with no dunders of its own, which run
`int`'s slots on its built-in part: `x + 1`, `1 + x`, `x == 5`, `hash(x)`, `-x`, `bool(x)`, and
`t[x]` for a tuple `t` of six elements, as CPython gives them. -/
@[dyn_sem PyT.subclassOps, expose] public def subclassOps (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let int := Value.builtin .int
    let object := Value.builtin .object
    let i ← PyPure.allocObj (.builtin .type) (.cls
      { name := "I", qualname := "I", «module» := "m", bases := #[int], mro := .c3 #[int, object],
        ns := ← PyPure.allocDict, base := int, solidBase := int })
    let x ← PyReads.allocInstance i (.int 5) #[] #[]
    let one := Value.int 1
    let t := Value.tuple ((List.range 6).toArray.map (Value.int ∘ Int.ofNat))
    pure (Value.tuple #[← Proto.binaryOp .add x one, ← Proto.binaryOp .add one x,
      .bool (← Proto.richCompare .eq x (.int 5)), ← PyPure.hashValue (← Proto.hash x),
      ← Proto.unaryOp .neg x, .bool (← Proto.truthy x), ← Proto.getItem t x])
    : PyM σ .calls false Value)

/-- A class `name(base)` with no dunders of its own. -/
public def subclassOf (name : String) (base : Builtin) : PyM σ .writes false Value := do
  PyPure.allocObj (.builtin .type) (.cls
    { name, qualname := name, «module» := "m", bases := #[.builtin base],
      mro := .c3 #[.builtin base, .builtin .object], ns := ← PyPure.allocDict,
      base := .builtin base, solidBase := .builtin base.info.solidBase })

/-- A class `T(tuple)` whose namespace binds `name` to `list`'s slot wrapper, and an instance of
it holding `(1,)`. -/
public def foreignSlot (name : String) : PyM σ .writes false Value := do
  let c ← subclassOf "T" .tuple
  let some cd ← Proto.classData? c | PyM.gap "not a class"
  PyWrites.dictSet cd.ns (.ofString name) (.descr .list name .slotWrapper) none fun _ => pure false
  PyReads.allocInstance c (.tuple #[.int 1]) #[] #[]

/-- `iter(T((1,)))` where `T.__iter__ = list.__iter__`: the fast path doesn't apply, and the
dispatch checks the slot wrapper's type. -/
@[dyn_sem PyT.foreignIter, expose] public def foreignIter (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do Proto.getIter (← foreignSlot "__iter__") : PyM σ .writes false Value)

/-- `BaseExceptionGroup("m", T((1,)))` where `T.__len__` is another type's: CPython's
`PySequence_Tuple` would call it for a length hint. -/
@[dyn_sem PyT.groupLenHint, expose] public def groupLenHint (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let c ← subclassOf "T" .tuple
    let some cd ← Proto.classData? c | PyM.gap "not a class"
    PyWrites.dictSet cd.ns (.ofString "__len__") (.descr .str "__len__" .slotWrapper) none fun _ => pure false
    let inst ← PyReads.allocInstance c (.tuple #[.int 1]) #[] #[]
    Proto.callN 5 (.builtin .BaseExceptionGroup) (.tuple #[.ofString "m", inst]) (← PyPure.allocDict)
    : PyM σ .writes false Value)

/-- `len(T((1,)))` where `T.__len__ = list.__len__`, as `foreignIter`. -/
@[dyn_sem PyT.foreignLen, expose] public def foreignLen (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    pure (Value.int (← Proto.pyLen (← foreignSlot "__len__"))) : PyM σ .writes false Value)

/-- The type of `iter(S("ab"))` for a class `S(str)`: `str_iterator`, as CPython makes for an
ASCII instance of a subclass of `str`. -/
@[dyn_sem PyT.strSubIter, expose] public def strSubIter (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let v ← PyReads.allocInstance (← subclassOf "S" .str) (.str (.ofString "ab")) #[] #[]
    let some it ← Proto.builtinIter? v | PyM.gap "no iterator"
    PyReads.classOf it : PyM σ .writes false Value)

/-- A list of the ints `xs`. -/
public def intList (xs : List Int) : PyM σ .writes true Value :=
  PyPure.allocList (xs.toArray.map Value.int)

/-- The walk bounds of iterators made directly: a `zip` over list iterators with 3 and 2 items
left, an empty `zip`, a `zip` of that `zip`, a `zip` over a value that is no built-in iterator, an
`enumerate`, a `reversed` and a `list_reverseiterator` at index 2, a `reversed` at index -1, a
dict reverse iterator over 2 entries; and a nest of `zip`s with a budget of one visit and with a
depth of one. -/
@[dyn_sem PyT.iterBounds, expose] public def iterBounds (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let l3 ← intList [1, 2, 3]
    let l2 ← intList [1, 2]
    let i3 ← Proto.newIter .list_iterator (.seq .list_iterator l3 0)
    let i2 ← Proto.newIter .list_iterator (.seq .list_iterator l2 0)
    let z ← Proto.newIter .zip (.zip #[i3, i2] false)
    let ze ← Proto.newIter .zip (.zip #[] false)
    let zz ← Proto.newIter .zip (.zip #[z] false)
    let zu ← Proto.newIter .zip (.zip #[i3, .none] false)
    let e ← Proto.newIter .enumerate (.enumerate i3 0)
    let r ← Proto.newIter .reversed (.reversed .reversed l3 2)
    let lr ← Proto.newIter .list_reverseiterator (.reversed .list_reverseiterator l3 2)
    let rm ← Proto.newIter .reversed (.reversed .reversed l3 (-1))
    let d ← PyPure.allocDict
    PyWrites.dictSet d (.int 1) (.int 1) none fun _ => pure false
    PyWrites.dictSet d (.int 2) (.int 2) none fun _ => pure false
    let dr ← Proto.newIter .dict_reversekeyiterator (.dictReversed .dict_reversekeyiterator d 1 2 0 2)
    let bounds ← [z, ze, zz, zu, e, r, lr, rm, dr].mapM fun it => Proto.walkBound it
    let small ← (Proto.walkBoundIn 64 1 zz : PyM σ .writes true _)
    let shallow ← (Proto.walkBoundIn 1 64 zz : PyM σ .writes true _)
    pure (.tuple ((bounds ++ [small.1, shallow.1]).toArray.map fun n => Value.int (Int.ofNat n))) :
    PyM σ .writes true Value)

/-- The next item of an iterator of the state `st` and the type `kind`, made directly: the call of
its type's `__next__`. -/
public def nextOf (kind : Builtin) (st : Value → IterState) : PyM σ .writes true Value := do
  let it ← Proto.newIter kind (st (← intList [1, 2, 3]))
  match ← Proto.iterStep it with
  | some v => pure v
  | none => pure (.ofString "end")

@[dyn_sem PyT.zipNext, expose] public def zipNext (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let it ← Proto.getIter (m := PyM σ .writes true) (← intList [1, 2, 3])
    nextOf .zip fun _ => .zip #[it] false)

@[dyn_sem PyT.enumNext, expose] public def enumNext (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let it ← Proto.getIter (m := PyM σ .writes true) (← intList [1, 2, 3])
    nextOf .enumerate fun _ => .enumerate it 0)

@[dyn_sem PyT.revNext, expose] public def revNext (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (nextOf .reversed fun l => .reversed .reversed l 2)

@[dyn_sem PyT.listRevNext, expose] public def listRevNext (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (nextOf .list_reverseiterator fun l => .reversed .list_reverseiterator l 2)

@[dyn_sem PyT.dictRevNext, expose] public def dictRevNext (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (do
    let d ← PyPure.allocDict
    nextOf .dict_reversekeyiterator fun _ => .dictReversed .dict_reversekeyiterator d (-1) 0 0 0)

/-- A slice assignment `l[-1:] = [7]` on `[1, 2, 3]`, given the stale elements `[1]`, as when the
list changed while its items were read: the slice is fitted to the list as it is, and the rule
returns the list's elements after the write. -/
@[dyn_sem PyT.staleSlice, expose] public def staleSlice (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let l ← intList [1, 2, 3]
    let key := PyPure.imm (m := PyM σ .writes true) (.slice (.int (-1)) .none .none)
    Proto.listSetItem l #[(.int 1)] key (← intList [7])
    let some xs ← Proto.listOf? l | pure .none
    pure (.tuple xs))

/-- `machinesStart` with no fuel left. -/
@[dyn_sem PyT.startZero, expose] public def startZero (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    discard <| machinesStart 0 .none (.tuple #[]) (← PyPure.allocDict)
    pure .none)

/-- An instance of a subclass of `str` where CPython asks for a `str` and accepts the instance, for
a class `S(str)` and `q = S("C")`: `type("C", (), ns)` with `q` as the `__qualname__` in `ns`
(`0`), with an instance of a class `M(Quitter, str)` instead, whose MRO starts with another
built-in type (`1`), with `q` as the name (`3`), as an item of `__slots__` (`4`) or as the
`__module__` (`5`); `object.__setattr__` (`6`), `object.__delattr__` (`7`) and
`object.__getattribute__` (`8`) with `q` as the name; the `repr` of a class whose `__module__` is
`q` (`9`); and a keyword `q` of a built-in's call (`10`). The other side of the check: an
instance of a class `B(bytes)` as the `__qualname__` (`2`), which CPython rejects. -/
@[dyn_sem PyT.strSubArg, expose] public def strSubArg (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let q ← PyReads.allocInstance (← subclassOf "S" .str) (.str (.ofString "C")) #[] #[]
    let arg ← match k with
      | 1 => do
        let mixin ← PyPure.allocObj (.builtin .type) (.cls
          { name := "M", qualname := "M", «module» := "m",
            bases := #[.builtin .«_sitebuiltins.Quitter», .builtin .str],
            mro := .c3 #[.builtin .«_sitebuiltins.Quitter», .builtin .str, .builtin .object],
            ns := ← PyPure.allocDict, base := .builtin .str, solidBase := .builtin .str })
        PyReads.allocInstance mixin (.str (.ofString "C")) #[] #[]
      | 2 => PyReads.allocInstance (← subclassOf "B" .bytes) (.bytes #[67]) #[] #[]
      | _ => pure q
    let ns ← PyPure.allocDict
    let setNs (n : String) (v : Value) : PyM σ .writes false Unit :=
      PyWrites.dictSet ns (.ofString n) v none fun _ => pure false
    let newClass (name : Value) : PyM σ .writes false Value := do
      Builtins.typeNew (.builtin .type) (.tuple #[.builtin .type, name, .tuple #[], ns])
        (← PyPure.allocDict)
    match k with
    | 0 | 1 | 2 => setNs "__module__" (.ofString "m"); setNs "__qualname__" arg; newClass (.ofString "C")
    | 3 => setNs "__module__" (.ofString "m"); newClass q
    | 4 => setNs "__module__" (.ofString "m"); setNs "__slots__" (.tuple #[q]); newClass (.ofString "C")
    | 5 => setNs "__module__" q; newClass (.ofString "C")
    | 6 => Builtins.objectSetattr q (.tuple #[q, .int 1]) (← PyPure.allocDict)
    | 7 => Builtins.objectDelattr q (.tuple #[q]) (← PyPure.allocDict)
    | 8 => Builtins.objectGetattribute q (.tuple #[q]) (← PyPure.allocDict)
    | 9 => do
      setNs "__module__" q
      let c ← PyPure.allocObj (.builtin .type) (.cls
        { name := "C", qualname := "C", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
      pure (Value.ofString (← Proto.typeRepr c))
    | _ => do
      let kw ← PyPure.allocDict
      PyWrites.dictSet kw q (.int 1) (some (.exact 7)) fun _ => pure false
      pure (Value.int (← Builtins.kwPairs kw).size)
    : PyM σ .writes false Value)

/-- A value for a function of the tests to give: an instance of a class `I(int)` that holds `9`
(`0`), an instance of a class `E(str)` that holds `""` (`1`), the `str` `"x"` (`2`), or an instance
of a class `F(float)` that holds `1.5` (`3`). -/
@[dyn_sem PyT.mkSubInst, expose] public def mkSubInst (j : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    match j with
    | 0 => PyReads.allocInstance (← subclassOf "I" .int) (.int 9) #[] #[]
    | 1 => PyReads.allocInstance (← subclassOf "E" .str) (.str (.ofString "")) #[] #[]
    | 2 => pure (Value.ofString "x")
    | _ => PyReads.allocInstance (← subclassOf "F" .float) (.float 0x3FF8000000000000) #[] #[]
    : PyM σ .writes false Value)

/-- A new `TypeError("t")` (`0`) or `ValueError("v")` (`1`), not raised. -/
@[dyn_sem PyT.mkExc, expose] public def mkExc (j : Int) (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    tryCatch (Proto.raiseBuiltin (if j == 0 then "TypeError" else "ValueError") (if j == 0 then "t" else "v"))
      pure
    : PyM σ .writes false Value)

/-- Instances of subclasses of built-in types where CPython accepts them, with `f` a function of
no arguments that gives `pt.mkSubInst`'s value and `g` one that raises `pt.mkExc`'s exception:
`hash(o)` for an `o` whose class's `__hash__` is `f`, with `f` giving an instance of a class
`I(int)` holding `9` (`0`, CPython's `9`), the `str` `"x"` (`8`) or an instance of a class
`F(float)` (`9`), both CPython's `TypeError`; `S({5}) in {frozenset({5})}` for a class `S(set)` (`1`,
CPython's `True`, through its frozenset copy), the same with `S.__hash__ = f` (`2`, CPython's
`False`, since the hash `9` finds nothing), with an `S.__hash__` that raises `ValueError` (`6`,
which CPython lets out), and `S({5}) in {9, frozenset({5})}` with `S.__hash__ = f` and an
`S.__eq__` that raises `TypeError`, which the comparison with `9` reaches (`7`, CPython's `True`,
through the copy); for a class `T(str)` and `x = T("abc")`, `format(x, "s")` (`3`) and `x % ()`
(`4`), each of which CPython gives as `x` itself; and `format(i, "")` for an instance `i` of a class
`J(int)` whose `__str__` is `f`, giving an instance of a class `E(str)` holding `""` (`5`,
CPython's exact `''`). -/
@[dyn_sem PyT.subclassCases, expose] public def subclassCases (f g : Value) (k : Int)
    (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    match k with
    | 0 | 8 | 9 => do
      let ns ← PyPure.allocDict
      PyWrites.dictSet ns (.ofString "__hash__") f none fun _ => pure false
      let c ← PyPure.allocObj (.builtin .type) (.cls
        { name := "C", qualname := "C", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
      let o ← PyReads.allocInstance c .plain #[] #[]
      match ← Proto.hash o with
      | .exact h => pure (Value.int h)
      | _ => pure (Value.ofString "not an exact hash")
    | 1 | 2 | 6 | 7 => do
      let ns ← PyPure.allocDict
      if k == 2 || k == 7 then PyWrites.dictSet ns (.ofString "__hash__") f none fun _ => pure false
      if k == 6 then PyWrites.dictSet ns (.ofString "__hash__") g none fun _ => pure false
      if k == 7 then PyWrites.dictSet ns (.ofString "__eq__") g none fun _ => pure false
      let c ← PyPure.allocObj (.builtin .type) (.cls
        { name := "S", qualname := "S", «module» := "m", bases := #[.builtin .set],
          mro := .c3 #[.builtin .set, .builtin .object], ns, base := .builtin .set, solidBase := .builtin .set })
      let x ← PyReads.allocInstance c .set #[] #[]
      PyWrites.setAdd x (Value.int 5) none fun _ => pure false
      let fz ← PyPure.allocSet true false
      PyNew.setAddNew fz (Value.int 5) none fun _ => pure false
      PyNew.setFreezeNew fz
      let t ← PyPure.allocSet false false
      if k == 7 then PyNew.setAddNew t (Value.int 9) none fun _ => pure false
      PyNew.setAddNew t fz (some (← Proto.hash fz)) fun _ => pure false
      pure (Value.bool (← Proto.containsCore x t))
    | 5 => do
      let ns ← PyPure.allocDict
      PyWrites.dictSet ns (.ofString "__str__") f none fun _ => pure false
      let c ← PyPure.allocObj (.builtin .type) (.cls
        { name := "J", qualname := "J", «module» := "m", bases := #[.builtin .int],
          mro := .c3 #[.builtin .int, .builtin .object], ns, base := .builtin .int, solidBase := .builtin .int })
      Proto.formatOf (← PyReads.allocInstance c (.int 9) #[] #[]) (.ofString "")
    | _ => do
      let x ← PyReads.allocInstance (← subclassOf "T" .str) (.str (.ofString "abc")) #[] #[]
      let r ← if k == 3 then Proto.formatOf x (.ofString "s")
        else Builtins.strModBody "__mod__" false x (.tuple #[.tuple #[]]) (← PyPure.allocDict)
      pure (Value.tuple #[r, Value.bool (r == x)])
    : PyM σ .writes false Value)

/-- `__build_class__(f, name)` for a class body `f`, with an instance of a class `S(str)` as the
name (`0`), which CPython accepts, and with `3` (`1`), which it rejects. -/
@[dyn_sem PyT.buildClassName, expose] public def buildClassName (f : Value) (k : Int)
    (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let name ← if k == 0 then
        PyReads.allocInstance (← subclassOf "S" .str) (.str (.ofString "C")) #[] #[]
      else pure (Value.int 3)
    Builtins.buildClass .none (.tuple #[f, name]) (← PyPure.allocDict)
    : PyM σ .writes false Value)

/-- `m + [3]` for an instance `m` of a class `M(list)` that holds `[1]` and defines `__radd__`
(`0`), `__mul__` (`1`) or `__iadd__` (`2`), and `m * [3]` with `__mul__ = list.__add__` (`3`).
`__radd__` makes CPython's number slot call the list's `+`, which the model doesn't follow, so `0`
stops with a gap, and so does `2`, a conservative gap, since `__iadd__` is a separate in-place
slot; `__mul__` is of the other family, so `1` gives the list's own concatenation, equal to
`[1, 3]`; and `3`, the list's `+` slot found as `__mul__`, which CPython calls, stops with a gap. -/
@[dyn_sem PyT.seqSlotSub, expose] public def seqSlotSub (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let d := if k == 0 then "__radd__" else if k == 2 then "__iadd__" else "__mul__"
    let v := if k == 3 then Value.descr .list "__add__" .slotWrapper else .builtin .len
    PyWrites.dictSet ns (.ofString d) v none fun _ => pure false
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "M", qualname := "M", «module» := "m", bases := #[.builtin .list],
        mro := .c3 #[.builtin .list, .builtin .object], ns, base := .builtin .list, solidBase := .builtin .list })
    let x ← PyReads.allocInstance c (.list #[.int 1]) #[] #[]
    let r ← Proto.binaryOp (if k == 3 then .mul else .add) x (← PyPure.allocList #[.int 3])
    pure (Value.bool (← Proto.richCompare .eq r (← PyPure.allocList #[.int 1, .int 3])))
    : PyM σ .writes false Value)

/-- A subclass of a sequence whose own `__add__`, `__mul__` or `__rmul__` gives `NotImplemented`
(`object.__eq__` here), which clears the sequence's concatenation or repetition in CPython:
`T((1,)) + U()` for a plain `U` (`0`), `L([1]) + [2]` (`1`), `M([1]) * 2` (`2`), `TM((1,)) * 2`
(`3`), `x *= 2` for `x = TM((1,))` (`4`), `2 * TR((1,))` with `TR.__rmul__` (`5`), `x *= TR((1,))`
for `x = 2` (`8`) and `S("a") + "b"` for an `S(str)` (`9`), each CPython's `TypeError`; also
`P((1,)) + (2,)` for a `P(tuple)` with no dunders of its own (`6`), CPython's `(1, 2)`; and
`I((1,)) * [5]` for an `I(tuple)` whose `__index__` is `tuple.__len__` (`7`), CPython's
`TypeError`, since only the left operand's repetition runs; and, past the operator's dunders,
the sequence fallback of `LT([1]) + [2]` for an `LT(list)` whose `__add__` is `tuple.__add__`
(`10`) and of `TL((1,)) * 2` for a `TL(tuple)` whose `__rmul__` is `list.__rmul__` (`11`), each
CPython's `TypeError`, since another sequence type's slot clears the slot too. -/
@[dyn_sem PyT.seqSlotCleared, expose] public def seqSlotCleared (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let (name, base, d) : String × Builtin × String := match k with
      | 0 => ("T", .tuple, "__add__") | 1 => ("L", .list, "__add__") | 2 => ("M", .list, "__mul__")
      | 3 | 4 => ("TM", .tuple, "__mul__") | 5 | 8 => ("TR", .tuple, "__rmul__")
      | 7 => ("I", .tuple, "__index__") | 9 => ("S", .str, "__add__")
      | 10 => ("LT", .list, "__add__") | 11 => ("TL", .tuple, "__rmul__") | _ => ("P", .tuple, "")
    if d == "__index__" then
      PyWrites.dictSet ns (.ofString d) (Value.descr .tuple "__len__" .slotWrapper) none fun _ => pure false
    else if k == 10 then
      PyWrites.dictSet ns (.ofString d) (Value.descr .tuple "__add__" .slotWrapper) none fun _ => pure false
    else if k == 11 then
      PyWrites.dictSet ns (.ofString d) (Value.descr .list "__rmul__" .slotWrapper) none fun _ => pure false
    else if d != "" then
      PyWrites.dictSet ns (.ofString d) (Value.descr .object "__eq__" .slotWrapper) none fun _ => pure false
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name, qualname := name, «module» := "m", bases := #[.builtin base],
        mro := .c3 #[.builtin base, .builtin .object], ns, base := .builtin base, solidBase := .builtin base })
    let part : BuiltinPart Value := match base with
      | .list => .list #[.int 1] | .str => .str (.ofString "a") | _ => .tuple #[.int 1]
    let x ← PyReads.allocInstance c part #[] #[]
    match k with
    | 0 => do
      let u ← PyReads.allocInstance (← subclassOf "U" .object) .plain #[] #[]
      Proto.binaryOp .add x u
    | 1 => Proto.binaryOp .add x (← PyPure.allocList #[.int 2])
    | 2 | 3 => Proto.binaryOp .mul x (.int 2)
    | 4 => Proto.inplaceOp .mul x (.int 2)
    | 5 => Proto.binaryOp .mul (.int 2) x
    | 7 => Proto.binaryOp .mul x (← PyPure.allocList #[.int 5])
    | 8 => Proto.inplaceOp .mul (.int 2) x
    | 9 => Proto.binaryOp .add x (.ofString "b")
    | 10 => Proto.binaryTail "+" .add x (← PyPure.allocList #[.int 2])
    | 11 => Proto.binaryTail "*" .mul x (.int 2)
    | _ => Proto.binaryOp .add x (.tuple #[.int 2])
    : PyM σ .writes false Value)

/-- `in` with an instance of a class `S(str)` and `repr` of an instance of a subclass of `set`:
`S("a") in "ab"` (`0`), `S("ab") in S("ab")` (`1`) and `S("z") in "ab"` (`2`), CPython's `True`,
`True` and `False`; `repr(Q({1}))` for a `Q(set)` that defines `__iter__` (`3`) or `__len__`
(`4`), which CPython's `set_repr` runs through `PySequence_List`, so the model stops with a gap;
`repr(P({1}))` for a `P(set)` with neither (`5`), CPython's `P({1})`; `repr(Q())` for a `Q(set)`
that defines `__iter__` (`6`), CPython's `Q()`, since an empty set lists nothing; `repr(Q({1}))`
for a `Q(M, set)` whose user base `M` defines `__iter__` (`7`), a gap; and `I(1) in "ab"` for a
class `I(int)` (`8`), CPython's `TypeError`. -/
@[dyn_sem PyT.strSetSubOps, expose] public def strSetSubOps (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let sc ← subclassOf "S" .str
    let mk (t : String) : PyM σ .writes false Value :=
      PyReads.allocInstance sc (.str (.ofString t)) #[] #[]
    match k with
    | 0 => pure (Value.bool (← Proto.contains (← mk "a") (.ofString "ab")))
    | 1 => pure (Value.bool (← Proto.contains (← mk "ab") (← mk "ab")))
    | 2 => pure (Value.bool (← Proto.contains (← mk "z") (.ofString "ab")))
    | 8 => do
      let i ← PyReads.allocInstance (← subclassOf "I" .int) (.int 1) #[] #[]
      pure (Value.bool (← Proto.contains i (.ofString "ab")))
    | _ => do
      let ns ← PyPure.allocDict
      if k == 3 || k == 6 then
        PyWrites.dictSet ns (.ofString "__iter__") (.builtin .len) none fun _ => pure false
      if k == 4 then PyWrites.dictSet ns (.ofString "__len__") (.builtin .len) none fun _ => pure false
      let name := if k == 5 then "P" else "Q"
      let c ← if k == 7 then do
          let mns ← PyPure.allocDict
          PyWrites.dictSet mns (.ofString "__iter__") (.builtin .len) none fun _ => pure false
          let mc ← PyPure.allocObj (.builtin .type) (.cls
            { name := "M", qualname := "M", «module» := "m", bases := #[.builtin .object],
              mro := .c3 #[.builtin .object], ns := mns, base := .builtin .object, solidBase := .builtin .object })
          PyPure.allocObj (.builtin .type) (.cls
            { name, qualname := name, «module» := "m", bases := #[mc, .builtin .set],
              mro := .c3 #[mc, .builtin .set, .builtin .object], ns, base := .builtin .set,
              solidBase := .builtin .set })
        else PyPure.allocObj (.builtin .type) (.cls
          { name, qualname := name, «module» := "m", bases := #[.builtin .set],
            mro := .c3 #[.builtin .set, .builtin .object], ns, base := .builtin .set, solidBase := .builtin .set })
      let x ← PyReads.allocInstance c .set #[] #[]
      if k != 6 then PyWrites.setAdd x (Value.int 1) none fun _ => pure false
      Proto.reprOf x
    : PyM σ .writes false Value)

/-- The operators on instances of classes `L(list)`, `T(tuple)` and `D(dict)` with no dunders of
their own, which run the built-in type's slots on the built-in part: for `l = L([1, 2])`,
`t = T((1, 2))` and `d = D({1: 'a'})`, the results of `(l + [3])[2]`, `l == [1, 2]`, `bool(l)`,
`2 in l`, `l[0] = 9` then `l[0]`, `(t * 2)[3]`, `t == (1, 2)`, `t < (1, 3)`, `d[1]`, `1 in d`, and
`d == {1: 'a'}`, and, for `s = {1}` and `t = S2({2})` with a class `S2(set)`, whether `s |= t`
gives `s` itself and `2 in s`, as CPython gives them. -/
@[dyn_sem PyT.subclassContainers, expose] public def subclassContainers (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let one := Value.int 1
    let two := Value.int 2
    let l ← PyReads.allocInstance (← subclassOf "L" .list) (.list #[one, two]) #[] #[]
    let t ← PyReads.allocInstance (← subclassOf "T" .tuple) (.tuple #[one, two]) #[] #[]
    let d ← PyReads.allocInstance (← subclassOf "D" .dict) .dict #[] #[]
    PyWrites.dictSet d one (.ofString "a") none fun _ => pure false
    let l3 ← Proto.binaryOp .add l (← PyPure.allocList #[.int 3])
    let r1 ← Proto.getItem l3 two
    let r2 ← Proto.richCompare .eq l (← PyPure.allocList #[one, two])
    let r3 ← Proto.truthy l
    let r4 ← Proto.contains two l
    Proto.setItem l (.int 0) (.int 9)
    let r5 ← Proto.getItem l (.int 0)
    let r6 ← Proto.getItem (← Proto.binaryOp .mul t two) (.int 3)
    let r7 ← Proto.richCompare .eq t (.tuple #[one, two])
    let r8 ← Proto.richCompare .lt t (.tuple #[one, .int 3])
    let r9 ← Proto.getItem d one
    let r10 ← Proto.contains one d
    let e ← PyPure.allocDict
    PyNew.dictSetNew e one (.ofString "a") none fun _ => pure false
    let r11 ← Proto.richCompare .eq d e
    -- `s |= t` with `t = S2({2})` for a class `S2(set)` changes `s` in place.
    let st ← PyPure.allocSet false false
    PyNew.setAddNew st one none fun _ => pure false
    let t2 ← PyReads.allocInstance (← subclassOf "S2" .set) .set #[] #[]
    PyWrites.setAdd t2 two none fun _ => pure false
    let r12 ← Proto.inplaceOp .or st t2
    let r13 ← Proto.contains two st
    pure (Value.tuple #[r1, .bool r2, .bool r3, .bool r4, r5, r6, .bool r7, .bool r8, r9,
      .bool r10, .bool r11, .bool ((← PyPure.identical r12 st) == .yes), .bool r13])
    : PyM σ .writes false Value)

/-- `setSlotAt` on a set whose layout is inexact: `{'a'}`. -/
@[dyn_sem PyT.slotInexact, expose] public def slotInexact (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let s ← PyPure.allocSet false false
    PyNew.setAddNew s (Value.ofString "a") none fun _ => pure false
    let _ ← PyReads.setSlotAt s 0
    pure Value.none : PyM σ .reads false Value)

/-- `pop` of a set whose layout is inexact, with the `str` members of `["a", "b"]` up to `n`. -/
@[dyn_sem PyT.popInexact, expose] public def popInexact (n : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let s ← PyPure.allocSet false false
    for x in ["a", "b"].take n.toNat do
      PyNew.setAddNew s (Value.ofString x) none fun _ => pure false
    pure ((← PyNew.setPopNew s).getD .none) : PyM σ .reads false Value)

/-- The body of the native `selfcall`: a call of itself. -/
public def selfcallBody : BuiltinImpl := fun self args kwargs => PyCalls.callBuiltin self args kwargs

/-- A table of bodies that holds only `selfcall`'s. -/
public def selfcallImpls : Impls :=
  { native := fun key => if key == "selfcall" then some selfcallBody else none }

/-- A native whose body calls itself, of kind `function` if `k` is `0` and of a built-in kind
otherwise, called through a table that holds only its body. -/
@[dyn_sem PyT.nativeDepth, expose] public def nativeDepth (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let impls := selfcallImpls
    let f ← PyPure.allocObj (.builtin .function) (.native
      { key := "selfcall", kind := if k == 0 then .function else .builtinFunctionOrMethod,
        name := "f", qualname := "f", «module» := "m" })
    callBuiltinWith impls 5000 f (.tuple #[]) (← PyPure.allocDict)
    : PyM σ .writes true Value)

/-- A read of the attribute `__class__` (`k = 0`) or `__doc__` (otherwise) of a native whose
`__doc__` read gaps. -/
@[dyn_sem PyT.nativeGapped, expose] public def nativeGapped (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let f ← PyPure.allocObj (.builtin .function) (.native
      { key := "selfcall", kind := .function, name := "f", qualname := "f", «module» := "m",
        gapped := #["__doc__"] })
    Proto.getAttr f (if k == 0 then "__class__" else "__doc__")
    : PyM σ .writes true Value)

/-- The class-method descriptor `dict.__dict__["fromkeys"]`: called on `(list, (1,))` (`0`), on
`(5, (1,))` (`1`) and on no argument (`2`); its `__get__` on `(None, list)` (`3`), on `(5, None)`
(`4`) and on `(None, dict)` (`5`). -/
@[dyn_sem PyT.classDescr, expose] public def classDescr (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let fk : Value := .descr .dict "fromkeys" .classMethod
    let l : Value := .tuple #[.int 1]
    let none₁ := Value.none
    match k with
    | 0 => Proto.callN 5 fk (.tuple #[.builtin .list, l]) (← PyPure.allocDict)
    | 1 => Proto.callN 5 fk (.tuple #[.int 5, l]) (← PyPure.allocDict)
    | 2 => Proto.callN 5 fk (.tuple #[]) (← PyPure.allocDict)
    | 3 => Proto.descrGetN 5 fk none (.builtin .list)
    | 4 => Proto.descrGetN 5 fk (some (.int 5)) none₁
    | _ => Proto.descrGetN 5 fk none (.builtin .dict)
    : PyM σ .writes true Value)

/-- A body that returns `7`. -/
public def sevenBody : BuiltinImpl := fun {m} {_} [_] [_] _ _ _ => pure (PyPure.imm (m := m) (.int 7))

/-- A table of bodies that holds only a body for `importHook "m"`, `sevenBody`. -/
public def hookImpls : Impls :=
  { method := fun t name => if t == .module && name == importHook "m" then some sevenBody else none }

/-- The hooks that a piece of the built-in library fills, run with this piece's part alone
(`opsImpls`), so that each still stops with the gap of a hook without a body: `isinstance(1, o)` for
an object `o` with opaque state whose class has no `__instancecheck__`, which asks the union hook
(`0`); `type[int]` (`1`) and `list[int]` (`2`); `int | None`, which asks `type.__or__` (`3`); and
`list[int]` at C depth 9000 (`4`), whose call of `list.__class_getitem__` counts a level past the
limit. -/
@[dyn_sem PyT.partHooks, expose] public def partHooks (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value :=
      writesRecord (callBuiltinWith opsImpls.withNewCheck 5000)
    match k with
    | 0 => do
      let ns ← PyPure.allocDict
      let a ← PyPure.allocObj (.builtin .type) (.cls
        { name := "A", qualname := "A", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
      let o ← PyPure.allocObj a (.opaque "u" #[])
      pure (.bool (← Builtins.isinstanceN 5 (.int 1) o))
    | 1 => Proto.getItem (.builtin .type) (.builtin .int)
    | 2 => Proto.getItem (.builtin .list) (.builtin .int)
    | 3 => Proto.binaryTail "|" .or (.builtin .int) .none
    | _ => PyReads.withDepth 9000 (Proto.getItem (.builtin .list) (.builtin .int))
    : PyM σ .writes true Value)

/-- A body that returns its arguments. -/
public def argsBody : BuiltinImpl := fun {_} {_} [_] [_] _ args _ => pure args

/-- A table of bodies that holds only a body for `str.maketrans`, `argsBody`. -/
public def staticImpls : Impls :=
  { method := fun t name => if t == .str && name == "maketrans" then some argsBody else none }

/-- The static method `str.maketrans`, called on `("a", "b")` through the class (`0`), through
the instance `"x"` (`1`), and as the descriptor `str.__dict__["maketrans"]` (`2`): each runs the
body on `("a", "b")`, with no `self`.  It is also one value per type and name, so two lookups of
it are identical (`3`), also through an instance (`7`), two types' are not (`4`), two lookups are
equal (`6`), and it works as a dict key (`5`). -/
@[dyn_sem PyT.staticDescr, expose] public def staticDescr (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value :=
      writesRecord (callBuiltinWith staticImpls 5000)
    do
      if k ≥ 3 then
        -- `str.maketrans is str.maketrans` (`3`), `str.maketrans is bytes.maketrans` (`4`),
        -- `str.maketrans` as a dict key, read by a second lookup of it (`5`),
        -- `str.maketrans == str.maketrans` (`6`), and `"x".maketrans is str.maketrans` (`7`).
        let a ← Proto.getAttr (if k == 7 then Value.ofString "x" else .builtin .str) "maketrans"
        let b ← Proto.getAttr (.builtin (if k == 4 then .bytes else .str)) "maketrans"
        if k == 5 then
          let d ← Proto.mkDict #[]
          Proto.setItem d a (.int 7)
          return ← Proto.getItem d b
        if k == 6 then return ← Proto.richCompareV .eq a b
        return .bool (← Proto.isOp a b)
      let f ← match k with
        | 0 => Proto.getAttr (.builtin .str) "maketrans"
        | 1 => Proto.getAttr (Value.ofString "x") "maketrans"
        | _ => pure (.descr .str "maketrans" .staticMethod)
      Proto.callN 5 f (.tuple #[Value.ofString "a", Value.ofString "b"]) (← PyPure.allocDict)
    : PyM σ .writes true Value)

/-- The attributes of heap types and of class namespaces: `ExceptionGroup.__annotations__`, a heap
type's, which gaps (`0`); `B.__annotations__` read twice for a class `B` whose namespace has no
entry, which gives whether both reads give the same dict, whether it is the one that the first read
put in `B`'s namespace, and its length (`1`); `B.__annotations__` for an entry `1`, which gaps
(`2`); `BuiltinImporter.create_module`, a static method of a Python function, which gaps (`3`); and
`ExceptionGroup.x = 1` (`4`), which gaps, though CPython sets it, since `ExceptionGroup` is not an
immutable type. -/
@[dyn_sem PyT.heapAttrs, expose] public def heapAttrs (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let cls (ann : Option Value) : PyM σ .writes true Value := do
      let ns ← PyPure.allocDict
      if let some a := ann then
        PyWrites.dictSet ns (Value.ofString "__annotations__") a none fun _ => pure false
      PyPure.allocObj (.builtin .type) (.cls
        { name := "B", qualname := "B", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
    match k with
    | 0 => Proto.getAttr (.builtin .ExceptionGroup) "__annotations__"
    | 1 => do
      let c ← cls none
      let a ← Proto.getAttr c "__annotations__"
      let b ← Proto.getAttr c "__annotations__"
      let some cd ← Proto.classData? c | pure .none
      let some e ← Proto.dictFindStr cd.ns "__annotations__" | pure .none
      return .tuple #[.bool (← Proto.isOp a b), .bool (← Proto.isOp a e), .int (← PyReads.dictLen a)]
    | 2 => Proto.getAttr (← cls (some (.int 1))) "__annotations__"
    | 3 => Proto.getAttr (.builtin .BuiltinImporter) "create_module"
    | _ => do Proto.setAttr (.builtin .ExceptionGroup) "x" (some (.int 1)); pure .none
    : PyM σ .writes true Value)

/-- A test body of a dict view's table entry `name`: a keys view's `__len__` gives `7` and its
`__contains__` `True`; its `__and__`, `__rand__`, `__or__` and `__ror__` the str of their name
without the underscores; its `__eq__` the str "eq" for a set and `NotImplemented` otherwise, and
its `__lt__` `NotImplemented`; its `mapping` getset the str "mp"; a values view's `__iter__` an
iterator over `(1, 2)`. -/
public def viewBody (name : String) : BuiltinImpl := fun {m} {_} [_] [_] _ args _ => do
  let other : m _ := do
    let some (.tuple xs) ← PyPure.immView args | PyPure.modelInvariant "an args tuple"
    let some x := xs[0]? | PyPure.modelInvariant "an argument"
    pure x
  match name with
  | "__len__" => pure (PyPure.imm (m := m) (.int 7))
  | "__contains__" => pure (PyPure.imm (m := m) (.bool true))
  | "__and__" | "__rand__" | "__or__" | "__ror__" =>
    pure (PyPure.imm (m := m) (.str (.ofString ((name.drop 2).dropEnd 2).toString)))
  | "__eq__" =>
    if (← Proto.anySet? (← other)).isSome then pure (PyPure.imm (m := m) (.str (.ofString "eq")))
    else pure (PyPure.imm (m := m) .notImplemented)
  | "__iter__" => Proto.getIter (PyPure.imm (m := m) (.tuple #[PyPure.imm (m := m) (.int 1),
      PyPure.imm (m := m) (.int 2)]))
  | "<getset mapping>" => pure (PyPure.imm (m := m) (.str (.ofString "mp")))
  | _ => pure (PyPure.imm (m := m) .notImplemented)

/-- This piece's table of bodies (`opsImpls`), with the test bodies of the dict views
(`viewBody`): `dict_keys`' `__len__`, `__contains__`, `__and__`, `__rand__`, `__or__`, `__ror__`,
`__eq__`, `__lt__` and `mapping`, and `dict_values`' `__iter__`. -/
public def viewImpls : Impls :=
  let base := opsImpls.withNewCheck
  { base with
    method := fun t name =>
      if t == .«dict_keys» && ["__len__", "__contains__", "__and__", "__rand__", "__or__",
          "__ror__", "__eq__", "__lt__", getsetHook "mapping"].contains name then some (viewBody name)
      else if t == .«dict_values» && name == "__iter__" then some (viewBody name)
      else base.method t name }

/-- The dict views' operations through their tables, on a keys view `k` and a values view
`w` of a dict `d`, with the test bodies of `viewImpls` (`pt.viewOps`) or with this piece's part
alone (`pt.viewBare`): `len(k)` (`0`), `bool(k)` (`1`), `1 in k` (`2`) and `1 in w`, by iteration
(`3`); `k & {1}` (`4`) and `{1} & k`, by `k`'s `__rand__` (`5`); `k == {1}` (`6`), `{1} == k` (`7`)
and `k < 1` (`8`); `-k` (`9`), `k + 1` (`10`) and `3 *= k` (`11`); `{1} |= k` (`12`), `k &= {1}`
(`13`), `k *= 2` (`14`) and `k *= (1,)` (`15`); `k == mp` and `mp | k` for a mappingproxy `mp`
(`16`, `17`); `next(k)` (`18`), `hash(k)` (`19`) and `hash(w)` (`20`); `k.mapping` (`21`) and a
call of the getset descriptor (`22`); `iter(w) is w` (`23`); `k == E()` and `E() == iter(())`
for a class `E` whose `__eq__` and `__ror__` are `len` (`24`, `25`); `w == w` (`26`) and `w`
against another values view of `d` (`27`); `k @ 1` (`28`); `len` of an items view (`29`);
`k | E()` and `k |= E()`, which `k`'s `__or__` answers (`30`, `31`); `w != w` (`32`) and
`k != {1}` (`33`); `k.__class__` (`34`) and `isinstance(k, set)` (`35`); `k |= mp` (`36`) and
`k == mp` as a condition (`37`). -/
public def viewCase {m : Type → Type 1} [PyWrites m Value] [PyNew m Value] (k : Int) : m Value := do
  let d ← PyPure.allocDict
  let kv ← Proto.newIter .«dict_keys» (.view .«dict_keys» d)
  let wv ← Proto.newIter .«dict_values» (.view .«dict_values» d)
  let iv ← Proto.newIter .«dict_items» (.view .«dict_items» d)
  let one := Value.int 1
  let s1 ← Proto.mkSet #[one]
  let ns ← PyPure.allocDict
  PyNew.dictSetNew ns (Value.ofString "__eq__") (.builtin .len) none fun _ => pure false
  PyNew.dictSetNew ns (Value.ofString "__ror__") (.builtin .len) none fun _ => pure false
  let e ← PyPure.allocObj (.builtin .type) (.cls
    { name := "E", qualname := "E", «module» := "m", bases := #[.builtin .object],
      mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
  let mp ← PyPure.allocObj (.builtin .mappingproxy) (.mappingProxy d e)
  let boolV (b : Bool) : Value := .bool b
  match k with
  | 0 => return .int (← Proto.pyLen kv)
  | 1 => return boolV (← Proto.truthy kv)
  | 2 => return boolV (← Proto.contains one kv)
  | 3 => return boolV (← Proto.contains one wv)
  | 4 => return ← Proto.binaryOp .and kv s1
  | 5 => return ← Proto.binaryOp .and s1 kv
  | 6 => return ← Proto.richCompareV .eq kv s1
  | 7 => return ← Proto.richCompareV .eq s1 kv
  | 8 => return boolV (← Proto.richCompare .lt kv one)
  | 9 => return ← Proto.unaryOp .neg kv
  | 10 => return ← Proto.binaryOp .add kv one
  | 11 => return ← Proto.inplaceOp .mul (.int 3) kv
  | 12 => return ← Proto.inplaceOp .or s1 kv
  | 13 => return ← Proto.inplaceOp .and kv s1
  | 14 => return ← Proto.inplaceOp .mul kv (.int 2)
  | 15 => return ← Proto.inplaceOp .mul kv (.tuple #[one])
  | 16 => return ← Proto.richCompareV .eq kv mp
  | 17 => return ← Proto.binaryOp .or mp kv
  | 18 => return ← Builtins.nextFn .none (.tuple #[kv]) (← PyPure.allocDict)
  | 19 => do discard <| Proto.hashN 5 kv; return .none
  | 20 => do discard <| Proto.hashN 5 wv; return .none
  | 21 => return ← Proto.getAttr kv "mapping"
  | 22 => return ← Proto.callN 5 (.descr .«dict_keys» "mapping" .getset) (.tuple #[kv]) (← PyPure.allocDict)
  | 23 => return boolV ((← PyPure.identical (← Proto.getIter wv) wv) == .yes)
  | 24 => return ← Proto.richCompareV .eq kv (← PyReads.allocInstance e .plain #[] #[])
  | 25 => do
    let x ← PyReads.allocInstance e .plain #[] #[]
    let it ← Proto.getIter (.tuple #[])
    return ← Proto.richCompareV .eq x it
  | 26 => return ← Proto.richCompareV .eq wv wv
  | 27 => return ← Proto.richCompareV .eq wv (← Proto.newIter .«dict_values» (.view .«dict_values» d))
  | 28 => return ← Proto.matMultOp kv one
  | 29 => return .int (← Proto.pyLen iv)
  | 30 => return ← Proto.binaryOp .or kv (← PyReads.allocInstance e .plain #[] #[])
  | 31 => return ← Proto.inplaceOp .or kv (← PyReads.allocInstance e .plain #[] #[])
  | 32 => return ← Proto.richCompareV .ne wv wv
  | 33 => return ← Proto.richCompareV .ne kv s1
  | 34 => return ← Proto.getAttr kv "__class__"
  | 35 => return boolV (← Builtins.isinstanceN 5 kv (.builtin .«set»))
  | 36 => return ← Proto.inplaceOp .or kv mp
  | _ => return boolV (← Proto.richCompare .eq kv mp)

/-- `viewCase k` with the test bodies of `viewImpls`. -/
@[dyn_sem PyT.viewOps, expose] public def viewOps (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value := writesRecord (callBuiltinWith viewImpls 5000)
    viewCase (m := PyM σ .writes true) k
    : PyM σ .writes true Value)

/-- `viewCase k` with this piece's part alone, whose dict views have no bodies. -/
@[dyn_sem PyT.viewBare, expose] public def viewBare (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value :=
      writesRecord (callBuiltinWith opsImpls.withNewCheck 5000)
    viewCase (m := PyM σ .writes true) k
    : PyM σ .writes true Value)

/-- A mappingproxy of a plain dict `d = {1: 2}` (`allocMappingProxy`): `p[1]` (`0`), `p[9]` (`1`),
`p[[1]]` (`2`), `type(p)` (`3`), `p == p` (`4`), and `p[3]` after `d[3] = 4` (`5`); and `p[1]` for
a proxy of an instance of a subclass of `dict` (`6`). -/
@[dyn_sem PyT.dictProxyCase, expose] public def dictProxyCase (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let d ← Proto.mkDict #[.int 1, .int 2]
    let p ← Proto.allocMappingProxy d
    match k with
    | 0 => Proto.getItem p (.int 1)
    | 1 => Proto.getItem p (.int 9)
    | 2 => do Proto.getItem p (← PyPure.allocList #[.int 1])
    | 3 => PyReads.classOf p
    | 4 => return .bool (← Proto.richCompare .eq p p)
    | 5 => do
        Proto.setItem d (.int 3) (.int 4)
        Proto.getItem p (.int 3)
    | _ => do
        let ns ← PyPure.allocDict
        let c ← PyPure.allocObj (.builtin .type) (.cls
          { name := "D", qualname := "D", «module» := "m", bases := #[.builtin .dict],
            mro := .c3 #[.builtin .dict, .builtin .object], ns, base := .builtin .dict, solidBase := .builtin .dict })
        let sd ← PyReads.allocInstance c .dict #[] #[]
        Proto.getItem (← Proto.allocMappingProxy sd) (.int 1)
    : PyM σ .writes true Value)

/-- The hooks that pieces of the built-in library fill, and the class flag `asBase`: the import hook
called through a table with its body (`0`) and without (`1`); `isinstance(1, l)` for a list `l`,
which doesn't ask the union hook (`19`); `import t` of a module without attributes that a piece
made, which imports (`18`); a class whose `asBase` is `notAcceptable` (`5`) or `gap` (`6`) as the
base of a new class; an attribute of a module that a body made (`7`); `import nosuch` (`8`); a call
of a C type that a piece makes (`10`); a call of an object with opaque state, whose class's
`__call__` is `len` (`11`); a native wrapper descriptor of a class `A` bound to `1` (`12`) and to an
instance of `A`, whose type's name is given (`13`); the `tp_name` of such a class in `len()`'s
message (`14`); its `__module__`, which its namespace doesn't hold (`15`); its `__dict__`
subscripted by a name it holds (`16`), by one it doesn't (`17`), and by `__dict__` (`24`); a native
method descriptor bound to `1` (`20`); `object.__new__` of the class (`21`); the class `|` its
`__dict__` (`22`); the `__dict__` of a class that gaps the name `g`, subscripted by `g` (`23`); the
class's `__new__`, which is `object.__new__` (`25`); the wrapper descriptor bound to no object,
which gives the descriptor back (`26`); `object.__getattribute__` of the object with opaque state
(`27`); its `__dict__` subscripted by `1` (`28`); and, for an immutable class `B` whose `tp_name` is
`types.B`, the messages that name it: a call of an instance (`29`), a missing attribute (`30`), an
attribute write (`31`) and `object.__new__(B, 1)` (`32`); and a native function's names (`33`) and
the type of what it binds to `1`, a method (`34`), and of an attribute read of it on an instance of
a class that holds it (`35`), and itself when bound to no object (`36`); and the `__dict__` of the
class that gaps `g`, subscripted by `1` (`37`). -/
@[dyn_sem PyT.hooks, expose] public def hooks (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let hook : Value := .bound .none .module (importHook "m") .method
    let newClass (rule : BaseRule) : PyM σ .writes true Value := do
      let ns ← PyPure.allocDict
      let u ← PyPure.allocObj (.builtin .type) (.cls
        { name := "U", qualname := "U", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object, asBase := rule })
      let ns2 ← PyPure.allocDict
      PyNew.dictSetNew ns2 (Value.ofString "__module__") (Value.ofString "m") none fun _ => pure false
      Proto.callN 5 (.builtin .type) (.tuple #[Value.ofString "X", .tuple #[u], ns2])
        (← PyPure.allocDict)
    match k with
    | 0 => callBuiltinWith hookImpls 5000 hook (.tuple #[]) (← PyPure.allocDict)
    | 1 => callBuiltinWith {} 5000 hook (.tuple #[]) (← PyPure.allocDict)
    | 5 => newClass .notAcceptable
    | 6 => newClass .gap
    | 7 => do
      let mod ← PyPure.allocObj (.builtin .module) (.module "m" #[] false #[("a", .int 3)])
      Proto.getAttr mod "a"
    | 8 => Proto.importModule "nosuch" false
    | 18 => do
      let mod ← PyPure.allocObj (.builtin .module) (.module "t" #[] false #[])
      PyReads.moduleAdd "t" mod
      Proto.importModule "t" false
    | 19 => do
      let l ← PyPure.allocList #[.builtin .int]
      pure (.bool (← Builtins.isinstanceN 5 (.int 1) l))
    | _ => do
      let ns ← PyPure.allocDict
      PyNew.dictSetNew ns (Value.ofString "__call__") (.builtin .len) none fun _ => pure false
      let a ← PyPure.allocObj (.builtin .type) (.cls
        { name := "A", qualname := "A", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object,
          tpName := some "types.A", cType := true })
      let wrapper ← PyPure.allocObj (.builtin .«wrapper_descriptor») (.native
        { key := "k", kind := .wrapperDescriptor, name := "__eq__", qualname := "A.__eq__",
          «module» := "m", owner := some a })
      let method ← PyPure.allocObj (.builtin .«method_descriptor») (.native
        { key := "k", kind := .methodDescriptor, name := "m", qualname := "A.m", «module» := "m",
          owner := some a })
      let o ← PyPure.allocObj a (.opaque "a" #[])
      match k with
      | 10 => Proto.callN 5 a (.tuple #[]) (← PyPure.allocDict)
      | 11 => Proto.callN 5 o (.tuple #[]) (← PyPure.allocDict)
      | 12 => Proto.descrGetN 5 wrapper (some (.int 1)) (.builtin .int)
      | 13 => do
        let b ← Proto.descrGetN 5 wrapper (some o) a
        pure (Value.ofString (← Proto.typeName b))
      | 14 => Builtins.lenFn .none (.tuple #[o]) (← PyPure.allocDict)
      | 15 => Proto.getAttr a "__module__"
      | 20 => Proto.descrGetN 5 method (some (.int 1)) (.builtin .int)
      | 21 => Builtins.objectNew .none (.tuple #[a]) (← PyPure.allocDict)
      | 22 => Proto.binaryTail "|" .or a (← Proto.getAttr a "__dict__")
      | 25 => Proto.getAttr a "__new__"
      | 26 => do
        let d ← Proto.descrGetN 5 wrapper none a
        pure (.bool ((← PyPure.identical d wrapper) matches .yes))
      | 27 => Builtins.objectGetattribute o (.tuple #[Value.ofString "x"]) (← PyPure.allocDict)
      | 33 | 34 | 35 | 36 => do
        let f ← PyPure.allocObj (.builtin .function) (.native
          { key := "k", kind := .function, name := "cast", qualname := "cast", «module» := "typing" })
        match k with
        | 33 => do
          let names ← ["__name__", "__qualname__", "__module__"].mapM (Proto.getAttr f)
          pure (.tuple names.toArray)
        | 34 => pure (Value.ofString (← Proto.typeName (← Proto.descrGetN 5 f (some (.int 1)) (.builtin .int))))
        | 36 => pure (.bool ((← PyPure.identical (← Proto.descrGetN 5 f none (.builtin .int)) f) matches .yes))
        | _ => do
          let ns ← PyPure.allocDict
          PyNew.dictSetNew ns (Value.ofString "m") f none fun _ => pure false
          let c ← PyPure.allocObj (.builtin .type) (.cls
            { name := "C", qualname := "C", «module» := "m", bases := #[.builtin .object],
              mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
          let i ← PyReads.allocInstance c .plain #[] #[]
          pure (Value.ofString (← Proto.typeName (← Proto.getAttr i "m")))
      | 28 => Proto.getItem (← Proto.getAttr a "__dict__") (.int 1)
      | 29 | 30 | 31 | 32 => do
        let ns ← PyPure.allocDict
        let b ← PyPure.allocObj (.builtin .type) (.cls
          { name := "B", qualname := "B", «module» := "m", bases := #[.builtin .object],
            mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object,
            tpName := some "types.B", immutable := true })
        match k with
        | 29 => Proto.callN 5 (← PyReads.allocInstance b .plain #[] #[]) (.tuple #[]) (← PyPure.allocDict)
        | 30 => Proto.getAttr b "nope"
        | 31 => do Proto.setAttr b "x" (some (.int 1)); pure .none
        | _ => Builtins.objectNew .none (.tuple #[b, .int 1]) (← PyPure.allocDict)
      | 23 | 37 => do
        let ns ← PyPure.allocDict
        let g ← PyPure.allocObj (.builtin .type) (.cls
          { name := "G", qualname := "G", «module» := "m", bases := #[.builtin .object],
            mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object, gapped := #["g"] })
        Proto.getItem (← Proto.getAttr g "__dict__") (if k == 23 then Value.ofString "g" else .int 1)
      | _ => do
        let d ← Proto.getAttr a "__dict__"
        let key := if k == 16 then "__call__" else if k == 17 then "nope" else "__dict__"
        Proto.getItem d (Value.ofString key)
    : PyM σ .writes true Value)

/-- `setExact` beside `setView`'s `exact`, on a set whose order is known (`{1, 2}`), on one whose
order isn't (a set made inexact), on a list and on an `int`: pairs of the two answers. -/
@[dyn_sem PyT.setExactCase, expose] public def setExactCase (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let s ← PyPure.allocSet false false
    for k in [1, 2] do PyNew.setAddNew s (Value.int k) none fun _ => pure false
    let t ← PyPure.allocSet false true
    PyNew.setAddNew t (Value.int 1) none fun _ => pure false
    let l ← PyPure.allocList #[.int 1]
    let mut out : Array Value := #[]
    for v in [s, t, l, .int 1] do
      let view := ((← PyReads.setView v).map (·.exact)).getD false
      out := out.push (.tuple #[.bool (← PyReads.setExact v), .bool view])
    pure (Value.tuple out)
    : PyM σ .reads false Value)

/-- Stub bodies for the hooks: the union hook gives `(str, int)`, or `None` if `unionNone`;
`type.__or__` and `type.__ror__` give `NotImplemented`; and the import of `q` makes a module with
the attribute `a = 3`; the import of `g` a module whose only attribute is a `__getattr__`; the
import of `h` a module that gaps `__getattr__`; the imports of `p` and `p.s` a package, whose body
binds `s = 1`, and its submodule; the import of `z.s`, but not of `z`, a module; and the import of
`r` a body that adds its module to the table and then raises `ValueError`, of `r2` a body that
raises `ValueError` without adding it, and of `o` a package whose attribute `p` is its submodule
`o.p`, which the body adds to the table, and of `w` a body that adds one module to the table and
returns another. -/
public def stubImpls (unionNone : Bool) : Impls :=
  { method := fun t name =>
      if t == .object && name == unionArgsHook then
        some fun {m} {_} [_] [_] _ _ _ => pure (if unionNone then PyPure.imm (m := m) .none else
          PyPure.imm (m := m) (.tuple #[PyPure.imm (m := m) (.builtin .str),
            PyPure.imm (m := m) (.builtin .int)]))
      else if t == .type && (name == "__or__" || name == "__ror__") then
        some fun {m} {_} [_] [_] _ _ _ => pure (PyPure.imm (m := m) .notImplemented)
      else if t == .module && name == importHook "q" then
        some fun {m} {_} [_] [_] _ _ _ => do
          let mod ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "q" #[] false #[("a", PyPure.imm (m := m) (.int 3))])
          PyReads.moduleAdd "q" mod
          pure mod
      else if t == .module && name == importHook "h" then
        some fun {m} {_} [_] [_] _ _ _ =>
          PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "h" #["__getattr__"] false #[])
      else if let some mod := (["p", "p.s", "z.s"].find? (importHook · == name)).filter
          (fun _ => t == .module) then
        some fun {m} {_} [_] [_] _ _ _ =>
          PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module mod #[] false #[("s", PyPure.imm (m := m) (.int 1))])
      else if t == .module && name == importHook "r" then
        some fun {m} {_} [_] [_] _ _ _ => do
          let mod ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "r" #[] false #[])
          PyReads.moduleAdd "r" mod
          Proto.raiseBuiltin "ValueError" "r"
      else if t == .module && name == importHook "r2" then
        some fun {_} {_} [_] [_] _ _ _ => Proto.raiseBuiltin "ValueError" "r2"
      else if t == .module && name == importHook "o" then
        some fun {m} {_} [_] [_] _ _ _ => do
          let sub ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "o.p" #[] false #[])
          PyReads.moduleAdd "o.p" sub
          PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "o" #[] false #[("p", sub)])
      else if t == .module && name == importHook "w" then
        some fun {m} {_} [_] [_] _ _ _ => do
          let kept ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "w" #[] false #[])
          PyReads.moduleAdd "w" kept
          PyPure.allocObj (PyPure.imm (m := m) (.builtin .module)) (.module "w" #[] false #[])
      else if t == .module && name == importHook "g" then
        some fun {m} {_} [_] [_] _ _ _ =>
          PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
            (.module "g" #[] false #[("__getattr__", PyPure.imm (m := m) (.builtin .len))])
      else none }

-- This definition takes about 205,000 heartbeats, a little more than the default 200,000, mostly in
-- Lean's compiler, which specializes the call machinery, fast paths included, for the `PyWrites`
-- record that this definition builds from `stubImpls`.
set_option maxHeartbeats 250000 in
/-- The paths that run once a part gives a hook's body, with the bodies of `stubImpls`:
`isinstance(1, u)` for an object `u` with opaque state, whose union arguments are `(str, int)` (`0`)
or `None` (`1`); `int | str`, which both slots decline (`2`); `from q import a` (`3`) and `from q
import b` (`4`); whether two imports of `q` give one module (`5`); `q.__name__`, which CPython's
import sets but the body didn't (`6`); `q.b` (`7`); `g.x`, which CPython gets from `g`'s
`__getattr__` (`8`), and `h.x` (`9`); `p.s` after `import p.s`, which CPython's import sets on `p`
over the body's `s` (`10`); `import z.s`, which imports `z` first (`11`); `p.s.s`, read on the
module that `import p.s` gives (`12`); and `import r`, whose body raises after it added its module
(`13`); `import r2`, whose body raises before it adds its module (`14`); and whether `o.p` is the
module that `import o.p` gives (`15`); whether two imports of `w` give one module, the one in the
table (`16`); and, for a C type `T` that a piece made, `T.__dict__["__doc__"]` (`17`) and
`T.__dict__["x"]` (`18`), and `T.__doc__` (`19`); and, for a class `U` that a piece made, which
isn't a C type, `U.__dict__["__doc__"]` (`20`), `U.__doc__` when `U` holds and gaps `__doc__`
(`21`), the `__doc__` of an instance of `U` (`22`), `U.__module__` (`23`) and
`U.__dict__["__module__"]` (`24`); and the `__module__` of an instance of `T` (`25`). -/
@[dyn_sem PyT.stubHooks, expose] public def stubHooks (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value :=
      writesRecord (callBuiltinWith (stubImpls (k == 1)) 5000)
    match k with
    | 0 | 1 => do
      let ns ← PyPure.allocDict
      let a ← PyPure.allocObj (.builtin .type) (.cls
        { name := "U", qualname := "U", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
      let u ← PyPure.allocObj a (.opaque "u" #[])
      pure (.bool (← Builtins.isinstanceN 5 (.int 1) u))
    | 2 => Proto.binaryTail "|" .or (.builtin .int) (.builtin .str)
    | 3 => Proto.importFrom "q" "a"
    | 4 => Proto.importFrom "q" "b"
    | 6 => do Proto.getAttr (← Proto.importModule "q" false) "__name__"
    | 7 => do Proto.getAttr (← Proto.importModule "q" false) "b"
    | 8 => do Proto.getAttr (← Proto.importModule "g" false) "x"
    | 9 => do Proto.getAttr (← Proto.importModule "h" false) "x"
    | 10 => do
      discard <| Proto.importModule "p.s" false
      Proto.getAttr (← Proto.importModule "p" false) "s"
    | 11 => Proto.importModule "z.s" false
    | 12 => do Proto.getAttr (← Proto.importModule "p.s" false) "s"
    | 13 => Proto.importModule "r" false
    | 14 => Proto.importModule "r2" false
    | 15 => do
      let sub ← Proto.importModule "o.p" false
      let p ← Proto.getAttr (← Proto.importModule "o" false) "p"
      pure (.bool ((← PyPure.identical p sub) matches .yes))
    | 16 => do
      let w1 ← Proto.importModule "w" false
      let w2 ← Proto.importModule "w" false
      pure (.bool ((← PyPure.identical w1 w2) matches .yes))
    | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => do
      let ns ← PyPure.allocDict
      -- `U` of case 21 holds a `__doc__`, which it also gaps.
      if k == 21 then
        PyNew.dictSetNew ns (Value.ofString "__doc__") .none none fun _ => pure false
      let c ← PyPure.allocObj (.builtin .type) (.cls
        { name := if k ≤ 19 || k == 25 then "T" else "U", qualname := "T", «module» := "m",
          bases := #[.builtin .object], mro := .c3 #[.builtin .object], ns,
          base := .builtin .object, solidBase := .builtin .object, cType := k ≤ 19 || k == 25,
          gapped := if k == 21 then #["__doc__"] else #[] })
      if k == 19 || k == 21 then return ← Proto.getAttr c "__doc__"
      if k == 22 then return ← Proto.getAttr (← PyReads.allocInstance c .plain #[] #[]) "__doc__"
      if k == 23 then return ← Proto.getAttr c "__module__"
      if k == 25 then return ← Proto.getAttr (← PyReads.allocInstance c .plain #[] #[]) "__module__"
      let key := Value.ofString
        (if k == 18 then "x" else if k == 24 then "__module__" else "__doc__")
      Proto.getItem (← Proto.getAttr c "__dict__") key
    | _ => do
      let q1 ← Proto.importModule "q" false
      let q2 ← Proto.importModule "q" false
      pure (.bool ((← PyPure.identical q1 q2) matches .yes))
    : PyM σ .writes true Value)

/-- The bodies of `stubIssubclass`'s case `k`: none for `2`, else `stubImpls`. -/
public def stubIssubclassImpls (k : Int) : Impls :=
  if k == 2 then {} else stubImpls (k == 1)

/-- `issubclass(bool, u)` for an object `u` with opaque state, through the union hook of
`stubImpls`: the hook gives `(str, int)` (`0`), so the result is `True`; it gives `None` (`1`), so
the call goes on to `recursive_issubclass`, which raises `TypeError` for `u`, an object without
`__bases__`; and with no body for the hook (`2`), the call stops with the hook's gap. -/
@[dyn_sem PyT.stubIssubclass, expose] public def stubIssubclass (k : Int)
    (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value :=
      writesRecord (callBuiltinWith (stubIssubclassImpls k) 5000)
    do
      let ns ← PyPure.allocDict
      let a ← PyPure.allocObj (.builtin .type) (.cls
        { name := "U", qualname := "U", «module» := "m", bases := #[.builtin .object],
          mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
      let u ← PyPure.allocObj a (.opaque "u" #[])
      pure (.bool (← Library.issubclassN 5 (.builtin .bool) u))
    : PyM σ .writes true Value)

/-- `callable(u)` for an object `u` with opaque state, which no built-in of `Library` makes: it
stops with a gap. -/
@[dyn_sem PyT.callableOpaque, expose] public def callableOpaque (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    let a ← PyPure.allocObj (.builtin .type) (.cls
      { name := "U", qualname := "U", «module» := "m", bases := #[.builtin .object],
        mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object })
    let u ← PyPure.allocObj a (.opaque "u" #[])
    pure (.bool (← Library.isCallable u))
    : PyM σ .reads false Value)

/-- `callable(f)` for a class call's own callee, `int.__new__` bound to `int` as `tp_new`, which no
attribute lookup gives: a model invariant, as for its unbound form. -/
@[dyn_sem PyT.callableTpNew, expose] public def callableTpNew (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    pure (.bool (← Library.isCallable (Value.bound (.builtin .int) .int "__new__" .tpNew)))
    : PyM σ .reads false Value)

/-- `PySequence_Check` of a `mappingproxy`, a built-in type whose `__getitem__` is not one of the
five sequence types': it stops with a gap. -/
@[dyn_sem PyT.sequenceCheckProxy, expose] public def sequenceCheckProxy (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    letI : PyWrites (PyM σ .writes true) Value := writesRecord (callBuiltinWith {} 5000)
    do
      let d ← PyPure.allocDict
      let p ← PyPure.allocObj (.builtin .mappingproxy) (.mappingProxy d d)
      pure (.bool (← Library.sequenceCheck p))
    : PyM σ .writes true Value)

/-- Region `0` on `1`, with a cell operand that it doesn't pass: a region whose parameter holds no
ref, which `#py_rule_theorems` proves. -/
@[dyn_sem PyT.regionValue, expose] public def regionValue (_c : Ref σ Value)
    (body : Region ε [Value] (Except Value Unit)) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[regionHandle body oneValue fun _ => .none] (do
    discard <| PyPure.region 0 #[.int 1]
    pure Value.none
    : PyM σ .pure true Value)

/-- Region `0`, which takes one value, on no values (`0`), on two (`1`), and on one (`2`): a
handle given values that its input doesn't take stops with a model-invariant gap. -/
@[dyn_sem PyT.regionArity, expose] public def regionArity (k : Int)
    (body : Region ε [Value] (Except Value Unit)) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[regionHandle body oneValue fun _ => .none] (do
    discard <| PyPure.region 0 (match k with
      | 0 => #[]
      | 1 => #[.int 1, .int 2]
      | _ => #[.int 1])
    pure Value.none
    : PyM σ .pure true Value)

/-- Region `0` on the cell `c`: a region whose parameter is a ref, which `#py_rule_theorems`
rejects. -/
@[dyn_sem PyT.regionCell, expose] public def regionCell (c : Ref σ Value)
    (body : Region ε [Ref σ Value] (Except Value Unit)) (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[regionHandle body (fun _ => some c) fun _ => .none] (do
    discard <| PyPure.region 0 #[]
    pure Value.none
    : PyM σ .pure true Value)

/-- `startChecks`, which runs before a step machine starts, on a call of `tuple.__new__` on
`(int, (1,))` (`0`), of `list.extend` on `(5, (1,))` (`1`), of `dict.__dict__["fromkeys"]` on
`(list, (1,))` (`2`), and of `tuple.__new__` on `(tuple, (1,))` (`3`); and the start of a machine
for `tuple.__new__` on `(int, (1,))` (`4`), which runs them; and a call of a `tp_new` value
(`DescrKind.tpNew`) outside a class call (`5`). -/
@[dyn_sem PyT.startCheck, expose] public def startCheck (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let l : Value := .tuple #[.int 1]
    let new : Value := .bound (.builtin .tuple) .tuple "__new__" .method
    match k with
    | 0 => startChecks new (.tuple #[.builtin .int, l])
    | 1 => startChecks (.descr .list "extend" .method) (.tuple #[.int 5, l])
    | 2 => startChecks (.descr .dict "fromkeys" .classMethod) (.tuple #[.builtin .list, l])
    | 3 => startChecks new (.tuple #[.builtin .tuple, l])
    | 4 => discard <| machinesStart (σ := σ) 5 new (.tuple #[.builtin .int, l]) (← PyPure.allocDict)
    | _ => do
      let f := Value.bound (.builtin .tuple) .tuple "__new__" .tpNew
      discard <| Proto.callN 5 f (Value.tuple #[.builtin .tuple, l]) (← PyPure.allocDict)
    pure Value.none
    : PyM σ .writes true Value)

/-- The resize counter of a new list after `listReserveNew` with `0`, then with `3`. -/
@[dyn_sem PyT.listPrims, expose] public def listPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let l ← PyPure.allocList #[]
    PyNew.listReserveNew l 0
    let r0 ← PyReads.listView l
    PyNew.listReserveNew l 3
    let r1 ← PyReads.listView l
    pure (Value.tuple #[.int ((r0.map (·.2)).getD 9), .int ((r1.map (·.2)).getD 9)])
    : PyM σ .reads false Value)

/-- The primitives on any dict or set, which the operations of this piece don't reach, on objects
made first: `dictPopitem` and `dictClear` on `{1: 'a', 2: 'b'}`; `setDiscard` of 1 and two
`setPop`s on `{1, 9}`; `setTrim` after nine `setDiscard`s on a set of ten members; and `setClear`
on `{5}`. -/
@[dyn_sem PyT.oldPrims, expose] public def oldPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let d ← PyPure.allocDict
    for (k, v) in [(1, "a"), (2, "b")] do
      PyNew.dictSetNew d (Value.int k) (Value.ofString v) none fun _ => pure false
    let pop ← PyWrites.dictPopitem d
    PyWrites.dictClear d
    let n ← PyReads.dictEntriesSize d
    let (deleted, _) ← PyReads.dictFlags d
    let s ← PyPure.allocSet false false
    for k in [1, 9] do PyNew.setAddNew s (Value.int k) none fun _ => pure false
    let found ← PyWrites.setDiscard s (Value.int 1) none fun _ => pure false
    let p1 ← PyWrites.setPop s
    let p2 ← PyWrites.setPop s
    let t ← PyPure.allocSet false false
    for k in List.range 10 do PyNew.setAddNew t (Value.int k) none fun _ => pure false
    for k in List.range 9 do discard <| PyWrites.setDiscard t (Value.int k) none fun _ => pure false
    PyWrites.setTrim t
    let after ← PyReads.setSlotAt t 31
    let c ← PyPure.allocSet false false
    PyNew.setAddNew c (Value.int 5) none fun _ => pure false
    PyWrites.setClear c
    pure (Value.tuple #[(pop.map fun (k, v) => Value.tuple #[k, v]).getD .none, .int n,
      .bool deleted, .bool found, p1.getD .none, p2.getD .none, slotValue after,
      .int (← PyReads.setLen c)])
    : PyM σ .writes false Value)

/-- `setReplaceNew` of `{1, 9}` with the table of `{'a'}`, which is inexact, then `setClearNew`,
which makes it exact again; `dictHasUser` of `{1: 2}`; and the views of a subclass instance's
built-in part on plain values, which have none. -/
@[dyn_sem PyT.newPrims, expose] public def newPrims (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let u ← PyPure.allocSet false false
    for k in [1, 9] do PyNew.setAddNew u (Value.int k) none fun _ => pure false
    let v ← PyPure.allocSet false false
    PyNew.setAddNew v (Value.ofString "a") none fun _ => pure false
    PyNew.setReplaceNew u v
    let n1 ← PyReads.setLen u
    let exact1 := (← PyReads.setView u).any (·.exact)
    PyNew.setClearNew u
    let n2 ← PyReads.setLen u
    let exact2 := (← PyReads.setView u).any (·.exact)
    let d ← PyPure.allocDict
    PyNew.dictSetNew d (Value.int 1) (Value.int 2) none fun _ => pure false
    let user ← PyReads.dictHasUser d
    let t := Value.tuple #[Value.int 1]
    let views := [(← PyReads.tupleView t).isSome, (← PyReads.strView (Value.ofString "s")).isSome,
      (← PyReads.numView (Value.int 5)).isSome, (← PyReads.bytesView (Value.bytes #[1])).isSome]
    pure (Value.tuple (#[.int n1, .bool exact1, .int n2, .bool exact2, .bool user] ++
      views.toArray.map .bool))
    : PyM σ .reads false Value)

/-- `hash()`'s result for an exact hash if `i` is `0`, and for the address of object 0 otherwise. -/
@[dyn_sem PyT.hashOf, expose] public def hashOf (i : Int) : Sem ε E Value :=
  runTotalFree "pt.hashOf" #[] (PyPure.hashValue (if i == 0 then .exact 5
    else .symbolic (HashSrc.addr 0)) : PyM σ .pure true Value)

/-- `{frozenset({1})} == {frozenset({1})}`: a walk of sets whose members are frozensets, which
compare as `KeyClass.user`, so the walk follows the live table. -/
@[dyn_sem PyT.frozenWalk, expose] public def frozenWalk (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let mk : PyM σ .calls false Value := do
      let f ← PyPure.allocSet true false
      PyNew.setAddNew f (Value.int 1) none fun _ => pure false
      PyNew.setFreezeNew f
      let s ← PyPure.allocSet false false
      PyNew.setAddNew s f (some (← Proto.hash f)) (Proto.keyEq f)
      pure s
    let a ← mk
    let b ← mk
    return Value.bool (← Proto.richCompare .eq a b) : PyM σ .calls false Value)

/-- `s |= t` for `s = {1}` and `t = {frozenset({1})}`: `setMerge`'s path that compares, on a set
whose member may run user code when compared: the primitive gaps, since it walks `t` as it was
(`setMergeWith` walks the live table instead). -/
@[dyn_sem PyT.frozenMerge, expose] public def frozenMerge (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let f ← PyPure.allocSet true false
    PyNew.setAddNew f (Value.int 1) none fun _ => pure false
    PyNew.setFreezeNew f
    let t ← PyPure.allocSet false false
    PyNew.setAddNew t f (some (← Proto.hash f)) (Proto.keyEq f)
    let s ← PyPure.allocSet false false
    PyNew.setAddNew s (Value.int 1) none fun _ => pure false
    PyNew.setMergeNew s t Proto.memberEq
    pure Value.none : PyM σ .calls false Value)

/-- `PyWrites.setAdd` on a frozenset: the old-object writes refuse it, since a frozenset is
immutable. -/
@[dyn_sem PyT.frozenAdd, expose] public def frozenAdd (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let f ← PyPure.allocSet true false
    PyWrites.setAdd f (Value.int 1) none fun _ => pure false
    pure Value.none : PyM σ .writes true Value)

/-- A frozenset's open and closed states: with `k = 0`, a hash of an open frozenset; with `k = 1`, a write to a closed one; with `k = 2`, the hashes of what each maker gives for `frozenset({1})` and
`frozenset({1, 2})` (`|`, `&`, `-`, `^` and a copy), which are closed. -/
@[dyn_sem PyT.frozenSeal, expose] public def frozenSeal (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (do
    let mk (xs : List Int) : PyM σ .writes true Value := do
      let f ← PyPure.allocSet true false
      for x in xs do PyNew.setAddNew f (Value.int x) none fun _ => pure false
      pure f
    if k == 0 then
      let f ← mk [1]
      discard <| Proto.hash f
      return Value.none
    if k == 1 then
      let f ← mk [1]
      PyNew.setFreezeNew f
      PyNew.setAddNew f (Value.int 2) none fun _ => pure false
      return Value.none
    let a ← mk [1]
    PyNew.setFreezeNew a
    let b ← mk [1, 2]
    PyNew.setFreezeNew b
    let rs := [← Proto.setUnion true a b, ← Proto.setIntersection true a b,
      ← Proto.setDifference true b a, ← Proto.setSymDifference true a b, ← PyReads.setCopy a true]
    let hs ← rs.mapM fun r => do PyPure.hashValue (← Proto.hash r)
    pure (Value.tuple hs.toArray) : PyM σ .writes true Value)

/-- `{*S}` for an instance of `S(set)` holding `{1}`, whose `__iter__` is `list`'s slot wrapper:
`set_update_internal` merges a set subclass's table without calling its `__iter__`. -/
@[dyn_sem PyT.setUpdateSub, expose] public def setUpdateSub (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let c ← subclassOf "S" .set
    let some cd ← Proto.classData? c | PyM.gap "not a class"
    PyWrites.dictSet cd.ns (.ofString "__iter__") (.descr .list "__iter__" .slotWrapper) none
      fun _ => pure false
    let x ← PyReads.allocInstance c .set #[] #[]
    PyWrites.setAdd x (Value.int 1) none fun _ => pure false
    let s ← PyPure.allocSet false false
    match ← Proto.setUpdateStep s x none with
    | .done () => pure (.tuple ((← Proto.setMembers s).unordered.map (·.1)))
    | .more _ => PyM.gap "more than one activation" : PyM σ .writes false Value)

/-- `next(d.keys())` for an empty dict `d`: a view, though held as an iterator's state, is not an
iterator. -/
@[dyn_sem PyT.nextView, expose] public def nextView (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let d ← PyPure.allocDict
    let v ← Proto.newIter .dict_keys (.view .dict_keys d)
    Builtins.nextFn .none (.tuple #[v]) (← PyPure.allocDict) : PyM σ .writes true Value)

/-- `x` in `n` nested tuples. -/
public def nest : Nat → Value → Value
  | 0, x => x
  | n + 1, x => .tuple #[nest n x]

/-- The hash of `x` in tuples nested 1000 deep. -/
@[dyn_sem PyT.hashDeep, expose] public def hashDeep (x : Value) : Sem ε E Value :=
  runTotalFree "pt.hashDeep" #[] (do
    let _ ← PyPure.immHash (nest 1000 x)
    pure Value.none : PyM σ .pure true Value)

/-- `f |= {2}` for the frozenset `f = frozenset({1})`: a new frozenset, `f` unchanged, filled at
`PyM σ .writes true`, whose writes to new objects may fill a frozenset. -/
@[dyn_sem PyT.frozenOr, expose] public def frozenOr (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let f ← PyPure.allocSet true false
    PyNew.setAddNew f (Value.int 1) none fun _ => pure false
    PyNew.setFreezeNew f
    let s ← PyPure.allocSet false false
    PyNew.setAddNew s (Value.int 2) none fun _ => pure false
    let r ← Proto.inplaceOp .or f s
    let mr ← Proto.setMembers r
    let mf ← Proto.setMembers f
    pure (Value.tuple #[.bool (r == f), ← PyReads.classOf r,
      .tuple (mr.unordered.map (·.1)), .tuple (mf.unordered.map (·.1))]) : PyM σ .writes true Value)
/-- The frames of the test-only step machines: `count k`, a machine at its step `k` that gives
`k` after its third step, and `initCount k`, the same machine as an `__init__`, which gives `1`,
so that `type.__call__` raises its `TypeError` on the resumed result; and this piece's frames. -/
public inductive TState where
  | count (k : Nat)
  | initCount (k : Nat)
  | depthAt
  | ops (s : Proto.OpsLoopState Value)

public instance : HasLoopPart TState (Proto.OpsLoopState Value) where
  inj := .ops
  proj | .ops s => some s | _ => none
  proj_inj _ := rfl
  inj_of_proj s p h := by cases s <;> simp at h; cases h; rfl

mutual
/-- The test machines' first steps, with the fuel `n`: `sum` itself, `tuple.__new__` (reached
through a call of `tuple`) and `object.__init__` (reached through a call of `object`) are machines;
`min`'s first step calls `sum` through `callResumable`, and gives its step. -/
public def tStart : Nat → Value → Value → Value → PyM σ .writes true (Option (CallStep TState Value))
  | 0, _, _, _ => PyM.gap "test calls nested too deep"
  | n + 1, f, args, kwargs =>
    letI : PyMachines (PyM σ .writes true) Value TState :=
      { startStep := tStart n, resume := tResume n }
    match f with
    | .builtin .sum | .bound _ .tuple "__new__" _ => pure (some (.suspend [.count 1]))
    | .bound _ .object "__init__" _ => pure (some (.suspend [.initCount 1]))
    | .bound _ .list "__new__" _ => pure (some (.suspend [.depthAt]))
    | .builtin .min => some <$> Proto.callResumable 5 (.builtin .sum) args kwargs []
    | _ => pure none

/-- The test machines' resume entry, with the fuel `n`. -/
public def tResume : Nat → TState → List TState → PyM σ .writes true (CallStep TState Value)
  | 0, _, _ => PyM.gap "test frames resumed too deep"
  | n + 1, s, rest =>
    letI : PyMachines (PyM σ .writes true) Value TState :=
      { startStep := tStart n, resume := tResume n }
    match s with
    | .count k => pure (if k < 3 then .suspend [.count (k + 1)] else .done (.int k))
    | .initCount k => pure (if k < 3 then .suspend [.initCount (k + 1)] else .done (.int 1))
    | .depthAt => return .done (.int (← PyReads.depthC))
    | .ops f => Proto.opsResume f rest
end

public instance : PyMachines (PyM σ .writes true) Value TState :=
  { startStep := tStart 100, resume := tResume 100 }

/-- One activation of a call of `f` with no arguments, through `callResumable` at the test state. -/
public def testCallStep (f : Value) (st : Option (List TState)) :
    PyM σ .writes true (LoopStep (List TState) Value) := do
  Proto.callStep (S := TState) f (Value.tuple #[]) (← PyPure.allocDict) st

/-- A call of `f` that the test machines may suspend, over as many activations as they need. -/
@[dyn_sem PyT.resumeCase, expose]
public def resumeCase (f : Value) (err : Target E [Value]) (st : Option (List TState))
    (again : Again E (List TState)) : Sem ε E Value :=
  runLoopFree err again st #[] (testCallStep f)

/-- An instance of a class `C` whose `__call__` is `sum`, which the test machines suspend: calling it
suspends as a `callLevel` frame over `sum`'s. -/
@[dyn_sem PyT.callInst, expose] public def callInst (err : Target E [Value]) : Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let ns ← PyPure.allocDict
    PyNew.dictSetNew ns (Value.ofString "__call__") (.builtin .sum) none fun _ => pure false
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "C", qualname := "C", «module» := "m", bases := #[object], mro := .c3 #[object],
        ns, base := object, solidBase := object })
    PyReads.allocInstance c .plain #[] #[]
    : PyM σ .writes true Value)

/-- A call's step as a value: `("done", v)` or `("suspend", the number of frames)`. -/
public def showStep : CallStep TState Value → Value
  | .done v => .tuple #[.ofString "done", v]
  | .suspend fs => .tuple #[.ofString "suspend", .int fs.length]

/-- One step of a call of `pt.callInst`'s instance: the instance's `callLevel` frame over `sum`'s. -/
@[dyn_sem PyT.callLevelStep, expose] public def callLevelStep (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let object := Value.builtin .object
    let ns ← PyPure.allocDict
    PyNew.dictSetNew ns (Value.ofString "__call__") (.builtin .sum) none fun _ => pure false
    let c ← PyPure.allocObj (.builtin .type) (.cls
      { name := "C", qualname := "C", «module» := "m", bases := #[object], mro := .c3 #[object],
        ns, base := object, solidBase := object })
    let inst ← PyReads.allocInstance c .plain #[] #[]
    pure (showStep (← Proto.callResumable (S := TState) 5 inst (.tuple #[]) (← PyPure.allocDict) []))
    : PyM σ .writes true Value)

/-- One step of a call through `callResumable`, as `py.call` makes it, of a C type `A` that a piece
makes (`0`), and of an object with opaque state whose class `A`'s `__call__` is `len` (`1`). -/
@[dyn_sem PyT.cTypeStep, expose] public def cTypeStep (k : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRule err #[] (do
    let ns ← PyPure.allocDict
    PyNew.dictSetNew ns (Value.ofString "__call__") (.builtin .len) none fun _ => pure false
    let a ← PyPure.allocObj (.builtin .type) (.cls
      { name := "A", qualname := "A", «module» := "m", bases := #[.builtin .object],
        mro := .c3 #[.builtin .object], ns, base := .builtin .object, solidBase := .builtin .object,
        tpName := some "types.A", cType := true })
    let f ← if k == 0 then pure a else PyPure.allocObj a (.opaque "a" #[])
    pure (showStep (← Proto.callResumable (S := TState) 5 f (.tuple #[]) (← PyPure.allocDict) []))
    : PyM σ .writes true Value)

/-- The values that a frame of `py.call`'s loop state holds. -/
public def frameValues : PyLoopState Value → List Value
  | .ops (.typeNew cls args kwargs) => [cls, args, kwargs]
  | .ops (.typeInit obj) => [obj]
  | .ops .callLevel => []
  | .library (.collect (.list self it)) => [self, it]
  | .library (.collect (.tuple cls acc it)) => [cls, acc, it]
  | .library (.collect (.set self it)) => [self, it]
  | .library (.collect (.frozenset self it)) => [self, it]
  | .library (.collect (.dictKeys self other it kwargs acc)) => [self, other, it, kwargs, acc]
  | .library (.collect (.dictKeysList self other keys kwargs _)) => [self, other, keys, kwargs]
  | .library (.collect (.dictPairs self it kwargs _ inner)) =>
    [self, it, kwargs] ++ (inner.map fun (p, got) => [p, got]).getD []
  | .library (.collect (.bytes cls acc it)) => [cls, acc, it]
  | .library (.anyAll _ it) => [it]
  | .library (.sum it _) => [it]
  | .library (.minMax _ it key dflt best pending) =>
    [it] ++ key.toList ++ dflt.toList ++ (best.map fun (a, b) => [a, b]).getD [] ++ pending.toList
  | .library (.strJoin sep acc it) => [sep, acc, it]
  | .library (.listScan s) => [s.self, s.value]
  | .library (.sortKeys s _) => [s.self, s.items, s.keys, s.result] ++ s.key.toList
  | .library (.sortedCollect acc it kwargs) => [acc, it, kwargs]
  | .library (.fromKeys s) => [s.d, s.it, s.value]
  | .library (.setWalk s) => [s.self, s.target, s.so, s.it] ++ s.rest
  | .modules (.make _) => []

/-- A call of each container constructor over an iterator that gives one item per activation
(`iter(li.__next__, 99)` over a list iterator `li`), resumed until it ends: for each, the number
of activations, and whether a frame or the result held a value of the internal kind `.tpNew`. -/
public def tpNewNoLeakM : PyM σ .writes true Value := do
  -- A value of the kind `.tpNew`, also inside a tuple or a list, one level down.
  let isTpNew (v : Value) : PyM σ .writes true Bool := do
    let one (w : Value) : PyM σ .writes true Bool := do
      return (← PyPure.immViewAll w) matches some (.bound _ _ _ .tpNew)
    if ← one v then return true
    let inner ← match ← PyPure.immViewAll v with
      | some (.tuple xs) => pure xs
      | _ => pure ((← Proto.listOf? (m := PyM σ .writes true) v).getD #[])
    inner.anyM one
  -- A user subclass of `tuple`, whose call goes through `type.__call__`'s `typeNew` frame.
  let tup := Value.builtin .tuple
  let sub ← PyPure.allocObj (.builtin .type) (.cls
    { name := "T", qualname := "T", «module» := "m", bases := #[tup],
      mro := .c3 #[tup, .builtin .object], ns := ← PyPure.allocDict, base := tup, solidBase := tup })
  let mut out : Array Value := #[]
  for t in [Value.builtin .tuple, .builtin .frozenset, .builtin .bytes, .builtin .list,
      .builtin .set, sub] do
    let li ← Proto.getIter (m := PyM σ .writes true) (← intList [65, 66, 67])
    let nxt ← Proto.getAttr (m := PyM σ .writes true) li "__next__"
    let cit ← Proto.newIter (m := PyM σ .writes true) .callable_iterator (.callable nxt (.int 99))
    let kw ← PyPure.allocDict
    let mut saved : List (PyLoopState Value) := []
    let mut steps := 0
    let mut leaked := false
    let mut done := false
    for _ in [0:20] do
      if done then break
      steps := steps + 1
      match ← Proto.callResumable (S := PyLoopState Value) 5 t (.tuple #[cit]) kw saved with
      | .done v =>
        leaked := leaked || (← isTpNew v)
        done := true
      | .suspend fs =>
        for fr in fs do
          for v in frameValues fr do leaked := leaked || (← isTpNew v)
        saved := fs
    out := out.push (.tuple #[.int steps, .bool leaked])
  pure (.tuple out)

@[dyn_sem PyT.tpNewNoLeak, expose]
public def tpNewNoLeak (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] tpNewNoLeakM

/-- `l.sort()` on the list `xs`, and the list after it. -/
public def sortedItems (xs : Array Value) : PyM σ .writes true Value := do
  let l ← PyPure.allocList xs
  discard <| Library.sortBody (m := PyM σ .writes true) l (.tuple #[]) (← PyPure.allocDict)
  let some ys ← Proto.listOf? (m := PyM σ .writes true) l | pure (.ofString "not a list")
  pure (.tuple ys)

/-- `[3, 1, True, 2, 1.0].sort()`: the fast path, stable among the equal keys. -/
@[dyn_sem PyT.sortInts, expose] public def sortInts (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (sortedItems #[.int 3, .int 1, .bool true, .int 2, .float 0x3FF0000000000000])

/-- `[2.0, nan, 1.0].sort()`: a NaN takes CPython's port, which keeps the list as it is. -/
@[dyn_sem PyT.sortNaN, expose] public def sortNaN (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[]
    (sortedItems #[.float 0x4000000000000000, .float 0x7FF8000000000000, .float 0x3FF0000000000000])

/-- `str.maketrans('ab', 'cd', 'e')` and `str.maketrans({'a': 1, 98: 'x'})`, as the pairs of the
two dicts. -/
@[dyn_sem PyT.maketransRule, expose]
public def maketransRule (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let pairs (d : Value) : PyM σ .writes true Value := do
      pure (.tuple ((← PyReads.dictEntries d).map fun (k, v, _) => .tuple #[k, v]))
    let a ← Library.maketransFn (m := PyM σ .writes true) .none
      (.tuple #[.ofString "ab", .ofString "cd", .ofString "e"]) (← PyPure.allocDict)
    let d ← PyPure.allocDict
    PyNew.dictSetNew d (Value.ofString "a") (.int 1) none fun _ => pure false
    PyNew.dictSetNew d (.int 98) (.ofString "x") none fun _ => pure false
    let b ← Library.maketransFn (m := PyM σ .writes true) .none (.tuple #[d]) (← PyPure.allocDict)
    pure (.tuple #[← pairs a, ← pairs b]))

/-- `UnicodeDecodeError('utf-8', bytearray(), 0, 1, 'r')`: a bytes-like object other than `bytes`
stops with a gap. -/
@[dyn_sem PyT.decodeBytearray, expose]
public def decodeBytearray (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    let e ← PyReads.allocInstance (.builtin .UnicodeDecodeError) (.exc #[]) #[] #[]
    let ba ← PyReads.allocInstance (.builtin .bytearray) .plain #[] #[]
    Library.unicodeErrorInit (m := PyM σ .writes true) true e
      (.tuple #[.ofString "utf-8", ba, .int 0, .int 1, .ofString "r"]) (← PyPure.allocDict))

/-- `'ΑΣ'.lower()`, with the final sigma. -/
@[dyn_sem PyT.strLowerSigma, expose]
public def strLowerSigma (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (do
    Library.textMethod (m := PyM σ .writes true) Library.Signatures.str_lower Library.Unicode.lower
      (.ofString "ΑΣ") (.tuple #[]) (← PyPure.allocDict))

/-- `callResumable` with saved frames resumes the frame's machine with no dispatch of the callee
(here `None`). -/
public def resumeDirectM : PyM σ .writes true Value := do
  let kw ← PyPure.allocDict
  let r1 ← Proto.callResumable (S := TState) 5 .none (.tuple #[]) kw [.count 2]
  let r2 ← Proto.callResumable (S := TState) 5 .none (.tuple #[]) kw [.count 3]
  pure (.tuple #[showStep r1, showStep r2])

@[dyn_sem PyT.resumeDirect, expose]
public def resumeDirect (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] resumeDirectM

/-- A `typeInit` frame with no inner frame doesn't fit, and stops with a gap. -/
public def resumeNoFitM : PyM σ .writes true Value := do
  discard <| Proto.opsResume (S := TState) (.typeInit (.int 1)) []
  pure .none

@[dyn_sem PyT.resumeNoFit, expose]
public def resumeNoFit (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] resumeNoFitM

end

public section
-- The compiler specializes every piece's step machines into `py.call`'s implementation, which
-- takes more than the default budget.
set_option maxHeartbeats 1000000 in
#dyn_sem_table PyTSem for PyT (world := World)
end

/-- The declared effects of `PyT`'s instructions. -/
def ptEffect : String → Effects.Level
  | "pt.callNew" => .calls
  | "pt.raiseIn" => .writes
  | "pt.reclass" | "pt.readClass" => .writes
  | "pt.classOfNew" | "pt.dictWalkSub" => .reads
  | "pt.nativeWrite" | "pt.moduleWrite" | "pt.immutableWrite" | "pt.mroChecks" | "pt.strSubArg" | "pt.mkSubInst" | "pt.mkExc" | "pt.subclassCases" | "pt.buildClassName" | "pt.dictOrSub" | "pt.kwargsStrSub" | "pt.mergeKwargsOrder" => .writes
  | "pt.probeCase" => .reads
  | "pt.requireIn" => .writes
  | "pt.importGaps" => .writes
  | "pt.groupLenHint" => .writes
  | "pt.eqVal" => .calls
  | "pt.setAny" => .writes
  | "pt.dictPrims" | "pt.setPrims" | "pt.slotInexact" | "pt.popInexact" | "pt.listPrims"
  | "pt.newPrims" | "pt.bindCase" | "pt.setExactCase" => .reads
  | "pt.oldPrims" | "pt.frozenSeal" | "pt.nativeDepth" | "pt.nativeGapped" | "pt.nextView" | "pt.setUpdateSub" | "pt.classDescr" | "pt.startCheck" | "pt.hooks" | "pt.partHooks" | "pt.staticDescr" | "pt.heapAttrs" | "pt.dictProxyCase" | "pt.viewOps" | "pt.viewBare" | "pt.cTypeStep" | "pt.stubHooks" | "pt.stubIssubclass" => .writes
  | "pt.sequenceCheckProxy" => .writes
  | "pt.callableOpaque" | "pt.callableTpNew" => .reads
  | "pt.frozenOr" | "pt.frozenAdd" | "pt.objPrims" | "pt.mroWritesNew" | "pt.mroWrites" | "pt.mroWriteOld" | "pt.classLinks" | "pt.basesPrims" | "pt.resetReads" | "pt.baseReads" | "pt.walkCaps" | "pt.walkChoice" => .writes
  | "pt.frozenWalk" | "pt.frozenMerge" | "pt.subclassOps" => .calls
  | "pt.subclassContainers" | "pt.seqSlotSub" | "pt.seqSlotCleared" | "pt.strSetSubOps" | "pt.callInst" | "pt.callLevelStep" | "pt.resumeCase" | "pt.resumeDirect" | "pt.resumeNoFit"
  | "pt.foreignIter" | "pt.foreignLen" | "pt.strSubIter" | "pt.iterBounds" | "pt.zipNext"
  | "pt.enumNext" | "pt.revNext" | "pt.listRevNext" | "pt.dictRevNext" | "pt.startZero"
  | "pt.staleSlice" | "pt.tpNewNoLeak" | "pt.sortInts" | "pt.sortNaN" | "pt.strLowerSigma"
  | "pt.maketransRule" | "pt.decodeBytearray" => .writes
  | _ => .pure

/-- The tags of `PyLang` in `PyTSem`. -/
def ptTags (σ : Type) [Store σ] : @Tags σ _ ⟨PyTSem.interp σ⟩ :=
  letI : Decode σ := ⟨PyTSem.interp σ⟩
  ⟨⟨PyTSem.T.py.Value, rfl⟩, ⟨Ty.ref PyTSem.T.py.Value, rfl⟩,
    ⟨PyTSem.T.base.Except PyTSem.T.py.Value PyTSem.T.py.Value, rfl⟩, ⟨PyTSem.T.py.CellObj, rfl⟩,
    [PyTSem.T.py.Value]⟩

/--
error: #py_rule_theorems: the rule of pt.direct is not a `runRule`, `runTotal`, `runRuleFree`, `runTotalFree`, `runRuleIf`, `runLoop` or `runLoopFree` wrapper at an effect no higher than its declared one, whose results and exits hold no ref and whose handles are `regionHandle`s of regions whose parameters hold no ref, and has no lemmas StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.okOf.pt.direct and StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.certOf.pt.direct, and is not proved from its parts (`py_within`, which proves `writes`)
---
error: #py_rule_theorems: the rule of pt.tooHigh is not a `runRule`, `runTotal`, `runRuleFree`, `runTotalFree`, `runRuleIf`, `runLoop` or `runLoopFree` wrapper at an effect no higher than its declared one, whose results and exits hold no ref and whose handles are `regionHandle`s of regions whose parameters hold no ref, and has no lemmas StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.okOf.pt.tooHigh and StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.certOf.pt.tooHigh, and is not proved from its parts (`py_within`, which proves `writes`)
---
error: #py_rule_theorems: the rule of pt.reclass is not a `runRule`, `runTotal`, `runRuleFree`, `runTotalFree`, `runRuleIf`, `runLoop` or `runLoopFree` wrapper at an effect no higher than its declared one, whose results and exits hold no ref and whose handles are `regionHandle`s of regions whose parameters hold no ref, and has no lemmas StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.okOf.pt.reclass and StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.certOf.pt.reclass, and is not proved from its parts (`py_within`, which proves `writes`)
---
error: #py_rule_theorems: the rule of pt.regionCell is not a `runRule`, `runTotal`, `runRuleFree`, `runTotalFree`, `runRuleIf`, `runLoop` or `runLoopFree` wrapper at an effect no higher than its declared one, whose results and exits hold no ref and whose handles are `regionHandle`s of regions whose parameters hold no ref, and has no lemmas StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.okOf.pt.regionCell and StrataPython.Dyn.Sem.RuleTheoremsTest.PyTSem.certOf.pt.regionCell, and is not proved from its parts (`py_within`, which proves `writes`)
-/
#guard_msgs in
#py_rule_theorems PyTSem for PyT (effects := ptEffect) (tags := ptTags)

-- `#py_part_writers` passes on a table whose rules write `Depth` only through the trusted primitives
-- (`PartWritersTest` has the writes it rejects).
#guard_msgs in
#py_part_writers PyTSem (lang := PyLang)
  (forbidden := [World.instHasPart_depth, PyLang.depth, World.mk])
  (trusted := [Prim.bracketed, Prim.callClosureT, Prim.withDepth, Prim.withPyDepth, Prim.depthGet,
    World.instHasPart_depth, World.instHasPart_store, World.instHasPart_modules,
    World.instHasPart_handled, World.instHasPart_guard, World.instHasPart_out])

-- The other rules got their theorems: within their effects, and satisfying every spec that has the
-- laws.
example : ImplWithin PyTSem.interp .pure PyTSem.impl.pt.setOld := PyTSem.ok.pt.setOld
example : ImplOK PyTSem.interp ptTags .pure PyTSem.impl.pt.setOld := PyTSem.implOK.pt.setOld
example : ImplWithin PyTSem.interp .calls PyTSem.impl.pt.eqVal := PyTSem.ok.pt.eqVal
example : ImplOK PyTSem.interp ptTags .calls PyTSem.impl.pt.eqVal := PyTSem.implOK.pt.eqVal
example : ImplWithin PyTSem.interp .writes PyTSem.impl.pt.setAny := PyTSem.ok.pt.setAny
example : ImplWithin PyTSem.interp .writes PyTSem.impl.pt.readClass := PyTSem.ok.pt.readClass
example : ImplOK PyTSem.interp ptTags .writes PyTSem.impl.pt.setAny := PyTSem.implOK.pt.setAny
example : ImplOK PyTSem.interp ptTags .pure PyTSem.impl.pt.regionValue :=
  PyTSem.implOK.pt.regionValue
example : ImplOK PyTSem.interp ptTags .pure PyTSem.impl.pt.regionArity :=
  PyTSem.implOK.pt.regionArity
example : ImplWithin PyTSem.interp .pure PyTSem.impl.pt.good := PyTSem.ok.pt.good
example : ImplOK PyTSem.interp ptTags .pure PyTSem.impl.pt.good := PyTSem.implOK.pt.good
example : ImplWithin PyTSem.interp .calls PyTSem.impl.pt.callNew := PyTSem.ok.pt.callNew
example : ImplOK PyTSem.interp ptTags .calls PyTSem.impl.pt.callNew := PyTSem.implOK.pt.callNew
example : ImplWithin PyTSem.interp .writes PyTSem.impl.pt.raiseIn := PyTSem.ok.pt.raiseIn
example : ImplOK PyTSem.interp ptTags .writes PyTSem.impl.pt.raiseIn := PyTSem.implOK.pt.raiseIn
example : ImplWithin PyTSem.interp .reads PyTSem.impl.pt.classOfNew := PyTSem.ok.pt.classOfNew
example : ImplOK PyTSem.interp ptTags .reads PyTSem.impl.pt.classOfNew := PyTSem.implOK.pt.classOfNew

/-- Run `@m.main` of the module `text`, with the oracle `oracle` for its choices, and print its
result or its fault; with `excDetail`, an exception's class, arguments and context instead of its
object. -/
def runText (text : String) (excDetail : Bool) (oracle : Nat → Nat := fun _ => 0) : IO Unit := do
  match ← Module.read PyT.env text "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m =>
    let o := runModule PyTSem.model m (.str (.str .base "m") "main") #[] 1000 oracle
    match o.result, o.read? Value with
    | .ok _, some (.obj id) =>
      if !excDetail then IO.println (reprStr (Value.obj id)) else
      match o.snapshot.world.store.get? id with
      | some { cls, payload := .exc e, .. } =>
        IO.println s!"exception {reprStr cls} {reprStr e.args} context {reprStr e.context}"
      | _ => IO.println s!"object {id}"
    | .ok _, some v => IO.println (reprStr v)
    | .ok _, none => IO.println "a result that is not a value"
    | .fault f, _ => IO.println s!"fault: {repr f}"

/-- Run `@m.main`, whose body ends with `%v.0`, with the oracle `oracle` for its choices, and
print its result, or the class, arguments and context of the exception it raises, or its fault. -/
def runWith (oracle : Nat → Nat) (body : String) : IO Unit :=
  runText s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}" true oracle

/-- `runWith` with the oracle that answers `0` to every choice. -/
def run (body : String) : IO Unit := runWith (fun _ => 0) body

/-- Run `@m.main` of the module `text` and print its result or its fault. -/
def runModule' (text : String) : IO Unit := runText text false

end StrataPython.Dyn.Sem.RuleTheoremsTest
