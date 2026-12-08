/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Builtins.Classes

set_option autoImplicit false

/-!
# Writes to a class's `__bases__`

Generic over the record, CPython 3.12's `type_set_bases`, which `type.__setattr__` runs for a
write `C.__bases__ = v` through `type`'s own `__bases__` descriptor (`Proto.typeSetAttr`, which
also refuses an immutable type and a deletion, as `check_set_special_type_attr` does). `typeSetBases`
checks `v` in CPython's order, with CPython's `TypeError`s: a non-empty tuple of classes, no
inheritance cycle, `best_base`'s checks of each base, and `compatible_for_assignment`'s layout
check. A write that passes every check sets the class's bases, then its MRO (a metaclass's own
`mro()`, else C3's order), then its links under the new bases. When the MRO's computation raises,
the class gets its old bases back.

`typeSetBases` stops with a gap where the model doesn't follow the write:
- a class whose own `mro()` call at its creation is still running, or raised;
- a base of a class whose own `mro()` call at its creation is still running;
- a class that a running write to `__bases__` holds, or that is in the MRO of a new base of one;
- a tuple subclass instance as `v`;
- a chain of bases longer than the model follows;
- a class in the old or the new MRO whose layout facts the model doesn't know: a built-in type
  other than `object`, or a class of a model of a module (`modelClassWith`);
- a base whose metaclass is not a base class of the class's own;
- an instance dict from a base other than the best base;
- a write that changes the classes with slots of their own in the MRO;
- a class with subclasses;
- a metaclass's own `mro()` for new bases without a C3 order, or one whose result `acceptMro`
  doesn't follow, and a metaclass whose `mro` entry `mroRebindGap` doesn't follow;
- C3's `TypeError` for new bases without a C3 order, when the metaclass of a class that it names
  has its own hooks, which CPython runs to build the message (`c3Raise`'s `c3HooksGap`);
- a write after which the model would find another `__new__` than the one that CPython's `tp_new`
  runs;
- a class of the new MRO whose namespace has a key whose type isn't `str` (`nsKeysGap`).

While the write runs, the creation of a class over the class (`typeNew`) and of an instance of it
(`tpNewOf`) stop with a gap too, and so does a write to a special name of the class.

The metaclass's own `mro()`, which runs during the write, may give the class CPython's method-cache
tag through its new bases only, while the class's lookups walk its old MRO. CPython's write to a
class of that old MRO may then not reach the class's cache entries. So each class of the old MRO
after the class counts a cache cut (`classCountCacheCut`) while the `__bases__` write runs, and
every write to its namespace gaps (`Proto.cacheCutGap`). A write's cuts end when that write
succeeds, since CPython then clears the class's tag, and stay for good when it raised after the
metaclass's own `mro()` ran.
-/

namespace StrataPython.Dyn.Sem.Builtins

open Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- How many classes `baseChainHas` and `layoutRoot` follow along a chain of `tp_base`s. -/
def baseChainFuel : Nat := 1000

/-- Whether the class `c` is one of `xs`, by identity. -/
def holdsClass [PyPure m V] (c : V) (xs : Array V) : m Bool := do
  for x in xs do
    if ← isOp x c then return true
  return false

/-- The MRO of the class `c`, the class first, as CPython's `tp_mro` holds it: a built-in type's,
or a class object's stored one; `none` while the class's `mro()` hasn't returned, after it raised,
and for a value that is not a class. -/
def mroRaw? [PyReads m V] (c : V) : m (Option (Array V)) := do
  let some cd ← classData? c | mroOf c
  match cd.mro with
  | .c3 t | .custom t | .reset t => pure (some (#[c] ++ t))
  | .readying | .failed => pure none

/-- CPython's `type_is_subtype_base_chain(a, c)` for a class object `c`: whether `c` is `a` or a
class of `a`'s chain of `tp_base`s, each the `bestBase` of the bases of the one before. The chain
ends at the first built-in type, which `c` is not. -/
def baseChainHas [PyReads m V] (c : V) : Nat → V → m Bool
  | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
  | n + 1, a => do
    if ← isOp a c then return true
    let some cd ← classData? a | return false
    baseChainHas c n (← bestBase cd.bases)

/-- The MRO of the new base `b`, the base first; a gap while its `mro()` hasn't returned, and after
it raised. -/
def newBaseMro [PyReads m V] (b : V) : m (Array V) := do
  if let some cd ← classData? b then
    match cd.mro with
    | .c3 t | .custom t => return #[b] ++ t
    | .readying =>
      PyPure.gap "a __bases__ write with a new base whose mro() has not returned yet is not modelled yet"
    | .failed => PyPure.gap "a __bases__ write with a new base whose mro() raised is not modelled yet"
    | .reset _ =>
      PyPure.gap "a __bases__ write with a new base that a running __bases__ write holds is not modelled yet"
  let some mro ← mroOf b | PyPure.modelInvariant "a new base that is not a class"
  return mro

/-- A gap unless the model knows, for every class of `mro`, the layout facts that
`compatible_for_assignment` reads: the class is `object`, or a class object that `type.__new__`
made over such classes (its `weakrefs` is set). -/
def checkLayoutKnown [PyReads m V] (mro : Array V) : m Unit := do
  -- A built-in type other than `object` is named before the classes over it, whose layout facts
  -- the model doesn't know either.
  for k in mro do
    if let some (.builtin b) ← PyPure.immView k then
      if b != .object then
        PyPure.gap s!"a __bases__ write with the built-in base {b.info.name} is not modelled yet"
  for k in mro do
    match ← PyPure.immView k with
    | some (.builtin _) => pure ()
    | some _ => PyPure.modelInvariant "a class in an MRO that is not a class"
    | none =>
      let some cd ← classData? k | PyPure.modelInvariant "a class in an MRO that is not a class"
      if cd.weakrefs.isNone then
        PyPure.gap s!"a __bases__ write over the class {cd.name}, whose layout the model doesn't know, is not modelled yet"

/-- Whether the instances of the class `c` have a `__dict__`, and whether they take weak
references: neither for `object`. A class whose weak-reference flag the model doesn't know gaps. -/
def layoutFlags [PyReads m V] (c : V) : m (Bool × Bool) := do
  if (← PyPure.immView c) matches some (.builtin .object) then return (false, false)
  let some cd ← classData? c | PyPure.modelInvariant "the layout of a value that is not a class"
  match cd.weakrefs with
  | some w => pure (cd.instanceDict, w)
  | none =>
    PyPure.gap "a __bases__ write whose layout check reads an unknown weak-reference flag is not modelled yet"

/-- The class where `compatible_for_assignment`'s loop over `compatible_with_tp_base` stops, from
the class `t`: it steps to the `tp_base` while that is a class object, `t` has no slots of its own,
and the two have the same instance-dict and weak-reference facts. -/
def layoutRoot [PyReads m V] : Nat → V → m V
  | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
  | n + 1, t => do
    let some cd ← classData? t | return t
    let p ← bestBase cd.bases
    if (← classData? p).isNone || !cd.slots.isEmpty then return t
    if (← layoutFlags t) != (← layoutFlags p) then return t
    layoutRoot n p

/-- **CPython's `compatible_for_assignment(oldBase, newBase, "__bases__")`**, for classes whose
layout facts the model knows (`checkLayoutKnown`): a `TypeError` when one of the two is `object`
and the other is not (their `tp_free` differs), and when their instances have different layouts. -/
def checkLayoutCompatible [PyReads m V] (oldBase newBase : V) : m Unit := do
  let oldObject := (← PyPure.immView oldBase) matches some (.builtin .object)
  let newObject := (← PyPure.immView newBase) matches some (.builtin .object)
  -- Every class object has the GC's `tp_free`, and `object` doesn't.
  if oldObject != newObject then
    raiseBuiltin "TypeError"
      s!"__bases__ assignment: '{← classTpName newBase}' deallocator differs from '{← classTpName oldBase}'"
  if oldObject then return
  let differs : m Unit := do
    raiseBuiltin "TypeError"
      s!"__bases__ assignment: '{← classTpName newBase}' object layout differs from '{← classTpName oldBase}'"
  let nb ← layoutRoot baseChainFuel newBase
  let ob ← layoutRoot baseChainFuel oldBase
  if !(← isOp nb ob) then
    let some nbd ← classData? nb | PyPure.modelInvariant "a layout root that is not a class object"
    let some obd ← classData? ob | PyPure.modelInvariant "a layout root that is not a class object"
    -- `same_slots_added`, after the two `tp_base`s.
    if !(← isOp (← bestBase nbd.bases) (← bestBase obd.bases)) || nbd.slots != obd.slots then
      differs
  -- `Py_TPFLAGS_PREHEADER`: an instance dict and weak references that CPython keeps before the
  -- object.
  if (← layoutFlags oldBase) != (← layoutFlags newBase) then differs

/-- Whether the MROs `a` and `b` hold the same classes with slots of their own, in the same order. -/
def sameSlotted [PyReads m V] (a b : Array V) : m Bool := do
  let slotted (mro : Array V) : m (Array V) := mro.filterM fun k => do
    pure <| match ← classData? k with
      | some cd => !cd.slots.isEmpty
      | none => false
  let xs ← slotted a
  let ys ← slotted b
  if xs.size != ys.size then return false
  for (x, y) in xs.zip ys do
    if !(← isOp x y) then return false
  return true

/-- Whether the first `__new__` along `mro` is a built-in type's own (`tp_new_wrapper`), for which
`update_one_slot` keeps the class's `tp_new`, rather than a Python-level one (`slot_tp_new`). -/
def firstNewIsBuiltin [PyReads m V] (mro : Array V) : m Bool := do
  let some f ← lookupMro mro.toList "__new__" | PyPure.modelInvariant "an MRO without __new__"
  return (← PyPure.immView f) matches some (.bound _ _ "__new__" _)

/-- Whether two `tp_new`s are the same function: both `slot_tp_new`, or the same built-in type's. -/
def sameTpNew : TpNew V → TpNew V → Bool
  | .slot _, .slot _ => true
  | .builtin a, .builtin b => a == b
  | .slot _, .builtin _ | .builtin _, .slot _ => false

/-- A gap when a class of `mro` has a namespace key whose type isn't `str`, such as an instance of a
`str` subclass. After a write to a class's `__bases__`, CPython's `update_all_slots` looks up the
name of each type slot along the class's new MRO, and a lookup in such a namespace may run the key's
own `__eq__`. -/
def nsKeysGap [PyReads m V] (mro : Array V) : m Unit := do
  for k in mro do
    if let some kd ← classData? k then
      if !(← allStrKeys (← PyReads.dictEntries kd.ns)) then
        PyPure.gap "a __bases__ write whose new MRO has a namespace key whose type isn't str is not modelled yet"

/-- The new MRO after the class `c`, whose metaclass is `mcls` with the `mro` entry `own`
(`ownMro?`, which the write looks up once), as `mro_internal` computes it from `c3`, C3's order of
the new bases: the metaclass's own `mro()` (`customMro`), else C3's order, with C3's `TypeError`.
Nothing is written. -/
def newMroOf [PyCalls m V] (c mcls : V) (own : Option V) (c3 : Except (C3Failure V) (Array V)) :
    m (ClassMro V) := do
  match own, c3 with
  | none, .ok t => return .c3 t
  | none, .error f => c3Raise f
  | some f, .ok t => customMro f c mcls t
  -- C3's `TypeError` comes only from `type.mro`, which the class's `mro()` may never call.
  | some _, .error _ =>
    PyPure.gap "a metaclass's own mro() for bases without a C3 order is not modelled yet"

/-- **A write `cls.__bases__ = v` through `type`'s own `__bases__` descriptor**, CPython's
`type_set_bases` after `check_set_special_type_attr`, with the class `cls` as `self` and `v` as
the one item of `args`. It raises CPython's `TypeError`s of the checks of `v`, in CPython's order.
When every check passes, it sets the class's bases, MRO and links. It stops with the model's gaps
where the model doesn't follow the write. -/
def typeSetBases [PyWrites m V] (self args _kwargs : V) : m V := do
  let #[v] ← tupleItems args | PyPure.modelInvariant "a __bases__ write without exactly one value"
  let some cd ← classData? self |
    PyPure.modelInvariant "a __bases__ write to a value that is not a class object"
  -- A class whose MRO is not finished, or that a running write holds or counts, gaps.
  match cd.mro with
  | .c3 _ | .custom _ => pure ()
  | .readying =>
    PyPure.gap "a __bases__ write to a class whose mro() has not returned yet is not modelled yet"
  | .failed => PyPure.gap "a __bases__ write to a class whose mro() raised is not modelled yet"
  | .reset _ =>
    PyPure.gap "a __bases__ write to a class that a running __bases__ write holds is not modelled yet"
  if cd.basesWrite.isSome then
    PyPure.gap "a __bases__ write to a class that a running __bases__ write holds is not modelled yet"
  if cd.newBaseOf > 0 then
    PyPure.gap "a __bases__ write to a class in the MRO of a new base of a running __bases__ write is not modelled yet"
  -- `PyTuple_Check`, which a tuple subclass instance passes.
  let bases ← match ← PyPure.immView v with
    | some (.tuple xs) => pure xs
    | some _ =>
      raiseBuiltin "TypeError" s!"can only assign tuple to {← classTpName self}.__bases__, not {← typeName v}"
    | none =>
      if ← isSubclass (← PyReads.classOf v) (PyPure.imm (m := m) (.builtin .tuple)) then
        PyPure.gap "a __bases__ write of an instance of a subclass of tuple is not modelled yet"
      raiseBuiltin "TypeError" s!"can only assign tuple to {← classTpName self}.__bases__, not {← typeName v}"
  if bases.isEmpty then
    raiseBuiltin "TypeError" s!"can only assign non-empty tuple to {← classTpName self}.__bases__, not ()"
  -- Each item in turn: a class, then no inheritance cycle.
  for b in bases do
    if !(← isType b) then
      raiseBuiltin "TypeError" s!"{← classTpName self}.__bases__ must be tuple of classes, not '{← typeName b}'"
    if let some bd ← classData? b then
      if bd.basesWrite.isSome then
        PyPure.gap "a __bases__ write with a new base that a running __bases__ write holds is not modelled yet"
    -- `PyType_IsSubtype(base, cls)` by the base's `tp_mro`, then the chain of its `tp_base`s.
    if let some mro ← mroRaw? b then
      if ← holdsClass self mro then raiseBuiltin "TypeError" "a __bases__ item causes an inheritance cycle"
    if ← baseChainHas self baseChainFuel b then
      raiseBuiltin "TypeError" "a __bases__ item causes an inheritance cycle"
  -- `best_base`'s checks of each base, as `type.__new__` makes them.
  for i in [:bases.size] do
    checkBaseAt bases i
  let newBase ← bestBase bases
  -- The facts that the layout check reads: the model knows them for every class of the old MRO
  -- and of the new bases' MROs.
  let oldMro := #[self] ++ (← cd.mro.tailOrGap)
  checkLayoutKnown oldMro
  let mut newMros : Array (Array V) := #[]
  for b in bases do
    let mro ← newBaseMro b
    checkLayoutKnown mro
    newMros := newMros.push mro
  -- Class creation relies on a metaclass that derives from every base's.
  let mcls ← PyReads.classOf self
  for b in bases do
    if !(← isSubclass mcls (← PyReads.classOf b)) then
      PyPure.gap "a __bases__ write with a new base whose metaclass is not a base class of the class's metaclass is not modelled yet"
  -- A class without an instance dict whose new bases bring one from a base other than the best
  -- base, which `type.__new__` doesn't follow either.
  if !cd.instanceDict && !(← instanceDictOf newBase) then
    for b in bases do
      if !(← isOp b newBase) && (← instanceDictOf b) then
        PyPure.gap "a __bases__ write that brings an instance dict from a base other than the best base is not modelled yet"
  checkLayoutCompatible (← bestBase cd.bases) newBase
  -- The classes with slots of their own after the class must stay the same. The new MRO holds the
  -- classes of C3's order (a metaclass's own `mro()` may order them otherwise), so the same classes
  -- in the same order are enough. When C3 has no order, the new MRO raises or gaps below.
  let c3 ← c3Order bases
  if let .ok t := c3 then
    if !(← sameSlotted (oldMro.extract 1 oldMro.size) t) then
      PyPure.gap "a __bases__ write that changes the classes with slots of their own in the MRO is not modelled yet"
  -- Every class that the model makes is linked under its bases, and the recomputation of the
  -- subclasses' MROs is not modelled yet.
  if !cd.subclasses.isEmpty then
    PyPure.gap "a __bases__ write on a class with subclasses is not modelled yet"
  -- A new class over this one is linked under it only after its `mro()` (`typeNew`).
  if cd.readyingSubclasses > 0 then
    PyPure.gap "a __bases__ write to a base of a class whose mro() has not returned yet is not modelled yet"
  -- The class's `tp_new` before the write, and the kind of the first `__new__` of its MRO.
  let oldNew ← tpNewOf tpNewFuel self
  let oldFirstBuiltin ← firstNewIsBuiltin oldMro
  -- `type_set_bases` sets the new bases before it computes the new MRO, which a metaclass's own
  -- `mro()` sees. While the write runs, it holds the class and counts the classes of the new
  -- bases' MROs, so that a write inside that `mro()` which would change them gaps.
  let mut based : Array V := #[]
  for mro in newMros do
    for k in mro do
      if (← classData? k).isSome then based := based.push k
  for k in based do PyWrites.classCountNewBase k true
  PyWrites.classSetBases self bases
  PyWrites.classMarkWrite self (some self)
  -- `mro_invoke` looks the metaclass's `mro` up once, after the new bases are set; an `mro()` that
  -- deletes itself before it raises still ran.
  let own ← ownMro? mcls
  -- Python code that runs during the write may give the class CPython's method-cache tag through
  -- its new bases, so each class of the old MRO after it counts a cache cut.
  let mut cuts : Array V := #[]
  for k in oldMro.extract 1 oldMro.size do
    if (← classData? k).isSome then cuts := cuts.push k
  for k in cuts do PyWrites.classCountCacheCut k true
  -- With `keepCuts`, the cache cuts stay for good.
  let release (keepCuts : Bool) : m Unit := do
    PyWrites.classMarkWrite self none
    for k in based do PyWrites.classCountNewBase k false
    if !keepCuts then
      for k in cuts do PyWrites.classCountCacheCut k false
  -- `mro_internal`; on an exception the class gets its old bases back, and its MRO never changed.
  -- CPython's `undo` doesn't clear the class's tag, so the cache cuts stay when the metaclass's own
  -- `mro()` ran. Without it, no Python code ran (`c3HooksGap`).
  let newMro ← tryCatch (newMroOf self mcls own c3) fun x => do
    PyWrites.classSetBases self cd.bases
    release own.isSome
    throw x
  -- From here to `release`, nothing raises a Python exception, as in `type_set_bases` after
  -- `mro_internal`: each step only stops with a gap or fails a model invariant, which ends the run,
  -- so no run goes on with the class held or the new bases' classes counted.
  -- `typeNew` makes no class over a class while its write runs.
  if let some { subclasses := ks, .. } ← classData? self then
    if !ks.isEmpty then PyPure.modelInvariant "a subclass made during a __bases__ write"
  -- `type_mro_modified` binds the metaclass's `mro` entry again.
  mroRebindGap mcls
  -- `update_all_slots` looks up each slot's name along the new MRO.
  let newFull := #[self] ++ (← newMro.tailOrGap)
  nsKeysGap newFull
  -- `update_one_slot` keeps the class's `tp_new` when the first `__new__` of the new MRO is a
  -- built-in type's own: a Python-level one before must stay, and the new `tp_base`'s `tp_new`
  -- must be the class's old one, since the model follows that `tp_base`.
  if ← firstNewIsBuiltin newFull then
    if !oldFirstBuiltin || !sameTpNew oldNew (← tpNewOf tpNewFuel newBase) then
      PyPure.gap "a __bases__ write that changes how a class's __new__ is found is not modelled yet"
  PyWrites.classSetMroState self newMro
  -- `remove_all_subclasses`, then `add_all_subclasses`.
  PyWrites.classRelink self cd.bases bases
  -- `mro_internal` clears the class's tag, so no entry that the class cached during the write stays.
  release false
  pure (PyPure.imm (m := m) .none)

end

end

end StrataPython.Dyn.Sem.Builtins
