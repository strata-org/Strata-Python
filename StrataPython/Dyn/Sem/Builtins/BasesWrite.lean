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
check. A write that passes every check sets the class's bases, then computes the new MRO (a
metaclass's own `mro()`, else C3's order) of the class and of each class linked under it, on each
path (CPython's `mro_hierarchy`), then moves the class's links to the new bases and stores the new
MROs. When a computation raises, every new MRO goes, and the class gets its old bases back.

`typeSetBases` stops with a gap where the model doesn't follow the write:
- a class whose own `mro()` call at its creation is still running, or raised;
- a base of a class whose own `mro()` call at its creation is still running;
- a class that a running write to `__bases__` holds, or that is in the MRO of a new base of one;
- a class, or a new base, whose chain of `tp_base`s passes through a class that a running write to
  `__bases__` holds;
- a tuple subclass instance as `v`;
- a chain of bases longer than the model follows;
- a class in the old or the new MRO whose layout facts the model doesn't know: a built-in type
  other than `object`, or a class of a model of a module (`modelClassWith`);
- a base whose metaclass is not a base class of the class's own;
- an instance dict from a base other than the best base;
- a write that changes the classes with slots of their own in the MRO;
- a subclass that another running write to `__bases__` holds or counts, or one of whose bases it
  holds, or that is a base of a class whose own `mro()` call at its creation is still running;
- a subclass that another write to `__bases__` has moved away from the class in whose list of
  subclasses the walk found it;
- a subclass that would keep a stale type slot (CPython's `update_all_slots` doesn't update a slot
  that a class between it and the class defines);
- a class or subclass whose old or new MRO holds a built-in type other than `object`, a class
  that `type.__new__` didn't make, or a built-in type's slot wrapper under a name that two type
  slots share (`checkSlotsFromDicts`);
- a write that succeeds, after which the final MRO of the class or of a subclass holds a class with
  a namespace key whose type isn't `str` (`nsKeysGap`);
- a tree of subclasses deeper, or a walk over them longer, than the model follows;
- a metaclass's own `mro()` for bases without a C3 order (the class's new bases, or a subclass's
  bases under the class's new MRO), or one whose result `acceptMro` doesn't follow, and a
  metaclass whose `mro` entry `mroRebindGap` doesn't follow;
- C3's `TypeError` for bases without a C3 order (the class's new bases, or a subclass's bases
  under the class's new MRO), when the metaclass of a class that it names has its own hooks, which
  CPython runs to build the message (`c3Raise`'s `c3HooksGap`);
- a write after which the model would find, for the class or a subclass, another `__new__` than
  the one that CPython's `tp_new` runs.

While the write runs, the creation of a class over a class that the write holds (the class or a
subclass, `typeNew`) and of an instance of such a class (`tpNewOf`) stop with a gap too, and so do
a lookup on a class that the write has recomputed, and a write to a special name of a class that it
holds, or below which, through the lists of subclasses, it has recomputed an MRO (`Proto.typeSetAttr`;
the class written stays in its old bases' lists while the write runs).

The metaclass's own `mro()`, and the own `mro()` of a subclass's metaclass that the walk calls,
may give a class CPython's method-cache tag through the written class's new bases only, while the
lookups walk the old MROs. CPython's write to a class of the written class's old MRO may then not
reach those cache entries. So each class of the old MRO after the written class counts a cache cut
(`classCountCacheCut`) while the write runs, and every write to a counted class's namespace gaps
(`Proto.cacheCutGap`). A write's cuts end when that write succeeds, since CPython then clears the
tags of the written class and of all its subclasses, and stay for good when it raised after a
metaclass's own `mro()` ran. A recomputed class whose metaclass has its own `mro` loses its own tag
only (`type_mro_modified`), while its subclasses keep theirs. So when it has subclasses, each class
of its old MRO, the class included, counts a cut too. These cuts too end when their write succeeds.
When it raised, they stay for good, unless each direct subclass of the class was recomputed after
the class.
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
class of `a`'s chain of stored `tp_base`s (`ClassObj.base`). The chain
ends at the first built-in type, which `c` is not. -/
def baseChainHas [PyReads m V] (c : V) : Nat → V → m Bool
  | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
  | n + 1, a => do
    if ← isOp a c then return true
    let some cd ← classData? a | return false
    baseChainHas c n cd.base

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
    let p := cd.base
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
    if !(← isOp nbd.base obd.base) || nbd.slots != obd.slots then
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

/-- The special names, of the form `__x__`, that the class `c` defines in its own namespace, added
to `names`, which maps each name to its index: the names that `names` already holds keep theirs,
and each new name gets the next one. -/
def addSpecialNames [PyReads m V] (names : Std.HashMap String Nat) (c : V) :
    m (Std.HashMap String Nat) := do
  let some cd ← classData? c | return names
  let mut names := names
  for (k, _, _) in ← PyReads.dictEntries cd.ns do
    if let some (.str s) ← PyPure.immView k then
      if isSpecialName s.s && !names.contains s.s then names := names.insert s.s names.size
  return names

/-- The first definer of each of the special names `names` along `mro`, with its entry, at the
name's index: the first class whose own namespace has the name. `names` maps its names to the
indices `0` to `names.size - 1`, as `addSpecialNames` keeps them. The walk stops once every name has
a definer. -/
def firstDefiners [PyReads m V] (names : Std.HashMap String Nat) (mro : Array V) :
    m (Array (Option (V × V))) := do
  let mut found : Array (Option (V × V)) := Array.replicate names.size none
  let mut left := names.size
  for k in mro do
    if left == 0 then break
    match ← classData? k with
    | some cd =>
      for (key, v, _) in ← PyReads.dictEntries cd.ns do
        if let some (.str s) ← PyPure.immView key then
          if let some i := names[s.s]? then
            if (found.getD i none).isNone then
              found := found.set! i (some (k, v))
              left := left - 1
    | none =>
      for (n, i) in names do
        if (found.getD i none).isNone then
          if let some v ← lookupOwnK k n (PyPure.imm (m := m) (.str (.ofString n))) then
            found := found.set! i (some (k, v))
            left := left - 1
  return found

/-- CPython's `update_all_slots` doesn't update a subclass's type slot for a special name that a
class between it and the written class defines: a gap unless each of `names` has the same first
definer along the class's MROs `old` and `new`, or the same value there, or no definer along both. -/
def checkSlotsKept [PyReads m V] (names : Std.HashMap String Nat) (old new : Array V) :
    m Unit := do
  if names.isEmpty then return
  let xs ← firstDefiners names old
  let ys ← firstDefiners names new
  for (x, y) in xs.zip ys do
    let same ← match x, y with
      | none, none => pure true
      | some (k, a), some (k', b) =>
        if ← isOp k k' then pure true else pure ((← PyPure.identical a b) matches .yes)
      | _, _ => pure false
    if !same then
      PyPure.gap "a __bases__ write after which a class keeps a stale slot is not modelled yet"

/-- The special names that two type slots share, among the slots that a class over `object` can
fill: `resolve_slotdups` reads both slots' values when a lookup of one of them finds a slot wrapper
of that name. (`__getattribute__`, `__getattr__`, `__setattr__` and `__delattr__` also name
`tp_getattr` and `tp_setattr`, which such a class never fills.) -/
def sharedSlotNames : List String :=
  ["__add__", "__mul__", "__rmul__", "__iadd__", "__imul__", "__len__", "__getitem__",
    "__setitem__", "__delitem__"]

/-- A gap unless every class of `mro` is `object` or a class object that `type.__new__` made over
such classes (its `weakrefs` is set), and no class's dict holds, under one of `sharedSlotNames`, a
slot wrapper of that name (`slotWrapper?`: a built-in type's, or a model class's such as
`types.GenericAlias.__getitem__`). After a write to `__bases__`, CPython's
`update_all_slots` recomputes the two slots of such a name, e.g. `nb_multiply` and `sq_repeat` for
`__mul__`, from both slots' values before the write when a lookup finds such a wrapper
(`resolve_slotdups`). Only without one on the MRO are the new values the ones that the class dicts
along the MRO give, which the model reads. -/
def checkSlotsFromDicts [PyReads m V] (mro : Array V) : m Unit := do
  let msg (n : String) :=
    s!"a __bases__ write that recomputes the type slots of a class whose MRO holds {n} is not modelled yet"
  -- A built-in type other than `object` is named before the classes over it.
  for k in mro do
    if let some (.builtin b) ← PyPure.immView k then
      if b != .object then PyPure.gap (msg b.info.name)
  for k in mro do
    match ← PyPure.immView k with
    | some (.builtin _) => pure ()
    | some _ => PyPure.modelInvariant "a class in an MRO that is not a class"
    | none =>
      let some cd ← classData? k | PyPure.modelInvariant "a class in an MRO that is not a class"
      if cd.weakrefs.isNone then PyPure.gap (msg cd.name)
      for n in sharedSlotNames do
        if let some f ← dictFindStr cd.ns n then
          if let some (_, n', q) ← slotWrapper? f then
            if n' == n then PyPure.gap (msg s!"{q} as {cd.name}.{n}")

/-- The number of slots of the classes `mro`: its instances' layout. -/
def slotTotal [PyReads m V] (mro : Array V) : m Nat :=
  mro.foldlM (init := 0) fun n k => do
    pure <| n + match ← classData? k with
      | some cd => cd.slots.size
      | none => 0

/-- The state that a write to the `__bases__` of a class threads through its walk over the class
and its subclasses (CPython's `mro_hierarchy`): `temp`, each recomputed class with its MRO before
and after, in the order of the visits; `held`, the classes that the write has marked, the class
first; the number of visits; `clearedTags`, each visit at which CPython cleared the visited class's
method-cache tag alone, with the index of its entry in `temp` and the classes that it counts a cache
cut for; and `ranCode`, whether a metaclass's own `mro()` was called. -/
structure BasesWalk (V : Type) where
  temp : Array (V × ClassMro V × ClassMro V) := #[]
  held : Array V := #[]
  visits : Nat := 0
  clearedTags : Array (V × Nat × Array V) := #[]
  ranCode : Bool := false

/-- What a write to the `__bases__` of `root` keeps for its walk: the old bases and `tp_base`, the
classes of the new bases' MROs that it counts, and the classes of the old MRO after `root` that it
counts a cache cut for. -/
structure BasesWrite (V : Type) where
  root : V
  oldBases : Array V
  oldBase : V
  based : Array V
  cuts : Array V

/-- The marks of the classes that a write to `__bases__` holds go, and so do its counts. With
`keepCuts`, the cache cuts of the old MRO after `root` stay for good. -/
def BasesWrite.release [PyWrites m V] (wr : BasesWrite V) (w : BasesWalk V) (keepCuts : Bool) :
    m Unit := do
  for k in w.held do PyWrites.classMarkWrite k none
  for k in wr.based do PyWrites.classCountNewBase k false
  if !keepCuts then
    for k in wr.cuts do PyWrites.classCountCacheCut k false

/-- The cache cuts of the visits that cleared a class's method-cache tag alone go. With `atUndo`,
those of a visit of a class `c` stay for good when a direct subclass of `c` has no entry in `temp`
after that visit's: CPython's undo leaves that subclass's tag valid below `c`, whose own tag is
cleared, so a write to a class of `c`'s old MRO stops at `c` and misses the subclass's cache
entries. -/
def BasesWalk.releaseCleared [PyWrites m V] (w : BasesWalk V) (atUndo : Bool) : m Unit := do
  -- The index of each class's last entry in `temp`.
  let mut last : IdTable V Nat := {}
  if atUndo then
    for h : i in [:w.temp.size] do
      last ← last.set w.temp[i].1 i
  for (c, i, counted) in w.clearedTags do
    let keep ← if !atUndo then pure false else do
      let some cd ← classData? c | PyPure.modelInvariant "a recomputed class that is not a class object"
      cd.subclasses.anyM fun d => do
        match ← last.find? d with
        | some j => pure (j ≤ i)
        | none => pure true
    if !keep then
      for k in counted do PyWrites.classCountCacheCut k false

/-- CPython's `undo` and `bail` after an exception of a write to `__bases__`: each recomputed MRO
goes back, last first, the class gets its old bases back, and the marks and counts go. CPython's
undo clears no method-cache tag, so the cache cuts stay where a metaclass's own `mro()` ran
(`releaseCleared`, and `ranCode` for the cuts of the old MRO after the class). Without one, no Python
code ran during the write (`c3HooksGap`). -/
def BasesWrite.undo [PyWrites m V] (wr : BasesWrite V) (w : BasesWalk V) : m Unit := do
  w.releaseCleared true
  for (k, old, _) in w.temp.reverse do PyWrites.classSetMroState k old
  PyWrites.classSetBases wr.root wr.oldBases wr.oldBase
  wr.release w w.ranCode

/-- The tail of a stored MRO of a class that a write to `__bases__` visits: a class linked under
another is finished. -/
def visitedTail [PyPure m V] : ClassMro V → m (Array V)
  | .c3 t | .custom t | .reset t => pure t
  | .readying | .failed => PyPure.modelInvariant "a linked class whose MRO is not finished"

/-- **CPython's `mro_hierarchy`**: a write to the `__bases__` of `wr.root` recomputes the MRO of
the class `k` (the root itself first), then visits each class linked under `k`, in order.
`names` holds the special names that the classes on the path from the root to `k`, the root
excluded, define, each with its index. At a class whose recomputation a program can observe (a
metaclass's own `mro()`, or bases without a C3 order), the oracle's answer `1` skips it and the
classes under it, as CPython does for a subclass that its collector has already removed. The oracle
chooses at a class that the program can still reach too, where only the answer `0` is CPython's
run: telling the two apart would need a scan of the store. The class gets the state
`reset` with its new MRO; the end of the write installs it. When the computation raises, the write
is undone and the exception raised again. -/
def visitSubclasses [PyWrites m V] (wr : BasesWrite V) :
    Nat → V → Std.HashMap String Nat → BasesWalk V → m (BasesWalk V)
  | 0, _, _, _ =>
    PyPure.gap "a __bases__ write over a deeper tree of subclasses than the model follows"
  | depth + 1, k, names, w => do
    if w.visits ≥ subclassVisitFuel then
      PyPure.gap "a __bases__ write that visits more subclasses than the model follows"
    let mut w := { w with visits := w.visits + 1 }
    let root := wr.root
    let some kd ← classData? k | PyPure.modelInvariant "a linked class that is not a class object"
    let isRoot ← isOp k root
    let ownWrite (d : ClassData V) : m Bool := match d.basesWrite with
      | some r => isOp r root
      | none => pure false
    let mcls ← PyReads.classOf k
    if !isRoot then
      if kd.basesWrite.isSome && !(← ownWrite kd) then
        PyPure.gap "a __bases__ write that recomputes a class that another running __bases__ write holds is not modelled yet"
      if kd.newBaseOf > 0 then
        PyPure.gap "a __bases__ write that recomputes a class in the MRO of a new base of another running __bases__ write is not modelled yet"
      if kd.readyingSubclasses > 0 then
        PyPure.gap "a __bases__ write to a base of a class whose mro() has not returned yet is not modelled yet"
      for b in kd.bases do
        if let some bd ← classData? b then
          if bd.basesWrite.isSome && !(← ownWrite bd) then
            PyPure.gap "a __bases__ write that recomputes a class over a class that another running __bases__ write holds is not modelled yet"
    let c3 ← c3Order kd.bases
    -- `mro_invoke` looks the metaclass's `mro` up once; an `mro()` that deletes itself before it
    -- raises still ran.
    let own ← ownMro? mcls
    if !isRoot then
      -- The collector may have removed a subclass whose recomputation a program observes.
      if own.isSome || c3 matches .error _ then
        if (← PyReads.choose 1) != 0 then return w
      if kd.basesWrite.isNone then
        PyWrites.classMarkWrite k (some root)
        w := { w with held := w.held.push k }
    if own.isSome then w := { w with ranCode := true }
    let old := kd.mro
    let oldTail ← visitedTail old
    let w0 := w
    let new ← tryCatch (newMroOf k mcls own c3) fun x => do
      wr.undo w0
      throw x
    let newTail ← new.tailOrGap
    let oldMro := #[k] ++ oldTail
    let newMro := #[k] ++ newTail
    -- `update_one_slot` for `__new__` (`tp_new`).
    let oldBuiltin ← firstNewIsBuiltin oldMro
    let newBuiltin ← firstNewIsBuiltin newMro
    if !oldBuiltin && newBuiltin then
      PyPure.gap "a __bases__ write that changes how a class's __new__ is found is not modelled yet"
    if oldBuiltin && newBuiltin && !isRoot then
      let p := kd.base
      if let some pd ← classData? p then
        if ← ownWrite pd then
          let some pm ← mroRawOf p | PyPure.modelInvariant "a base that is not a class"
          if !(← firstNewIsBuiltin pm) then
            PyPure.gap "a __bases__ write that changes how a class's __new__ is found is not modelled yet"
    checkSlotsKept names oldMro newMro
    checkSlotsFromDicts oldMro
    checkSlotsFromDicts newMro
    if (← slotTotal oldMro) != (← slotTotal newMro) then
      PyPure.modelInvariant "a __bases__ write that changes a class's number of slots"
    PyWrites.classSetMroState k (.reset newTail)
    w := { w with temp := w.temp.push (k, old, new) }
    -- `type_mro_modified` binds the metaclass's `mro` entry again.
    mroRebindGap mcls
    let some { subclasses := subs, .. } ← classData? k |
      PyPure.modelInvariant "a linked class that is not a class object"
    -- When that entry isn't `type.mro`, `type_mro_modified` clears only the class's own
    -- method-cache tag. Its subclasses keep theirs, so a write to a class of its old MRO stops at
    -- the class and misses their cache entries.
    if (← ownMro? mcls).isSome && !subs.isEmpty then
      let mut counted : Array V := #[]
      for c in oldMro do
        if (← classData? c).isSome then counted := counted.push c
      for c in counted do PyWrites.classCountCacheCut c true
      w := { w with clearedTags := w.clearedTags.push (k, w.temp.size - 1, counted) }
    for s in subs do
      -- A write inside the walk may have moved `s` away from `k` since the walk read `k`'s list.
      -- CPython still recomputes its MRO, but its `update_all_slots` at the end doesn't reach it.
      let some sd ← classData? s | PyPure.modelInvariant "a linked class that is not a class object"
      if !(← sd.bases.anyM (isOp · k)) then
        PyPure.gap "a __bases__ write whose walk reaches a subclass that another __bases__ write has moved away is not modelled yet"
      w ← visitSubclasses wr depth s (← addSpecialNames names s) w
    return w

/-- **A write `cls.__bases__ = v` through `type`'s own `__bases__` descriptor**, CPython's
`type_set_bases` after `check_set_special_type_attr`, with the class `cls` as `self` and `v` as
the one item of `args`. It raises CPython's `TypeError`s of the checks of `v`, in CPython's order.
When every check passes, it sets the class's bases, `tp_base`, MRO and links, and the MRO of each
of its subclasses. It stops with the model's gaps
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
  checkLayoutCompatible cd.base newBase
  -- The classes with slots of their own after the class must stay the same. The new MRO holds the
  -- classes of C3's order (a metaclass's own `mro()` may order them otherwise), so the same classes
  -- in the same order are enough. When C3 has no order, the new MRO raises or gaps below.
  let c3 ← c3Order bases
  if let .ok t := c3 then
    if !(← sameSlotted (oldMro.extract 1 oldMro.size) t) then
      PyPure.gap "a __bases__ write that changes the classes with slots of their own in the MRO is not modelled yet"
  -- A new class over this one is linked under it only after its `mro()` (`typeNew`).
  if cd.readyingSubclasses > 0 then
    PyPure.gap "a __bases__ write to a base of a class whose mro() has not returned yet is not modelled yet"
  -- The class's `tp_new` before the write, and the kind of the first `__new__` of its MRO.
  let heldGap := "a __bases__ write to a class over a class that a running __bases__ write holds is not modelled yet"
  let oldNew ← tpNewOfIn heldGap tpNewFuel self
  let oldFirstBuiltin ← firstNewIsBuiltin oldMro
  -- `type_set_bases` sets the new bases before it computes the new MRO, which a metaclass's own
  -- `mro()` sees. While the write runs, it holds the class and counts the classes of the new
  -- bases' MROs, so that a write inside that `mro()` which would change them gaps.
  let mut based : Array V := #[]
  for mro in newMros do
    for k in mro do
      if (← classData? k).isSome then based := based.push k
  for k in based do PyWrites.classCountNewBase k true
  PyWrites.classSetBases self bases newBase
  PyWrites.classMarkWrite self (some self)
  -- Python code that runs during the write may tag the class, or a class below it, through the
  -- class's new bases, so each class of its old MRO after it counts a cache cut.
  let mut cuts : Array V := #[]
  for k in oldMro.extract 1 oldMro.size do
    if (← classData? k).isSome then cuts := cuts.push k
  for k in cuts do PyWrites.classCountCacheCut k true
  -- `mro_hierarchy`: the class's new MRO, then its subclasses'. On an exception, each MRO goes
  -- back and the class gets its old bases back.
  let wr : BasesWrite V := { root := self, oldBases := cd.bases, oldBase := cd.base, based, cuts }
  let w ← visitSubclasses wr (tpNewFuel + 1) self {} { held := #[self] }
  let some (_, _, newMro) := w.temp[0]? |
    PyPure.modelInvariant "a __bases__ write without the class's own new MRO"
  -- From here to `wr.release`, nothing raises a Python exception, as in `type_set_bases` after
  -- `mro_hierarchy`: each step only stops with a gap or fails a model invariant, which ends the run,
  -- so no run goes on with the class held or the new bases' classes counted.
  -- `update_one_slot` keeps the class's `tp_new` when the first `__new__` of the new MRO is a
  -- built-in type's own: a Python-level one before must stay, and the new `tp_base`'s `tp_new`
  -- must be the class's old one, since the model follows that `tp_base`.
  if ← firstNewIsBuiltin (#[self] ++ (← newMro.tailOrGap)) then
    if !oldFirstBuiltin || !sameTpNew oldNew (← tpNewOfIn heldGap tpNewFuel newBase) then
      PyPure.gap "a __bases__ write that changes how a class's __new__ is found is not modelled yet"
  -- `update_all_slots` looks up the name of every type slot along the final MRO of each class that
  -- the walk recomputed, its last entry in `temp`.
  let mut last : IdTable V Nat := {}
  for h : i in [:w.temp.size] do
    last ← last.set w.temp[i].1 i
  for h : i in [:w.temp.size] do
    let (k, _, s) := w.temp[i]
    if (← last.find? k) == some i then nsKeysGap (#[k] ++ (← s.tailOrGap))
  -- `remove_all_subclasses`, then `add_all_subclasses`, then each class's final MRO, which
  -- `update_all_slots` follows.
  PyWrites.classRelink self cd.bases bases
  for (k, _, s) in w.temp do PyWrites.classSetMroState k s
  -- `mro_internal` clears the tag of each class that it recomputed, so no cut stays.
  w.releaseCleared false
  wr.release w false
  pure (PyPure.imm (m := m) .none)

end

end

end StrataPython.Dyn.Sem.Builtins
