/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Store
public import StrataDyn.Util.ListM
public import StrataPython.Dyn.Sem.Imm
public import StrataPython.Dyn.Sem.Arith
public import StrataPython.Dyn.Sem.Invariant
public import StrataPython.Dyn.Sem.Generated.Names

set_option autoImplicit false

/-!
# The record of primitives

The rules are written once over a record of primitives, generic in the monad `m` and the value
type `V`.  The record is split by effect, so that the type of a rule says what it may do:

* `PyPure`: compute on values, allocate, stop with a gap;
* `PyNew`: change objects made since the operation started;
* `PyReads`: also read mutable state, and raise a new exception;
* `PyCalls`: also call Python code;
* `PyWrites`: also change existing state.

No primitive takes or gives a machine cell: a primitive that needs one finds it and uses it
inside itself.  The monads land in `Type 1`, as the rule monad does.  Generic code sees values
only as `V`: it makes immediates with `imm` and views them with `immView`, and never names
`Value`, an object id or a table.
-/

namespace StrataPython.Dyn.Sem

@[expose] public section

/-- What CPython's `Py_ReprEnter` finds for a value: not in the guard; in it; or, for a tuple, a
tuple with the same items in it, which may be the same tuple or another one. -/
inductive ReprEntry where
  | fresh | hit | unknown
  deriving DecidableEq, Repr, Inhabited

/-- The answer of `is`: yes, no, or unknown (it depends on CPython's caching). -/
inductive IdResult where
  | yes | no | unknown
  deriving DecidableEq, Repr, Inhabited

/-- Position `i` of a dict's entry array: an entry with its key, its value and its stored hash,
a hole where an entry was deleted, or past the end. -/
inductive EntryAt (V : Type) where
  | entry (key value : V) (hash : Hash)
  | hole
  | past

/-- What a set holds: its members with their stored hashes, whether their order is CPython's,
and the number of distinct hashes of its members by kind (exact, address, other symbolic).  The
members are in table order, which is CPython's only when `exact`: a consumer that depends on
their order reads them with `inOrder?`, and `unordered` only where the order can't matter. -/
structure SetView (V : Type) where
  unordered : Array (V × Hash)
  exact : Bool
  groupCount : Nat × Nat × Nat

/-- The members of a set in CPython's order, if the model knows it. -/
def SetView.inOrder? {V : Type} (vw : SetView V) : Option (Array (V × Hash)) :=
  if vw.exact then some vw.unordered else none

/-- Slot `i` of a set's table: an entry with its key and stored hash, a hole (an empty slot or a
deleted entry), or past the end. -/
inductive SlotAt (V : Type) where
  | entry (key : V) (hash : Hash)
  | hole
  | past

/-- A class as generic code makes and reads it: its names, bases and MRO after the class itself,
its namespace (a dict), its solid base, and its flags (`Store.lean`'s `ClassObj`). -/
structure ClassData (V : Type) where
  name : String
  qualname : String
  module : String
  bases : Array V
  /-- Its `tp_base` (`Store.lean`'s `ClassObj.base`). -/
  base : V
  /-- Its method resolution order after the class itself, with how it was made. -/
  mro : ClassMro V
  /-- Its namespace: a dict, which no rule hands to Python code. Its keys are all exact `str`s:
  `typeNew` stops with a gap on any other key, and every other write takes a `String` name. -/
  ns : V
  /-- Its solid base; `None` when the class is its own solid base: a class with slots of its own, or a
  C type that a piece makes. -/
  solidBase : V
  instanceDict : Bool := true
  slots : Array String := #[]
  /-- Whether CPython's namespace of the class may hold the `__weakref__` entry that `type.__new__`
  puts there, which the model's namespace doesn't hold: decided when the class is made, since a
  later write of `__bases__` keeps the entry. -/
  weakrefEntry : Bool := true
  immutable : Bool := false
  gapped : Array String := #[]
  writesGap : Bool := false
  instanceWritesGap : Bool := false
  tpName : Option String := none
  hasDel : Bool := false
  asBase : BaseRule := .allowed
  cType : Bool := false
  numDundersDeleted : List String := []
  subclasses : Array V := #[]
  weakrefs : Option Bool := none
  newBaseOf : Nat := 0
  readyingSubclasses : Nat := 0
  basesWrite : Option V := none
  cacheCuts : Nat := 0

/-- Whether the model holds the class's namespace as CPython holds the class's dict, so that a name
missing there is missing in CPython too, and a write there is CPython's: not a C type, not an
immutable class, and not a class whose writes gap. -/
def ClassData.nsFollowsCPython {V : Type} (cd : ClassData V) : Bool :=
  !cd.cType && !cd.immutable && !cd.writesGap

/-- An exception's state as generic code reads it (`Store.lean`'s `ExcState`): `args` (a tuple),
`__context__`, `__cause__`, `__suppress_context__`, `__traceback__`, and the fields of its class
(`StopIteration.value`, `NameError.name`, ...) by name. -/
structure ExcData (V : Type) where
  args : V
  context : V
  cause : V
  suppressContext : Bool
  traceback : V
  fields : Array (String × V)

/-- The part of an exception's state that `excSet` writes. -/
inductive ExcPart (V : Type) where
  | args (v : V)
  | context (v : V)
  /-- `__cause__`; CPython's `PyException_SetCause` also sets `__suppress_context__`. -/
  | cause (v : V)
  | suppressContext (b : Bool)
  | traceback (v : V)
  /-- A field of the exception's class; `none` unsets it, as CPython's `NULL`, which reads as
  `None` but which `OSError.__str__` and `PyObject_GetAttr` tell apart from `None`. -/
  | field (name : String) (v : Option V)

/-- A native function as generic code makes and reads it (`Store.lean`'s `NativeFn`). -/
structure NativeData (V : Type) where
  key : String
  kind : NativeKind
  captured : Array V := #[]
  name : String
  qualname : String
  module : String
  defaults : Option V := none
  kwdefaults : Option V := none
  gapped : Array String := #[]
  /-- For a descriptor (a wrapper or method descriptor), the class whose instances it binds. -/
  owner : Option V := none

/-- The defaults of a translated function, as its view gives them. -/
inductive FuncDefaults (V : Type) where
  /-- The IR doesn't give them: the function was made by `py.mkClosure`, so a read of its
  `__defaults__` or `__kwdefaults__` stops with a gap.  It doesn't mean that it has no defaults. -/
  | notGiven
  /-- Its `__defaults__`, a tuple or `None`, and its `__kwdefaults__`, a dict or `None`: the
  function was made by `py.mkClosureWithDefaults`. -/
  | given (defaults kwdefaults : V)

/-- What an object other than a container is, as generic code sees it; a list, a dict, a set, a
frozenset and the built-in part of a subclass instance have views of their own. -/
inductive ObjView (V : Type) where
  /-- An instance of a user class, or of a subclass of a built-in type. -/
  | inst
  | cls (c : ClassData V)
  /-- A translated function: its `__name__`, its `__module__`, its `__annotations__` (`none` until a
  read or a write gives it a dict, and after a deletion or a write of `None`), whether it is a class
  body, its captures' objects (`FuncObj.freeCells`) and its defaults (`FuncDefaults`); never its
  closure. -/
  | func (name : String) (module : V) (annotations : Option V) (classBody : Bool)
      (freeCells : Option (Array V)) (defaults : FuncDefaults V)
  | native (f : NativeData V)
  | exc (e : ExcData V)
  | iter (it : IterStateG V)
  /-- A module: its name, its gapped names, whether writes gap, and its kind (`ModuleKind`). -/
  | module (name : String) (gapped : Array String) (writesGap : Bool) (kind : ModuleKind V)
  | property (fget fset fdel doc : V)
  /-- A `classmethod` with its callable; `none` until `__init__` sets it (CPython's `NULL`). -/
  | classmethod (f : Option V)
  /-- A `staticmethod` with its callable; `none` until `__init__` sets it. -/
  | staticmethod (f : Option V)
  /-- A `super` object with its binding (`SuperBinding`); `none` until `__init__` sets it. -/
  | super (b : Option (SuperBinding V))
  | opaque (tag : String) (state : Array V)
  /-- The descriptor of slot `index` of the class `owner`. -/
  | member (owner : V) (name : String) (index : Nat)
  /-- A read-only view of the dict `d`, the namespace of the class `owner`. A mappingproxy has
  one of two kinds, this one or `dictProxy`: a consumer that means any mappingproxy tests the
  class `mappingproxy`, and one that reads the payload handles both kinds. -/
  | mappingProxy (d owner : V)
  /-- A read-only view of a plain dict `d` (`allocMappingProxy`), the other kind of mappingproxy
  (`mappingProxy`). -/
  | dictProxy (d : V)
  /-- A cell object: what is stored in it, `none` while it is empty. -/
  | cell (contents : Option V)

/-- A new object other than a container or an instance, with its final contents. -/
inductive NewObj (V : Type) where
  | cls (c : ClassData V)
  | iter (it : IterStateG V)
  | native (f : NativeData V)
  /-- A module that a piece's body makes: its name, its gapped names, whether writes gap, and its
  attributes. -/
  | module (name : String) (gapped : Array String) (writesGap : Bool) (attrs : Array (String × V))
  | property (fget fset fdel doc : V)
  /-- A `classmethod` with its callable; `none` until `__init__` sets it (CPython's `NULL`). -/
  | classmethod (f : Option V)
  /-- A `staticmethod` with its callable; `none` until `__init__` sets it. -/
  | staticmethod (f : Option V)
  /-- A `super` object with its binding (`SuperBinding`); `none` until `__init__` sets it. -/
  | super (b : Option (SuperBinding V))
  | opaque (tag : String) (state : Array V)
  | member (owner : V) (name : String) (index : Nat)
  | mappingProxy (d owner : V)
  | dictProxy (d : V)
  | cell (contents : Option V)
  /-- The own dict of the class `owner` (`PayloadG.classDict`). -/
  | classDict (owner : V)

/-- The built-in part of a new instance: none for an instance of a plain user class; else the
state of the built-in type that its class derives from. -/
inductive BuiltinPart (V : Type) where
  | plain
  | list (elems : Array V)
  | dict
  | set
  | frozenset
  | tuple (elems : Array V)
  | str (s : PyStr)
  | int (i : Int)
  | float (bits : UInt64)
  | bytes (b : Array UInt8)
  | exc (args : Array V)

/-- What a `pure` rule may do: make and view immediates, compare identities, make objects with
their final contents, run a region, and stop with a gap. -/
class PyPure (m : Type → Type 1) (V : outParam Type) extends Monad m, MonadExcept V m where
  /-- The value of an immediate. -/
  imm : Imm V → V
  /-- `v` as an immediate, an `int` whose number depends on the hash seed (`symHash`) included;
  `none` for an object or an unassigned value.  Generic code reads `immView`, which gaps on such an
  `int`, unless it handles that case itself. -/
  immViewAll : V → m (Option (Imm V))
  /-- The name of `v` if it is unassigned. -/
  undefName? : V → m (Option String)
  /-- The loop-invariant marker value `pyhard.<name>`, for the model of `pyhard` and the guard's
  test. -/
  marker : String → V
  /-- The adapter's function object of `v`, if `v` is a model module's attribute: the callee of a
  call of `v`. Every use that inspects such a value stops with a gap. -/
  modelCallee : V → Option V
  /-- `is`. -/
  identical : V → V → m IdResult
  /-- The hash of `v`'s address, for `object.__hash__`. -/
  addrHash : V → m Hash
  /-- Stop with a gap that names its case. -/
  gap : {α : Type} → String → m α
  /-- A new exception of the class `cls` with the arguments `args`, the fields of its class
  (`NameError.name`, …) and the `__context__` `context`. -/
  allocExc : V → Array V → Array (String × V) → V → m V
  /-- A new empty dict. -/
  allocDict : m V
  /-- Run region `i` of the operation on `args`: its result, or its exception raised. -/
  region : Nat → Array V → m V
  /-- The hash of an immediate with no object inside, as CPython computes it; `none` for any
  other value. -/
  immHash : V → m (Option Hash)
  /-- `a op b` for two numbers (`bool`, `int` or `float`), exact between an `int` and a `float`;
  `none` when one isn't a number. -/
  numCompare : Arith.CmpOp → V → V → m (Option Bool)
  /-- `hash()`'s result for the hash `h`: an `int`, or one whose number is unknown; a gap for a
  hash over a store object's address. -/
  hashValue : Hash → m V
  /-- A new list of the elements `xs`. -/
  allocList : Array V → m V
  /-- A new empty set, a frozenset if `frozen`, whose order starts inexact if `inexact`. -/
  allocSet : (frozen inexact : Bool) → m V
  /-- A new object of the class `cls` with the contents `o`. -/
  allocObj : V → NewObj V → m V
  /-- `some r` only when `identical a b` is `pure r` (`identicalFast_eq`); an instance may give
  `none` for any pair.  The default gives none. -/
  identicalFast? : V → V → Option IdResult := fun _ _ => none
  /-- `identicalFast?` gives only what `identical` gives, with no request. -/
  identicalFast_eq : ∀ a b r, identicalFast? a b = some r → identical a b = pure r := by
    intro _ _ _ h; cases h
  /-- The answer of `immHash v` when it is a hash known without a request (`immHashFast_eq`);
  `none` otherwise.  The default knows none. -/
  immHashFast? : V → Option Hash := fun _ => none
  /-- `immHashFast?` gives only what `immHash` gives, with no request. -/
  immHashFast_eq : ∀ v h, immHashFast? v = some h → immHash v = pure (some h) := by
    intro _ _ h; cases h
  /-- `xs.foldlM f a`, where `fast a x = some b` says that `f a x` is `pure b` (`segFoldA_eq`): the
  rule monad runs the members on which `fast` answers with a loop that takes no native stack. -/
  segFoldA : {α γ : Type} → (γ → α → Option γ) → (γ → α → m γ) → γ → List α → m γ :=
    fun _ f a xs => xs.foldlM f a
  /-- `segFoldA` is `List.foldlM` when `fast` answers only as `f` does. -/
  segFoldA_eq : ∀ {α γ : Type} (fast : γ → α → Option γ) (f : γ → α → m γ) (a : γ) (xs : List α),
    (∀ a x b, fast a x = some b → f a x = pure b) → segFoldA fast f a xs = xs.foldlM f a := by
    intros; rfl
  /-- `firstFalseIdxM p n`, where `fast i = some b` says that `p i` is `pure b`
  (`segFirstFalseIdxA_eq`): the rule monad runs the positions on which `fast` answers with a loop
  that takes no native stack. -/
  segFirstFalseIdxA : (Nat → Option Bool) → (Nat → m Bool) → Nat → m (Option Nat) :=
    fun _ p n => Strata.Dyn.firstFalseIdxM p n
  /-- `segFirstFalseIdxA` is `firstFalseIdxM` when `fast` answers only as `p` does. -/
  segFirstFalseIdxA_eq : ∀ (fast : Nat → Option Bool) (p : Nat → m Bool) (n : Nat),
    (∀ i b, fast i = some b → p i = pure b) →
      segFirstFalseIdxA fast p n = Strata.Dyn.firstFalseIdxM p n := by intros; rfl
  /-- `v` as an immediate when `PyPure.immView v` gives it with no request (`immViewFast_eq`);
  an instance may give `none` for any value, and gives none where `immView` stops with a gap.  The
  default gives none. -/
  immViewFast? : V → Option (Imm V) := fun _ => none
  /-- `immViewFast?` gives only what `PyPure.immView` gives, with no request: the body below is
  `PyPure.immView`'s (`PyPure.immView_of_fast`). -/
  immViewFast_eq : ∀ v i, immViewFast? v = some i →
    (do
      match ← immViewAll v with
      | some (.symHash _) => gap "a hash whose number the model does not know"
      | r => pure r) = pure (some i) := by
    intro _ _ h; cases h

/-- Stop with a model-invariant gap (`Invariant.lean`): a case that the model's own code rules
out. -/
def PyPure.modelInvariant {m : Type → Type 1} {V : Type} [PyPure m V] {α : Type} (msg : String) :
    m α :=
  PyPure.gap (modelInvariantPrefix ++ msg)

/-- The tail of a finished MRO; a gap for a class whose MRO is `readying` or `failed`, and for one
that a running `__bases__` write has recomputed (`reset`), whose type slots still follow its old
MRO. -/
def ClassMro.tailOrGap {m : Type → Type 1} {V : Type} [PyPure m V] : ClassMro V → m (Array V)
  | .c3 t | .custom t => pure t
  | .readying => PyPure.gap "the MRO of a class whose mro() has not returned yet is not modelled yet"
  | .failed => PyPure.gap "the MRO of a class whose mro() raised is not modelled yet"
  | .reset _ =>
    PyPure.gap "the MRO of a class during a __bases__ write that recomputes it is not modelled yet"

/-- What code may do to an object made since its operation's first activation started, by the
operation or by code that it called: this class's contract.  At `PyM σ e false`, which gets its
activation's start, a write to an object older than that activation stops with a model invariant
(`PyM.failure`).  At `PyM σ .writes true`, which doesn't read the start, the writes aren't checked
against it, and the contract is trusted. -/
class PyNew (m : Type → Type 1) (V : outParam Type) where
  /-- Set the entry `k` of the dict `d` to `v`, as `dictFind` finds `k`. -/
  dictSetNew : V → V → V → Option Hash → (V → m Bool) → m Unit
  /-- Set element `i` of the list `l`, which must exist, to `v`. -/
  listSetNew : V → Nat → V → m Unit
  /-- Append `v` to the list `l`. -/
  listAppendNew : V → V → m Unit
  /-- Replace the elements of the list `l` from `lo` to `hi` (`lo ≤ hi ≤ len(l)`) with `xs`. -/
  listSpliceNew : V → Nat → Nat → Array V → m Unit
  /-- CPython's `list_preallocate_exact` with the length hint `n`: it changes the list's
  `allocated` when `n > 0`, which only `list.sort` sees. -/
  listReserveNew : V → Nat → m Unit
  /-- Delete the entry `k` of the dict `d`, as `dictFind` finds `k`, and give its value; `none`
  if `d` has no entry `k`. -/
  dictDeleteNew : V → V → Option Hash → (V → m Bool) → m (Option V)
  /-- Remove the last entry of the dict `d` and give its key and value; `none` if `d` is empty.
  The entry array then ends at the popped entry's position, as CPython's `dk_nentries` does. -/
  dictPopitemNew : V → m (Option (V × V))
  /-- Add `k` to the set `s`, as `setFind` finds `k`. -/
  setAddNew : V → V → Option Hash → (V → m Bool) → m Unit
  /-- Remove `k` from the set `s`, as `setFind` finds `k`; whether it was there. -/
  setDiscardNew : V → V → Option Hash → (V → m Bool) → m Bool
  /-- `set.pop` of the set `s`: the first member from its finger on; `none` if it is empty. -/
  setPopNew : V → m (Option V)
  /-- CPython's `set_merge` of the set `src` into the set `s`: the members of `src` with their
  stored hashes, `eq k` comparing a stored key with `k` where an insertion compares. -/
  setMergeNew : V → V → (V → V → m Bool) → m Unit
  /-- CPython's `set_difference_update_internal` of the set `src` from the set `s`: each member
  of `src` discarded, then the table resized if dummies fill more than a quarter of it. -/
  setSubtractNew : V → V → (V → V → m Bool) → m Unit
  /-- CPython's `set_symmetric_difference_update` of the set `src` into the set `s`. -/
  setSymUpdateNew : V → V → (V → V → m Bool) → m Unit
  /-- Resize the set `s` for `n` more members, as `set_merge` and `set_update_internal` do
  before they add the members of another set or of a dict. -/
  setReserveNew : V → Nat → m Unit
  /-- Resize the set `s` if its dummies fill more than a quarter of it: the last step of
  `set_difference_update_internal`. -/
  setTrimNew : V → m Unit
  /-- Remove every member of the set `s`; its order is exact again. -/
  setClearNew : V → m Unit
  /-- Give the set `s` the table of the set `t`, `inexact` included, keeping its own finger:
  CPython's `set_swap_bodies`. -/
  setReplaceNew : V → V → m Unit
  /-- Close the frozenset `s`, which `allocSet` made open: a write to a closed frozenset, and a read
  of an open one as a value (`setView`), are model invariants. Every maker of a frozenset closes it
  before it escapes. Its abstract reading is a no-op. -/
  setFreezeNew : V → m Unit
  /-- Finish the MRO of the class `c` that this operation made: `c`'s MRO must be `readying`,
  and the new one must not be; anything else is a model invariant. -/
  classSetMroNew : V → ClassMro V → m Unit

/-- Which members of the tables that a walk compares may meet a different key's hash while one
may run user code: a member of key class `user` with an address hash (`userAddr`), one with any
other hash (`userOther`), and any member with an exact or other symbolic hash (`nonAddr`). Two
different live objects never share an address hash. -/
structure WalkKinds where
  userAddr : Bool
  userOther : Bool
  nonAddr : Bool
  deriving Inhabited

/-- Whether a walk over tables of the kinds `ks` may run user code: a `user` member whose hash
may equal another key's. -/
def WalkKinds.mayRunUser (ks : List WalkKinds) : Bool :=
  ks.any (·.userOther) || (ks.any (·.userAddr) && ks.any (·.nonAddr))

/-- The count of nested C levels at which the model stops with a gap, 995 below CPython 3.12's
C recursion limit, where it raises `RecursionError` (lists nested 9,995 deep compare, 9,996 deep
raise).  As in CPython, each comparison counts 1, each call into Python 2 more and each call of a
built-in callable 1 (`Proto.callN`, `Proto.callSlotN`); the margin covers a dict or set key's own
comparison levels, which the model doesn't count (`keyDepth`). -/
def cDepthLimit : Nat := 9000

/-- `v` as an immediate; `none` for an object or an unassigned value.  An `int` whose number
depends on the hash seed stops with a gap, so that no consumer can take it for a known number. -/
@[inline] def PyPure.immView {m : Type → Type 1} {V : Type} [PyPure m V] (v : V) :
    m (Option (Imm V)) := do
  match ← PyPure.immViewAll v with
  | some (.symHash _) => PyPure.gap "a hash whose number the model does not know"
  | r => pure r

/-- An immediate that `immViewFast?` gives is what `immView` gives, with no request. -/
theorem PyPure.immView_of_fast {m : Type → Type 1} {V : Type} [PyPure m V] (v : V) (i : Imm V)
    (h : PyPure.immViewFast? (m := m) v = some i) : PyPure.immView (m := m) v = pure (some i) :=
  PyPure.immViewFast_eq v i h

/-- The text of the key of the entry `e` when the record knows without a request that the key is
exactly a `str` (`immViewFast?`); `none` otherwise. -/
@[inline] def PyPure.keyStrFast (m : Type → Type 1) {V : Type} [PyPure m V] {β : Type}
    (e : V × β) : Option PyStr :=
  match PyPure.immViewFast? (m := m) e.1 with
  | some (.str s) => some s
  | _ => none

/-- The fast step of a check over keyword entries that passes, with no request, each entry whose
key the record knows to be exactly a `str` (`keyStrFast`); `none` for any other entry. -/
@[inline] def PyPure.strKeyPassFast (m : Type → Type 1) {V : Type} [PyPure m V] {β : Type}
    (_ : Unit) (e : V × β) : Option Unit :=
  (PyPure.keyStrFast m e).map fun _ => ()

/-- The fast step of a map over keyword entries that gives, with no request, the key's text and
the value of an entry whose key the record knows to be exactly a `str` (`keyStrFast`); `none` for
any other entry. -/
@[inline] def PyPure.strKeyPairFast (m : Type → Type 1) {V : Type} [PyPure m V] {β γ : Type}
    (e : V × β × γ) : Option (String × β) :=
  (PyPure.keyStrFast m e).map fun s => (s.s, e.2.1)

/-- `xs.mapM f`, by the record's fold `segFoldA`, which puts each result in front of a list that it
then reverses: `fast x = some b` says that `f x` is `pure b`, so the rule monad takes the members on
which it answers with a loop that takes no native stack.  The fold still holds its state while
`fast` runs, because the full step needs it when `fast` gives no answer, so pushing onto an array
would copy it at each member; a list grows in front without a copy. -/
@[inline] def PyPure.segMapList {m : Type → Type 1} {V : Type} [PyPure m V] {α β : Type}
    (fast : α → Option β) (f : α → m β) (xs : List α) : m (List β) :=
  List.reverse <$> PyPure.segFoldA (fun acc x => (fast x).map (· :: acc))
    (fun acc x => do return (← f x) :: acc) [] xs

/-- Whether `v` is `None`, as a built-in tests the `key` argument that it then calls: a model
module's attribute is not, as the set lists only callable SDK objects (`RunModels`); every other
value by its immediate view. `is None` itself stops with a
gap on an attribute (`PyPure.identical`). -/
def PyPure.isNone {m : Type → Type 1} {V : Type} [PyPure m V] (v : V) : m Bool := do
  if (PyPure.modelCallee (m := m) v).isSome then return false
  return (← PyPure.immView v) matches some .none

/-- Whether `v` is unassigned. -/
@[inline] def PyPure.isUndef {m : Type → Type 1} {V : Type} [PyPure m V] (v : V) : m Bool :=
  return (← PyPure.undefName? v).isSome

/-- What a lookup in a dict object finds: the value of the key, no entry, or, for the own dict of
the class `owner`, which holds no table, the class whose namespace holds its entries. -/
inductive DictFound (V : Type) where
  | value (v : V)
  | absent
  | classNs (owner : V)

/-- What a `reads` rule may do in addition: read mutable state, and raise a new exception. -/
class PyReads (m : Type → Type 1) (V : outParam Type) extends PyPure m V where
  /-- `type(v)`; for an object, read from the store. -/
  classOf : V → m V
  /-- The exception being handled, `None` if none. -/
  handled : m V
  /-- The entry `name` of the namespace dict of the translated module `module`, if it has one
  whose value is not `undef`. -/
  globalGet : String → String → m (Option V)
  /-- The entry `name` of the `builtins` module's dict, if any. -/
  builtinGet : String → m (Option V)
  /-- A new exception of the class `cls` with the arguments `args` and the fields of its class,
  its `__context__` the exception being handled; raised. -/
  raiseNew : {α : Type} → V → Array V → Array (String × V) → m α
  /-- The value of the entry `k` of the dict `d`: `h` is the hash of `k` when `k` is an object
  (or holds one), `none` otherwise; `eq` compares `k` with a stored key that may run user code. -/
  dictFind : V → V → Option Hash → (V → m Bool) → m (Option V)
  /-- What a lookup of `k` in the dict `d` finds, with `dictFind`'s arguments.  A consumer
  matches all three cases, or calls `dictFind`, which stops with a gap on a class's own dict. -/
  dictFindAt : V → V → Option Hash → (V → m Bool) → m (DictFound V)
  /-- `a op b` for two numbers, with CPython's result or its exception raised; `none` when one
  isn't a number, or the operator doesn't apply to them (`<<` on a `float`). -/
  numBinary : Arith.BinOp → V → V → m (Option V)
  /-- `op a` for a number, as `numBinary`. -/
  numUnary : Arith.UnaryOp → V → m (Option V)
  /-- The elements of `l`, a list or an instance of a subclass of `list`, and its resize counter,
  which moves at every change of its length and at each preallocation; `none` for any other
  value. -/
  listView : V → m (Option (Array V × Nat))
  /-- The elements of the built-in part of an instance of a subclass of `tuple`; `none` for any
  other value. -/
  tupleView : V → m (Option (Array V))
  /-- The `str` of the built-in part of an instance of a subclass of `str`. -/
  strView : V → m (Option PyStr)
  /-- The octets of the built-in part of an instance of a subclass of `bytes`. -/
  bytesView : V → m (Option (Array UInt8))
  /-- The number of the built-in part of an instance of a subclass of `int` or `float`. -/
  numView : V → m (Option Arith.Num)
  /-- The module object of the module `name`, if the module table has it. -/
  moduleGet : String → m (Option V)
  /-- The attributes of the model module `module` and their values, which the run's start makes, if
  `module` is one of the run's model modules. -/
  modelAttrs : String → m (Option (Array (String × V)))
  /-- `classOf v` (`.inl`), or the method `name` of `v` (`.inr`), if `v` is an instance of a class
  of the run's model modules that declares it (`RunModels`): the entry of `v`'s own `__dict__`, or
  the method bound to `v`. Every other look at a class of the run or at its instance stops with a
  gap, at `classOf` or `objView`. -/
  classOrMethod : V → String → m (V ⊕ V)
  /-- The entries of the dict `d`, in order: each key, its value and its stored hash. -/
  dictEntries : V → m (Array (V × V × Hash))
  /-- Position `i` of the entry array of the dict `d`, in constant time. -/
  dictEntryAt : V → Nat → m (EntryAt V)
  /-- The size of the entry array of the dict `d`, holes included: CPython's `dk_nentries`. -/
  dictEntriesSize : V → m Nat
  /-- The number of entries of the dict `d`. -/
  dictLen : V → m Nat
  /-- Whether a key of the dict `d` was deleted since it was made or cleared, and the version of
  its keys, which changes whenever a key is added or removed. -/
  dictFlags : V → m (Bool × Nat)
  /-- Whether the entry array of the dict `d` may differ from CPython's, and whether `d` is an
  object's own `__dict__`, which CPython may keep as a split table (`DictTable.inexact`,
  `DictTable.split`). -/
  dictLayout : V → m (Bool × Bool)
  /-- A new dict with the entries of `d`, in order, and its deletion flag. -/
  dictCopy : V → m V
  /-- A new dict with the entries of `d` at the positions `i` of `dictEntries` for which `keep i`
  holds, in order, with their stored hashes: no hash or comparison runs. -/
  allocDictFrom : V → (Nat → Bool) → m V
  /-- Whether the set `s` has a member `k`: the key as in `dictFind`, without its check of a key
  stored under another hash, since a set compares the hashes first. -/
  setFind : V → V → Option Hash → (V → m Bool) → m Bool
  /-- The members of a set, a frozenset or an instance of a subclass of either; `none` for any
  other value. -/
  setView : V → m (Option (SetView V))
  /-- Whether comparing a member of the set `s` may run user code (a member of key class `user`),
  in constant time. -/
  setHasUser : V → m Bool
  /-- Whether comparing a key of the dict `d` may run user code, in constant time. -/
  dictHasUser : V → m Bool
  /-- The kinds of the members of the set `s`, for `WalkKinds.mayRunUser`, in constant time. -/
  setWalkKinds : V → m WalkKinds
  /-- Whether `v` is a set whose order the model knows, `setView`'s `exact`, in constant time;
  `false` for any other value. -/
  setExact : V → m Bool
  /-- The kinds of the keys of the dict `d`, as `setWalkKinds`. -/
  dictWalkKinds : V → m WalkKinds
  /-- The number of members of the set `s`. -/
  setLen : V → m Nat
  /-- A new set (a frozenset if `frozen`) with the members of `s`, as CPython's `set_merge` into
  an empty set makes it, `inexact` included. -/
  setCopy : V → (frozen : Bool) → m V
  /-- Slot `i` of the table of the set `s`, in constant time; a gap if its layout is inexact. -/
  setSlotAt : V → Nat → m (SlotAt V)
  /-- A new instance of the class `cls` with the built-in part `p`, its `__dict__`'s first
  entries `dict` and its slot values `slots` (`none` for an unset slot): a model invariant (`PyM.failure`) when
  they don't fit the class's layout or `dict` repeats a name. -/
  allocInstance : V → BuiltinPart V → Array (String × V) → Array (Option V) → m V
  /-- An upper bound on the number of distinct objects that a chain of links visits (the concrete
  store gives its object count). Readers use it only as fuel. -/
  storeSize : m Nat
  /-- What the object `v` is, other than a container; `none` for an immediate. -/
  objView : V → m (Option (ObjView V))
  /-- The `__dict__` of the object `v` (a dict), if it has one. -/
  objDict : V → m (Option V)
  /-- Slot `i` of the object `v`, if it is set. -/
  slotGet : V → Nat → m (Option V)
  /-- Add the module `name`, whose object is `v`, to the module table, with no namespace dict: a model
  invariant (`PyM.failure`) if the table has it.  Only a new entry, which a `reads` operation may
  add. -/
  moduleAdd : String → V → m Unit
  /-- The namespace dict of the translated module `name`, made empty, with the module's object, at its
  first use; a gap for a module whose entry has no dict. -/
  moduleDict : String → m V
  /-- The count of nested C levels, CPython's C recursion count. -/
  depthC : m Nat
  /-- `body` one nested C level deeper by `n`: a gap past the model's limit, below CPython's
  `RecursionError`; the count is back as it was after `body`. -/
  withDepth : {α : Type} → Nat → m α → m α
  /-- `body` `n` Python frames deeper: a gap past the model's limit, below CPython's
  `RecursionError`; the count is back as it was after `body`.  A port of a Python function counts
  each frame that CPython spends inside it, at least as many as CPython. -/
  withPyDepth : {α : Type} → Nat → m α → m α
  /-- What `Py_ReprEnter` finds for `v` (`ReprEntry`): an object by its identity; a tuple by its
  items, `unknown` when a tuple with the same items is in the guard. -/
  reprCheck : V → m ReprEntry
  /-- `body` with `v` entered in the `repr` guard; the guard is back as it was after `body`. -/
  withRepr : {α : Type} → V → m α → m α
  /-- A number below `n + 1`: the oracle's answer when running, any of them in a proof. -/
  choose : Nat → m Nat

/-- What a call of a built-in type runs for `__new__`, which the type alone decides
(`Proto.newPlanOf`): a gap with its message, or the `tp_new` of the built-in type `u`, the type
whose `__new__` the callee's MRO gives. -/
inductive NewPlan where
  | gap (msg : String)
  | builtin (u : Builtin)
  deriving DecidableEq, Repr, Inhabited

/-- What a call of a built-in type runs for `__init__` on a result whose class is a given built-in
type (`Proto.initPlanOf`): nothing, a gap with its message, or the entry `v` that the class's MRO
gives for `__init__`. -/
inductive InitPlan (V : Type) where
  | none
  | gap (msg : String)
  | entry (v : V)
  deriving BEq, Repr, Inhabited

/-! ## What a call of a built-in type runs

A built-in type's table and MRO are constants, so what a call of a built-in type runs for `__new__`,
and for `__init__` on a result whose class is a built-in type, is a pure function of the types
(`Proto.newPlanOf`, `Proto.initPlanOf`).  A `PyCalls` instance may give it (`PyCalls.typePlan?`),
only for the types that `Proto.typeCallPlanned` admits (`Proto.PlanLaw`). -/

/-- The descriptor kind of an entry of a built-in type's table, if the entry is a descriptor. -/
def AttrKind.descr? : AttrKind → Option DescrKind
  | .slotWrapper => some .slotWrapper
  | .method => some .method
  | .classMethodDescr => some .classMethod
  | .staticMethod => some .staticMethod
  | .getset => some .getset
  | .member => some .member
  | _ => none

namespace Proto

/-- The first of the built-in types `mro` whose own table has `name`, with the kind of its
entry. -/
def firstOwnEntry : List Builtin → String → Option (Builtin × AttrKind)
  | [], _ => none
  | t :: rest, name => match t.ownNames.find? (·.1 == name) with
    | some (_, k) => some (t, k)
    | none => firstOwnEntry rest name

/-- The entry `name` of kind `k` of the built-in type `t`'s table, as `builtinEntry` gives it,
with `imm` making the values: a descriptor, a built-in method bound to `t`, `None`, or the gap's
message for a value that the model doesn't hold. -/
def entryValue {V : Type} (imm : Imm V → V) (t : Builtin) (name : String) (k : AttrKind) :
    Except String V :=
  match k.descr? with
  | some d => .ok (imm (.descr t name d))
  | none => match k with
    | .builtinMethod => .ok (imm (.bound (imm (.builtin t)) t name .method))
    | .noneValue => .ok (imm .none)
    | _ => .error s!"the attribute {t.info.name}.{name} is not modelled yet"

/-- **The entry `name` along the built-in types `mro`**, as `lookupMroK` finds it on their tables:
the first one (`entryValue`), or `none`. -/
def builtinLookup {V : Type} (imm : Imm V → V) (mro : List Builtin) (name : String) :
    Except String (Option V) :=
  match firstOwnEntry mro name with
  | none => .ok none
  | some (t, k) => match entryValue imm t name k with
    | .ok v => .ok (some v)
    | .error msg => .error msg

/-- Whether a call of the built-in constant `b` makes no request in its lookups and checks before
`__new__`: `b` is a type whose type is `type`, other than `type`, whose call with one argument is
`type(x)`, and other than `super`, whose direct call checks its arguments first
(`superVectorcallCheck`). -/
def typeCallPlanned (b : Builtin) : Bool :=
  b.info.kind == .type && b.typeOf == .type && b != .type && b != .super

/-- The gap of a class call whose `__new__`, as its MRO gives it, is a built-in type's other than
the class's `tp_new` (`tpNewFor`). -/
def tpNewMismatchGap : String :=
  "a class whose __new__ comes from another built-in base than its tp_new is not modelled yet"

/-- The class whose C function is the `tp_new` of the built-in exception class `u`, as
`exceptions.c` defines them: `OSError_new` for `FileNotFoundError`, `BaseException_new` for
`ValueError`. -/
def excNewClass (u : Builtin) : Builtin :=
  if u.info.mro.contains .OSError then .OSError
  else if u.info.mro.contains .BaseExceptionGroup then .BaseExceptionGroup
  else if u.info.mro.contains .MemoryError then .MemoryError
  else .BaseException

end Proto

/-- The C function of the `tp_new` of the built-in type `b`, named by the type that defines it,
where the model knows it: the exception classes, `object` and `type`. -/
def Builtin.newId (b : Builtin) : Option Builtin :=
  if b.info.mro.contains .BaseException then some (Proto.excNewClass b)
  else if b == .object || b == .type then some b
  else none

namespace Proto

/-- **What a call of the built-in type `b` runs for `__new__`**, as `typeCallSlow` finds it: the
`tp_new` of the built-in type `u` whose `__new__` the MRO of `b` gives first, when `tpNewFor` takes
it as `b`'s own; else the gap that `tpNewFor` stops with.  Every type that `typeCallPlanned` admits
finds its `__new__` as a built-in method (`newEntry_builtinMethod`, `TypePlanCorrect.lean`); any
other entry would be a model invariant. -/
def newPlanOf (b : Builtin) : NewPlan :=
  match firstOwnEntry b.info.mro.toList "__new__" with
  | none => .gap "a class without __new__"
  | some (u, .builtinMethod) =>
    if b == u || (b.newId.isSome && b.newId == u.newId) then .builtin u else .gap tpNewMismatchGap
  | some _ => .gap (modelInvariantPrefix ++ "a built-in type's __new__ that is not a built-in method")

/-- **What a call of a built-in type runs for `__init__` on a result whose class is the built-in
type `c`**, as `initFromLookup` finds it, with `imm` making the values: the entry that `c`'s MRO
gives, `none` when there is none, or the gap of the lookup, a gap too when `c` is not a type. -/
def initPlanOf {V : Type} (imm : Imm V → V) (c : Builtin) : InitPlan V :=
  if c.info.kind == .type then
    match builtinLookup imm c.info.mro.toList "__init__" with
    | .error msg => .gap msg
    | .ok none => .none
    | .ok (some v) => .entry v
  else .gap "a lookup on a type that is not a class"

/-- **The law of a record's plans of class calls** (`PyCalls.typePlan?_spec`), with `imm` making
the values: `plan` answers only for a built-in type that `typeCallPlanned` admits, with that type's
plan, `newPlanOf` and `initPlanOf`. -/
def PlanLaw {V : Type} (imm : Imm V → V) (plan : V → Option (NewPlan × (Builtin → InitPlan V))) :
    Prop :=
  ∀ v p, plan v = some p → ∃ b, v = imm (.builtin b) ∧ typeCallPlanned b = true ∧
    p = (newPlanOf b, initPlanOf imm)

end Proto

/-- What a `calls` rule may do in addition: call Python code. -/
class PyCalls (m : Type → Type 1) (V : outParam Type) extends PyReads m V where
  /-- Call a function object with an args tuple and a kwargs dict, one Python call deeper. -/
  callFunc : V → V → V → m V
  /-- Call a built-in callable (a built-in function, a built-in method, bound or not, or a native
  function) with an args tuple and a kwargs dict, through the assembly's bodies (`Impls`), inside
  a call bracket below `writes`. -/
  callBuiltin : V → V → V → m V
  /-- For a class whose call makes no request in its lookups and checks before `__new__`: what that
  call runs for `__new__`, and for `__init__` on a result of each built-in class
  (`Proto.typeCallFast`); `none` for any other value.  The default knows none. -/
  typePlan? : V → Option (NewPlan × (Builtin → InitPlan V)) := fun _ => none
  /-- `typePlan?` answers only for a built-in type that `Proto.typeCallPlanned` admits, with that
  type's plan: `Proto.newPlanOf` and `Proto.initPlanOf`.  The law fixes the plan, not the reads
  that the fast definitions make with it: TypePlanCorrect.lean proves the fast definitions with
  that plan equal to the slow ones for the records of the rule monad whose reads are the rule
  monad's.  An instance at another monad, or with reads of its own, that sets `typePlan?` must
  prove that equality itself. -/
  typePlan?_spec : Proto.PlanLaw imm typePlan? := by
    intro _ _ h; cases h

/-- What a `writes` rule may do in addition: change existing state. -/
class PyWrites (m : Type → Type 1) (V : outParam Type) extends PyCalls m V where
  /-- Set the exception being handled. -/
  setHandled : V → m Unit
  /-- Write text to standard output. -/
  write : String → m Unit
  /-- `dictSetNew` on any dict. -/
  dictSet : V → V → V → Option Hash → (V → m Bool) → m Unit
  /-- `listSetNew` on any list. -/
  listSet : V → Nat → V → m Unit
  /-- `listAppendNew` on any list. -/
  listAppend : V → V → m Unit
  /-- `listSpliceNew` on any list. -/
  listSplice : V → Nat → Nat → Array V → m Unit
  /-- `listReserveNew` on any list. -/
  listReserve : V → Nat → m Unit
  /-- `dictDeleteNew` on any dict. -/
  dictDelete : V → V → Option Hash → (V → m Bool) → m (Option V)
  /-- `dictPopitemNew` on any dict. -/
  dictPopitem : V → m (Option (V × V))
  /-- Remove every entry of the dict `d`, and clear its deletion flag. -/
  dictClear : V → m Unit
  /-- `setAddNew` on any set. -/
  setAdd : V → V → Option Hash → (V → m Bool) → m Unit
  /-- `setDiscardNew` on any set. -/
  setDiscard : V → V → Option Hash → (V → m Bool) → m Bool
  /-- `setPopNew` on any set. -/
  setPop : V → m (Option V)
  /-- `setMergeNew` on any set. -/
  setMerge : V → V → (V → V → m Bool) → m Unit
  /-- `setSubtractNew` on any set. -/
  setSubtract : V → V → (V → V → m Bool) → m Unit
  /-- `setSymUpdateNew` on any set. -/
  setSymUpdate : V → V → (V → V → m Bool) → m Unit
  /-- `setReserveNew` on any set. -/
  setReserve : V → Nat → m Unit
  /-- `setTrimNew` on any set. -/
  setTrim : V → m Unit
  /-- `setClearNew` on any set. -/
  setClear : V → m Unit
  /-- `setReplaceNew` on any set. -/
  setReplace : V → V → m Unit
  /-- Set slot `i` of the object `o` to `v`. -/
  slotSet : V → Nat → V → m Unit
  /-- Unset slot `i` of the object `o`. -/
  slotDel : V → Nat → m Unit
  /-- Set the `__name__` and `__qualname__` of the class `c`. -/
  classSetName : V → String → String → m Unit
  /-- Record that the dunder `name`, one of `__add__`, `__radd__`, `__mul__` and `__rmul__`, was
  deleted from the namespace of the class `c` (`ClassObj.numDundersDeleted`). -/
  classNoteNumDelete : V → String → m Unit
  /-- Move the class `c`'s links from the classes of `old` to those of `new`. -/
  classRelink : V → Array V → Array V → m Unit
  /-- Set the bases of the class `c`, and its `tp_base`. -/
  classSetBases : V → Array V → V → m Unit
  /-- Set the class of the running write to `__bases__` that holds the class `c`, or clear it
  (`none`). -/
  classMarkWrite : V → Option V → m Unit
  /-- Add 1 to (`true`) or take 1 from (`false`) the count of running writes to `__bases__` whose
  new bases' MROs hold the class `c`. -/
  classCountNewBase : V → Bool → m Unit
  /-- Add 1 to (`true`) or take 1 from (`false`) the count of classes over the class `c` whose
  metaclass's own `mro()` call at their creation runs. -/
  classCountReadying : V → Bool → m Unit
  /-- Add 1 to (`true`) or take 1 from (`false`) the count of reasons why CPython's write to the
  class `c` may not reach the method cache of a class below it. -/
  classCountCacheCut : V → Bool → m Unit
  /-- Replace the finished MRO of the class `c`, as a write to `__bases__` does. -/
  classSetMroState : V → ClassMro V → m Unit
  /-- Set the `__name__` of the function `f`. -/
  funcSetName : V → String → m Unit
  /-- Set the `__annotations__` of the function `f`; `none` empties it, as CPython's `NULL`. -/
  funcSetAnnotations : V → Option V → m Unit
  /-- The `__dict__` of the object `v`, made empty first if it has none yet. -/
  objEnsureDict : V → m V
  /-- Set the state of the property, `classmethod`, `staticmethod`, `super` object or cell object
  `v` to `s`, an object of the same kind. -/
  stateSet : V → NewObj V → m Unit
  /-- Write a part of the state of the exception `e`. -/
  excSet : V → ExcPart V → m Unit
  /-- Set the state of the iterator `it` to `s`. -/
  iterSet : V → IterStateG V → m Unit
  /-- Step the built-in iterator `it` of a `str` (or of a `str` subclass instance's `str`): its next
  character as a `str`, and the iterator moved on; `none` when the iterator has ended.  An abstract
  instance that doesn't know whether it has ended gives both outcomes. -/
  strIterNext : V → m (Option V)

/-- **The body of a built-in callable**, generic in the record: from its `self` (the callee itself
for a function), its args tuple and its kwargs dict, its result.  It runs at `writes`, inside the
call bracket of a caller below `writes`. -/
abbrev BuiltinImpl : Type 2 :=
  ∀ {m : Type → Type 1} {V : Type} [PyWrites m V] [PyNew m V], V → V → V → m V

/-- The method name under which a piece gives the body that makes the module `module` at its first
import (`Proto.importModule`): it makes the module object with its attributes and returns it, and
`importModule` adds it to the module table if the body hasn't. -/
def importHook (module : String) : String := s!"<import of module {module}>"

/-- Whether `name` is a module's import hook (`importHook`). -/
def isImportHook (name : String) : Bool := name.startsWith "<import of module " && name.endsWith ">"

/-- The method name of `type`'s body for `type[key]`, which CPython's `PyObject_GetItem` gives to
`Py_GenericAlias`. -/
def typeGetItemHook : String := "<subscripting the class type>"

/-- The method name of `object`'s body that gives the arguments of a union (the object `self`) as a
tuple, which `isinstance` checks in order (CPython's `_Py_union_args`), and `None` for an object
that is not a union.  `isinstance` calls it for a second argument that is an object, not a class,
whose class has no `__instancecheck__`, as a union's class has none. -/
def unionArgsHook : String := "<union args>"

/-- The method name of `type`'s body for CPython's `method_is_overloaded`: whether the class `self`
has an attribute, named by the second argument, that differs from the first argument's (a class),
which the generic slot function (`slot_nb_add`) asks before it tries a subclass's reflected dunder
first. -/
def methodOverloadedHook : String := "<method_is_overloaded>"

/-- The method name of `type`'s body for a write to a class's `__bases__` through `type`'s own
`__bases__` descriptor (CPython's `type_set_bases`): `type.__setattr__` calls it with the class as
`self` and the new value as its one argument.  A call of the descriptor itself resolves to the
plain name, so it never reaches this body. -/
def typeSetBasesHook : String := "<a write to a class's __bases__>"

/-- The method name under which a piece gives the body of the getset `name` of a dict view's class
(`mapping`): the value that reading it on an instance gives.  A call of the getset descriptor
itself resolves to the plain name, so it never reaches this body. -/
def getsetHook (name : String) : String := s!"<getset {name}>"

/-- The bodies of the built-in callables, which `Assembly` joins from each piece's part: by
built-in function, by built-in type and method name, and by native function's key. -/
structure Impls : Type 2 where
  function : Builtin → Option BuiltinImpl := fun _ => none
  method : Builtin → String → Option BuiltinImpl := fun _ _ => none
  native : String → Option BuiltinImpl := fun _ => none

/-- What a call that can suspend gives: its result, or the frames of the built-in step machines
that it suspended, the outermost first. -/
inductive CallStep (S V : Type) where
  | done (v : V)
  | suspend (frames : List S)

/-- **A loop state `S` that holds a piece's part `P`**: `Assembly` joins the pieces' loop states, one
constructor per piece, and each piece reaches its own frames through `inj` and `proj`. A `proj` that
gives `none` is another piece's frame. -/
class HasLoopPart (S : Type) (P : Type) where
  inj : P → S
  proj : S → Option P
  proj_inj : ∀ p, proj (inj p) = some p
  inj_of_proj : ∀ s p, proj s = some p → s = inj p

/-- **The built-in step machines of every piece, at the joined loop state `S`**, which `Assembly`
instantiates: the first step of the machine of a built-in callable `f` called with `args` and
`kwargs`, `none` when `f` is not a step machine; and the resume entry, which resumes the machine
that the frame names, with the frames of its inner calls. -/
class PyMachines (m : Type → Type 1) (V : outParam Type) (S : Type) where
  startStep : V → V → V → m (Option (CallStep S V))
  resume : S → List S → m (CallStep S V)


end

end StrataPython.Dyn.Sem
