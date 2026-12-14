/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem
public import StrataPython.Dyn.Sem.Dict
public import StrataPython.Dyn.Sem.Set

set_option autoImplicit false

/-!
# Objects and the store

A mutable Python object (`Obj σ`) has a class, an optional `__dict__` (a dict object), the values
of its `__slots__`, and a payload that holds its built-in state.  The store (`ObjStore σ`) is an
array of objects that only grows; an object's id is its index.

Machine cells and closures live only in function objects (`FuncObj σ`), which hold their code
(`FuncCode σ`), and in the module table of the world.  So the objects take the run token `σ`, and
`Value` doesn't: a value holds only object ids.

`ObjG F` is an object whose function payload is an `F`.  The store holds `Obj σ`, whose function
payload holds a closure; the primitives of the rules make and change `ObjData`, whose function
payload is empty, so that no rule makes a function object other than `mkClosure` and
`mkClosureWithDefaults`.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec

@[expose] public section

/-- What a native function is to `type()`: a Python function, or one of CPython's C kinds. -/
inductive NativeKind where
  | function
  | wrapperDescriptor
  | methodWrapper
  | builtinFunctionOrMethod
  | methodDescriptor
  deriving DecidableEq, Repr, Inhabited

/-- A function with a Lean body: the key of its body in the assembly's list of native
functions, what it captured, its attributes, and the attribute names whose read gaps. -/
structure NativeFn where
  key : String
  kind : NativeKind
  captured : Array Value := #[]
  name : String
  qualname : String
  module : String
  defaults : Option Value := none
  kwdefaults : Option Value := none
  gapped : Array String := #[]
  /-- For a descriptor (a wrapper or method descriptor), the class whose instances it binds. -/
  owner : Option Value := none
  deriving Repr, Inhabited

/-- How `type.__new__` treats a class as a base of a new class: allowed; CPython's `TypeError`
("type 'X' is not an acceptable base type"), for a class without `Py_TPFLAGS_BASETYPE`; or a gap,
for a class whose subclasses the model doesn't follow. -/
inductive BaseRule where
  | allowed
  | notAcceptable
  | gap
  deriving DecidableEq, Repr, Inhabited

/-- A class's method resolution order after the class itself, with how it was made. -/
inductive ClassMro (V : Type) where
  /-- C3 of the bases, as `type.mro` computes it. -/
  | c3 (tail : Array V)
  /-- A metaclass's own `mro()` result: C3's classes in another order. -/
  | custom (tail : Array V)
  /-- `type.__new__` made the class and runs the metaclass's `mro()`: CPython's `tp_mro` is NULL
  while the class is readying. -/
  | readying
  /-- The class's `mro()` raised (a metaclass's own, or `type.mro` with C3's `TypeError`), or its
  result failed CPython's checks: `tp_mro` stays NULL. -/
  | failed
  /-- The MRO that a running write to `__bases__` has given the class, which that write holds
  (`basesWrite`). CPython's `tp_mro` is this new MRO while the write runs, but the class's type
  slots follow its old MRO until the write ends. A write to a special name of the class, or of a
  class from which the lists of subclasses lead to it, gaps meanwhile (`Proto.typeSetAttr`; the
  class written stays in its old bases' lists while the write runs). The write stores the class's
  final state when it ends, or the old one when it raises. The tail is the new `tp_mro` after the
  class itself; the `reset` state around it is the model's own bookkeeping, not Python state. -/
  | reset (tail : Array V)
  deriving Repr, Inhabited

/-- Whether the MRO is `readying`. -/
def ClassMro.isReadying {V : Type} : ClassMro V → Bool
  | .readying => true
  | .c3 _ | .custom _ | .failed | .reset _ => false

/-- Whether `classSetMro` may finish a class whose MRO is `old` with the MRO `new`: only from
`readying`, to `c3`, `custom` or `failed`.  A write to `__bases__` replaces a finished MRO with
`classSetMroState` instead. -/
def ClassMro.finishes {V : Type} (old new : ClassMro V) : Bool :=
  old.isReadying && match new with
    | .c3 _ | .custom _ | .failed => true
    | .readying | .reset _ => false

/-- A class made by `__build_class__` or by a module's builder.  Its metaclass is the object's
class. -/
structure ClassObj where
  name : String
  qualname : String
  module : String
  bases : Array Value
  /-- Its `tp_base`: the base of `bases` whose layout its instances extend, as `type.__new__`
  chose it with `best_base`, or as a write to its `__bases__` chose it (a write that raises puts
  the old one back). -/
  base : Value
  /-- Its method resolution order after the class itself.  It is set when the class is allocated,
  except for a class whose metaclass has its own `mro()`: that class is `readying` until
  `classSetMro` finishes it once, when the `mro()` call returns or raises.  After that, only a write
  to the `__bases__` of the class, or of a class that it reaches through its bases, changes it,
  which gives it the state `reset` while it runs.  No such write changes which classes with slots
  of their own the MRO holds, nor the class's solid base or number of slots. -/
  mro : ClassMro Value
  /-- Its namespace: a dict object, which no rule hands to Python code (`C.__dict__` is a
  mappingproxy over it, and a `classDict` handle names its class, never `ns`). Its keys are all
  exact `str`s: `typeNew` stops with a gap on any other key, and every other write takes a
  `String` name. A piece that makes a class puts into it, or gaps, the entries that CPython's type
  dict holds: `__doc__`, `__module__` for every class except one that CPython defines statically in
  C, and `__new__` for a type with a `tp_new`. -/
  ns : ObjId
  /-- The nearest class in its base chain whose instances have a layout of their own; `None` when
  that is the class itself (a class with slots of its own, or a C type that a piece makes). -/
  solidBase : Value
  /-- Whether its instances get a `__dict__`. -/
  instanceDict : Bool := true
  /-- Its own slot names, each with a `member` descriptor in the namespace. -/
  slots : Array String := #[]
  /-- Whether CPython's namespace of the class may hold the `__weakref__` entry that `type.__new__`
  puts there (`ClassData.weakrefEntry`). -/
  weakrefEntry : Bool := true
  /-- `setattr` and `delattr` on the class raise `TypeError`. -/
  immutable : Bool := false
  /-- Names whose lookup gaps. -/
  gapped : Array String := #[]
  /-- `setattr` and `delattr` on the class gap. -/
  writesGap : Bool := false
  /-- The generic attribute writes and deletions on its instances gap. -/
  instanceWritesGap : Bool := false
  /-- A C-level type name for messages. -/
  tpName : Option String := none
  /-- Whether it defines `__del__`. -/
  hasDel : Bool := false
  /-- How a new class may have this class as a base. -/
  asBase : BaseRule := .allowed
  /-- Whether a piece makes this class as a C type, whose instances only its own `__new__` makes. Each
  such C type has fields of its own in CPython, so it is its own solid base. -/
  cType : Bool := false
  /-- Which of `__add__`, `__radd__`, `__mul__` and `__rmul__` were deleted from the class's
  namespace after the class was made: CPython may then keep a number slot that the namespace no
  longer shows (`update_one_slot`). -/
  numDundersDeleted : List String := []
  /-- The classes that have this class as a base, in the order in which they were linked; a class
  linked again goes to the end. For a class that `type.__new__` makes, this is CPython's order of
  `tp_subclasses`. A model's class is made at its first use in a run, so it doesn't have CPython's
  links: it has only the classes made since, in the order the run made them. -/
  subclasses : Array Value := #[]
  /-- Whether its instances take weak references (CPython's `tp_weaklistoffset ≠ 0`). Only
  `type.__new__` sets it, for its classes over `object` and over such classes, whose lay-out facts
  the model knows. `none` means that the model doesn't know it, so two `none`s are no evidence that
  two classes agree. -/
  weakrefs : Option Bool := none
  /-- How many running writes to a class's `__bases__` have this class in the MRO of one of their
  new bases. A write that would change this class's MRO meanwhile gaps. It is not Python state. -/
  newBaseOf : Nat := 0
  /-- How many classes with this class as a base are in their metaclass's own `mro()` call at their
  creation, before `type.__new__` links them under their bases. A write to this class's `__bases__`
  meanwhile gaps. It is not Python state. -/
  readyingSubclasses : Nat := 0
  /-- The class whose running write to `__bases__` holds this class, if one does: the class itself
  while its own write runs, or the class whose write recomputes this class's MRO
  (`Builtins.visitSubclasses`). It keeps that class rather than a flag, so that a write can tell the
  classes that it holds from those that another write holds. It is not Python state. -/
  basesWrite : Option Value := none
  /-- How many reasons there are why CPython's write to this class may not reach the method cache
  of a class below it. Each comes from a write to `__bases__`. Python code that ran during that
  write may have given the written class, or a class below it, CPython's method-cache tag through
  the written class's new bases, while the lookups walked the old MROs. Or the write recomputed
  this class, or a class below it, whose metaclass has its own `mro`, and CPython then cleared only
  that class's own tag. Every write to this class's namespace gaps while the count is above 0: an
  attribute write, a read of its never-set `__annotations__`, which writes the namespace, and a
  module port's write of its `__module__` or `__doc__`. It is not Python state. -/
  cacheCuts : Nat := 0

instance : Inhabited ClassObj :=
  ⟨⟨"", "", "", #[], .none, .c3 #[], 0, .none, true, #[], true, false, #[], false,
  false, none, false, .allowed, false, [], #[], none, 0, 0, none, 0⟩⟩

/-- The code of a translated function, with its cells bound in, and the defaults that its calls
pass to it.  The defaults exist only in the constructor whose code takes them. -/
inductive FuncCode (σ : Type) [Store σ] where
  /-- A function made by `py.mkClosure`, whose code takes `args` and `kwargs`.  The IR doesn't
  give its defaults: reads of its `__defaults__` and `__kwdefaults__` stop with a gap. -/
  | plain (f : FnRef σ [Value, Value] (Except Value Value))
  /-- A function made by `py.mkClosureWithDefaults`, with its `__defaults__` (a tuple or `None`)
  and its `__kwdefaults__` (a dict or `None`), whose code takes them, then `args` and `kwargs`. -/
  | withDefaults (f : FnRef σ [Value, Value, Value, Value] (Except Value Value))
      (defaults kwdefaults : Value)

/-- A translated function: its code, its `__name__`, and its `__module__`, the value of its
module's `__name__` global when it was made. -/
structure FuncObj (σ : Type) [Store σ] where
  code : FuncCode σ
  name : String
  module : Value
  /-- Its captures as `__closure__` shows them: `some #[]` when it captures nothing, `some cs`
  when every capture is a cell object, with `cs` their objects in capture order, and `none` when
  some capture is a machine cell. -/
  freeCells : Option (Array Value)
  /-- Its `__annotations__`: `none` until a read or a write gives it a dict, and after a deletion or a
  write of `None`. -/
  annotations : Option Value := none
  /-- Whether it is a translated class body, which `__build_class__` runs on a namespace: set when
  the function is made, from its name `<body>`, and changed by no write of `__name__`. -/
  classBody : Bool := false

/-- The state of an exception: its `args`, its chaining, and the fields of its class
(`StopIteration.value`, `NameError.name`, …) by name. -/
structure ExcState where
  args : Value := .tuple #[]
  context : Value := .none
  cause : Value := .none
  suppressContext : Bool := false
  traceback : Value := .none
  fields : Array (String × Value) := #[]
  deriving Repr, Inhabited

/-- What one activation of a looping operation gives: its result, or the state that the next
activation goes on from. -/
inductive LoopStep (S α : Type) where
  | done (a : α)
  | more (s : S)

/-- The state of a built-in iterator or view, its values of the type `V`. Every iterator but a
`zip` and an `enumerate` moves to `done` when it ends, and to `failed` after a size error, so that
a later `next` gives the same answer, as CPython's iterators do; a `zip` and an `enumerate` call
their inner iterators again at every step, as CPython's `zip_next` and `enum_next` do. -/
inductive IterStateG (V : Type) where
  /-- An iterator of the type `kind` over the sequence `target` (a list, tuple, `str` or
  `bytes`), at `index`. -/
  | seq (kind : Builtin) (target : V) (index : Nat)
  /-- A range iterator: the next value, the step, and the number of values left. -/
  | range (kind : Builtin) (next step : Int) (left : Nat)
  /-- An iterator of the type `kind` over the dict `target`, at `index` of its entries, with the
  size and the keys' version it started with. -/
  | dict (kind : Builtin) (target : V) (index size keysVersion : Nat)
  /-- A set iterator over `target`, at `index` of the table's slots, with the size it started
  with and the number of members it has given. -/
  | set (target : V) (index size seen : Nat)
  /-- CPython's `iterator` over an object with `__getitem__` and no `__iter__`, at `index`. -/
  | getItem (target : V) (index : Nat)
  /-- A view of the type `kind` of a dict. -/
  | view (kind : Builtin) (target : V)
  /-- A `zip` over the iterators `iters`, and whether it is `strict`. -/
  | zip (iters : Array V) (strict : Bool)
  /-- An `enumerate` over the iterator `iter`, with the count of its next item. -/
  | enumerate (iter : V) (count : Int)
  /-- A reverse iterator of the type `kind` (`reversed` or `list_reverseiterator`) over the
  sequence `target`, at `index`, the next item's. -/
  | reversed (kind : Builtin) (target : V) (index : Int)
  /-- A reverse iterator of the type `kind` over the dict `target`, at `index` of its entries,
  with the size and the keys' version it started with, and `left`, the number of items it may
  still give (CPython's `di_used` and `di->len`). -/
  | dictReversed (kind : Builtin) (target : V) (index : Int) (size keysVersion left : Nat)
  /-- `iter(func, sentinel)`. -/
  | callable (func sentinel : V)
  /-- An iterator of the type `kind` after a size error with the message `msg`. -/
  | failed (kind : Builtin) (msg : String)
  /-- An iterator of the type `kind` that has ended. -/
  | done (kind : Builtin)
  deriving Repr, Inhabited

/-- The state of a built-in iterator in the store. -/
abbrev IterState := IterStateG Value

/-- The kind of a module object, which says where its attributes are. -/
inductive ModuleKind (V : Type) where
  /-- The `builtins` module: its attributes are the entries of the `builtins` dict. -/
  | builtins
  /-- A translated program's module: its attributes are the entries of its namespace dict, which the
  module table holds. -/
  | translated
  /-- A module that a piece's body made (`importHook`): the attributes that the body gave it. -/
  | made (attrs : Array (String × V))
  deriving Repr, Inhabited

/-- What a `super` object is bound to: its type argument `thisType`, its object `obj`, and its start
type `start`, whose MRO it searches after `thisType` (CPython's `type`, `obj` and `obj_type`, which
`super.__init__` sets: the first two from its arguments, `start` from `supercheck`). -/
structure SuperBinding (V : Type) where
  thisType : V
  obj : V
  start : V
  deriving Repr, Inhabited

/-- A module object: its name, whether reads of some names and every write gap, and its kind. -/
structure ModuleObj where
  name : String
  gapped : Array String := #[]
  writesGap : Bool := false
  kind : ModuleKind Value
  deriving Repr, Inhabited

/-- The built-in state of an object, whose function payload is an `F`. -/
inductive PayloadG (F : Type) where
  /-- An instance of a user class. -/
  | plain
  /-- A list: its elements, and a counter that moves at every change of its length and at each
  preallocation, where CPython may change the list's `allocated`, which `list.sort` checks. -/
  | list (elems : Array Value) (resizes : Nat)
  | dict (d : DictTable)
  | set (s : SetTable)
  /-- A frozenset, `closed` once built: only an open one takes writes, and only a closed one is read
  as a value (hashed, compared, iterated). -/
  | frozenset (s : SetTable) (closed : Bool)
  /-- The built-in part of an instance of a subclass of `tuple`, `str`, `int`, `float` or
  `bytes`. -/
  | tuple (elems : Array Value)
  | str (s : PyStr)
  | int (i : Int)
  | float (bits : UInt64)
  | bytes (b : Array UInt8)
  | cls (c : ClassObj)
  | func (f : F)
  | native (f : NativeFn)
  | exc (e : ExcState)
  /-- An iterator; for one over a non-ASCII `str`, also the index of its next character and that
  character's byte offset, a cache that holds only while the index is the state's own. -/
  | iter (it : IterState) (strPos : Option (Nat × Nat))
  | module (m : ModuleObj)
  | property (fget fset fdel doc : Value)
  /-- A `classmethod` with its callable; `none` until `__init__` sets it (CPython's `NULL`). -/
  | classmethod (f : Option Value)
  /-- A `staticmethod` with its callable; `none` until `__init__` sets it. -/
  | staticmethod (f : Option Value)
  /-- A `super` object with its binding; `none` until `__init__` sets it (CPython's `NULL`s). -/
  | super (b : Option (SuperBinding Value))
  /-- An object without a dict, whose state the semantics doesn't model yet. -/
  | opaque (tag : String) (state : Array Value)
  /-- The descriptor of slot `index` of the class `owner`. -/
  | member (owner : Value) (name : String) (index : Nat)
  /-- A read-only view of the dict `d`: the `__dict__` of the class `owner`, one of the two kinds
  of mappingproxy (`ObjView.mappingProxy`). -/
  | mappingProxy (d owner : Value)
  /-- A read-only view of a plain dict `d`, such as a dict view's `mapping`, as
  `allocMappingProxy` makes it: the other kind of mappingproxy (`ObjView.mappingProxy`). -/
  | dictProxy (d : Value)
  /-- A cell object, CPython's `cell`: what is stored in it, `none` while it is empty. -/
  | cell (contents : Option Value)
  /-- The own dict of the class `owner`, which `type.__new__` puts into a `__classdict__` cell: a
  dict whose entries are the class's attributes, read from its namespace. It holds no table of its
  own. -/
  | classDict (owner : Value)

instance {F : Type} : Inhabited (PayloadG F) := ⟨.plain⟩

/-- An object whose function payload is an `F`. -/
structure ObjG (F : Type) where
  /-- Its class: a built-in type or a class object. -/
  cls : Value
  /-- Its `__dict__`, a dict object, if it has one. -/
  dict : Option ObjId := none
  /-- The values of its `__slots__` (`undef` while unset), in layout order. -/
  slots : Array Value := #[]
  payload : PayloadG F

instance {F : Type} : Inhabited (ObjG F) := ⟨⟨.none, none, #[], .plain⟩⟩

/-- An object's contents as a rule makes them: no function payload. -/
abbrev ObjData := ObjG Empty

/-- A payload as a rule writes it: no function payload. -/
abbrev PayloadData := PayloadG Empty

/-- An object of the store. -/
abbrev Obj (σ : Type) [Store σ] := ObjG (FuncObj σ)

/-- The payload of an object of the store. -/
abbrev ObjPayload (σ : Type) [Store σ] := PayloadG (FuncObj σ)

/-- A dict payload's table changed by `f`; any other payload as it is.  The table is changed in
place when the payload is not shared. -/
def PayloadG.modDict {F : Type} (f : DictTable → DictTable) : PayloadG F → PayloadG F
  | .dict t => .dict (f t)
  | p => p

/-- A list payload's elements and resize count changed by `f`; any other payload as it is. -/
def PayloadG.modList {F : Type} (f : Array Value → Nat → Array Value × Nat) :
    PayloadG F → PayloadG F
  | .list xs n => let (xs', n') := f xs n; .list xs' n'
  | p => p

/-- A set or frozenset payload's table changed by `f`; any other payload as it is. -/
def PayloadG.modSet {F : Type} (f : SetTable → SetTable) : PayloadG F → PayloadG F
  | .set t => .set (f t)
  | .frozenset t c => .frozenset (f t) c
  | p => p

/-- A payload with an empty function payload, as one with any. -/
def PayloadG.lift {F : Type} : PayloadData → PayloadG F
  | .plain => .plain
  | .list e n => .list e n
  | .dict d => .dict d
  | .set s => .set s
  | .frozenset s c => .frozenset s c
  | .tuple e => .tuple e
  | .str s => .str s
  | .int i => .int i
  | .float b => .float b
  | .bytes b => .bytes b
  | .cls c => .cls c
  | .func f => nomatch f
  | .native f => .native f
  | .exc e => .exc e
  | .iter it c => .iter it c
  | .module m => .module m
  | .property a b c d => .property a b c d
  | .classmethod f => .classmethod f
  | .staticmethod f => .staticmethod f
  | .super b => .super b
  | .opaque t s => .opaque t s
  | .member o n i => .member o n i
  | .mappingProxy d o => .mappingProxy d o
  | .dictProxy d => .dictProxy d
  | .cell c => .cell c
  | .classDict o => .classDict o

/-- A payload as a rule sees it: a function payload is seen as `none`. -/
def PayloadG.data? {F : Type} : PayloadG F → Option PayloadData
  | .plain => some .plain
  | .list e n => some (.list e n)
  | .dict d => some (.dict d)
  | .set s => some (.set s)
  | .frozenset s c => some (.frozenset s c)
  | .tuple e => some (.tuple e)
  | .str s => some (.str s)
  | .int i => some (.int i)
  | .float b => some (.float b)
  | .bytes b => some (.bytes b)
  | .cls c => some (.cls c)
  | .func _ => none
  | .native f => some (.native f)
  | .exc e => some (.exc e)
  | .iter it c => some (.iter it c)
  | .module m => some (.module m)
  | .property a b c d => some (.property a b c d)
  | .classmethod f => some (.classmethod f)
  | .staticmethod f => some (.staticmethod f)
  | .super b => some (.super b)
  | .opaque t s => some (.opaque t s)
  | .member o n i => some (.member o n i)
  | .mappingProxy d o => some (.mappingProxy d o)
  | .dictProxy d => some (.dictProxy d)
  | .cell c => some (.cell c)
  | .classDict o => some (.classDict o)

/-- An object with an empty function payload, as one with any. -/
def ObjG.lift {F : Type} (o : ObjData) : ObjG F := { o with payload := o.payload.lift }

/-- The objects, by id. -/
structure ObjStore (σ : Type) [Store σ] where
  objs : Array (Obj σ) := #[]

instance {σ : Type} [Store σ] : Inhabited (ObjStore σ) := ⟨{}⟩

namespace ObjStore
variable {σ : Type} [Store σ]

/-- The number of objects. -/
def size (s : ObjStore σ) : Nat := s.objs.size

/-- The object `id`, if it exists. -/
def get? (s : ObjStore σ) (id : ObjId) : Option (Obj σ) := s.objs[id]?

/-- The store with a new object `o`, and its id. -/
def alloc (s : ObjStore σ) (o : Obj σ) : ObjStore σ × ObjId :=
  -- The id is read before the push, so that the push changes the array in place.
  let id := s.objs.size
  (⟨s.objs.push o⟩, id)

/-- The store with the object `id` changed by `f`; unchanged if there is no such object. -/
def update (s : ObjStore σ) (id : ObjId) (f : Obj σ → Obj σ) : ObjStore σ :=
  ⟨s.objs.modify id f⟩

end ObjStore

end

end StrataPython.Dyn.Sem
