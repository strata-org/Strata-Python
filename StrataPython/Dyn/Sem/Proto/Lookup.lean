/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Values
public import StrataPython.Dyn.Sem.Generated.Names

set_option autoImplicit false

/-!
# Lookups on types, calls and descriptors

Generic over the record of primitives, the parts of CPython 3.12's object protocol that every
operator needs:

* `lookupType t name`, CPython's `_PyType_Lookup`: the first class of `t`'s MRO whose namespace
  has `name`, a user class's namespace dict or a built-in type's table (`Builtin.ownNames`);
* `callN f args kwargs`, CPython's `PyObject_Call`, and `typeCallN`, `type.__call__`
  (`typeCallSlow`), which takes `typeCallFast` on a built-in type whose call the record knows
  (`PyCalls.typePlan?`): the same requests, with the pure lookups before `__new__` and around
  `__init__` taken from the type's plan (`newPlanOf`, `initPlanOf`);
* `descrGetN d obj type`, the `__get__` of each kind of descriptor: functions bind as methods,
  built-in methods bind to their object, `classmethod`, `staticmethod`, `property`, slots'
  `member` descriptors, the getsets of built-in types that this piece models, and a user class's
  `__get__`.

An entry of a built-in type's table that no piece models yet stops with a gap.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- The gap of a value whose type is a user class, where the model doesn't follow its dunders. -/
def userGap : String := "the dunder protocol of a user class is not modelled yet"

/-- The gap of an `__index__` that returns a `bool` or an instance of a subclass of `int`: CPython
accepts it with a `DeprecationWarning`, which records the warning in the module's
`__warningregistry__`. -/
def indexWarnGap : String :=
  "an __index__ that returns a strict subclass of int, which warns, is not modelled yet"

/-- The class `v`, as generic code sees it, if it is a class object. -/
def classData? [PyReads m V] (v : V) : m (Option (ClassData V)) := do
  match ← PyReads.objView v with
  | some (.cls c) => pure (some c)
  | _ => pure none

/-- Whether `v` is a class: a built-in type or a class object. -/
def isType [PyReads m V] (v : V) : m Bool := do
  match ← PyPure.immView v with
  | some (.builtin b) => pure (b.info.kind == .type)
  | some _ => pure false
  | none => return (← classData? v).isSome

/-- The MRO of the class `t`, the class first; `none` if `t` is not a class. -/
def mroOf [PyReads m V] (t : V) : m (Option (Array V)) := do
  match ← PyPure.immView t with
  | some (.builtin b) =>
    if b.info.kind == .type then
      pure (some (b.info.mro.map fun c => PyPure.imm (m := m) (.builtin c)))
    else pure none
  | some _ => pure none
  | none => match ← classData? t with
    | some c => return some (#[t] ++ (← c.mro.tailOrGap))
    | none => return none

/-- The MRO of the class `t`, the class first, as CPython's `tp_mro` holds it: `mroOf`, except
for a class that a running `__bases__` write has recomputed (`reset`), whose `tp_mro` is the new
MRO while its type slots still follow the old one. -/
def mroRawOf [PyReads m V] (t : V) : m (Option (Array V)) := do
  if let some { mro := .reset tail, .. } ← classData? t then return some (#[t] ++ tail)
  mroOf t

/-- The `__name__` of the class `t`. -/
def classNameRaw [PyReads m V] (t : V) : m String := do
  match ← PyPure.immView t with
  | some (.builtin b) => pure b.info.name
  | _ => match ← classData? t with
    | some c => pure c.name
    | none => PyPure.gap "the name of a class that is not a class"

/-- The `__name__` of the class `t`, for a message.  CPython cuts a name in a message at 50, 100 or
200 bytes of its UTF-8 text, by the message; a name longer than 50 bytes stops with a gap. -/
def classNameOf [PyReads m V] (t : V) : m String := do
  let n ← classNameRaw t
  if n.utf8ByteSize > 50 then PyPure.gap "a message with a class name longer than 50 bytes is not modelled yet"
  pure n

/-- The `__qualname__` of the class `t`, for a message, as `classNameOf`. -/
def classQualnameOf [PyReads m V] (t : V) : m String := do
  let n ← match ← PyPure.immView t with
    | some (.builtin b) => pure b.info.qualname
    | _ => match ← classData? t with
      | some c => pure c.qualname
      | none => PyPure.gap "the name of a class that is not a class"
  if n.utf8ByteSize > 50 then PyPure.gap "a message with a class name longer than 50 bytes is not modelled yet"
  pure n

/-- The `tp_name` of the class `c`: a built-in type's name, or a user class's. -/
def tpNameOf [PyReads m V] (c : V) : m String := do
  match ← PyPure.immView c with
  | some (.builtin b) => pure b.info.tpName
  | _ => match ← classData? c with
    | some cd => pure (cd.tpName.getD cd.name)
    | none => PyPure.gap "the tp_name of a value that is not a class"

/-- The `tp_name` of the class `c`, as CPython's messages give it: a built-in type's, the one that
a piece gives its class (`ClassData.tpName`), or else the class's `__name__`; as `classNameOf`, a
name longer than 50 bytes stops with a gap. -/
def classTpName [PyReads m V] (c : V) : m String := do
  let n ← match ← PyPure.immView c with
    | some (.builtin b) => pure (if b.info.tpName.isEmpty then b.info.name else b.info.tpName)
    | _ => match ← classData? c with
      | some { tpName := some n, .. } => pure n
      | _ => classNameOf c
  if n.utf8ByteSize > 50 then PyPure.gap "a message with a class name longer than 50 bytes is not modelled yet"
  pure n

/-- The `tp_name` of the type of `v`, as CPython's messages give it (`classTpName`). -/
def typeName [PyReads m V] (v : V) : m String := do
  classTpName (← PyReads.classOf v)

/-- `cls`, the value of a zero-argument `super()`'s `__class__` cell, if it is a class; else
CPython's `RuntimeError` from `super_init_without_args`, which names the `tp_name` of the value's
class in full (CPython formats it with `%s`, so a long name isn't cut). -/
def requireSuperClass [PyReads m V] (cls : V) : m V := do
  if ← isType cls then return cls
  raiseBuiltin "RuntimeError" s!"super(): __class__ is not a type ({← tpNameOf (← PyReads.classOf cls)})"

/-- The name of `v`'s type as Argument Clinic's `_PyArg_BadArgument` gives it: `None` for `None`. -/
def argTypeName [PyReads m V] (v : V) : m String := do
  if (← PyPure.immView v) matches some .none then pure "None" else typeName v

/-- `v` as a Lean `str`, if it is one. -/
def str? [PyPure m V] (v : V) : m (Option String) := do
  match ← PyPure.immView v with
  | some (.str s) => pure (some s.s)
  | _ => pure none

/-- `v` as a Lean `str` if it is a `str`, and `none` if it is neither a `str` nor an instance of a
subclass of `str`.  An instance of a subclass of `str`, which CPython accepts where it asks for a
`str`, stops with a gap that names `what`: the class's MRO holds `str`, or `v` holds a built-in
`str` part. -/
def strArg? [PyReads m V] (what : String) (v : V) : m (Option String) := do
  if let some s ← str? v then return some s
  let mro := (← mroOf (← PyReads.classOf v)).getD #[]
  if (← PyReads.strView v).isSome ||
      (← mro.anyM fun c => return (← PyPure.immView c) matches some (.builtin .str)) then
    PyPure.gap s!"{what} that is an instance of a subclass of str is not modelled yet"
  return none

/-- `checkKwargs`'s step over the kwargs entry `e`. -/
def checkKwargsStep [PyReads m V] (_ : Unit) (e : V × V × Hash) : m Unit := do
  let (k, _, _) := e
  match ← PyPure.immView k with
  | some (.str _) => pure ()
  | some _ => raiseBuiltin "TypeError" "keywords must be strings"
  | none => do
    discard <| strArg? "a keyword" k
    raiseBuiltin "TypeError" "keywords must be strings"

/-- `TypeError` if a key of the kwargs dict `kwargs` is not a `str`, as CPython's
`_PyStack_UnpackDict` raises it; a key that is an instance of a subclass of `str`, which CPython
accepts, stops with a gap.  The record's fold takes the keys that it knows to be exactly `str`s
with a loop (`checkKwargs_eq` at the rule monad). -/
def checkKwargs [PyReads m V] (kwargs : V) : m Unit := do
  PyPure.segFoldA (PyPure.strKeyPassFast m) checkKwargsStep ()
    (← PyReads.dictEntries kwargs).toList

/-- Whether every key of the entries `es` is exactly a `str`, after viewing each one: the record's
fold takes the keys that it knows to be immediates with a loop (`allStrKeys_eq` at the rule
monad). -/
def allStrKeys [PyPure m V] (es : Array (V × V × Hash)) : m Bool :=
  PyPure.segFoldA
    (fun allStr e => (PyPure.immViewFast? (m := m) e.1).map fun i =>
      if i matches .str _ then allStr else false)
    (fun allStr (k, _, _) => do
      if !((← PyPure.immView k) matches some (.str _)) then return false
      return allStr)
    true es.toList

/-- A gap when the kwargs dict `kwargs` has a key that isn't a `str` and the callee `f` is neither
a Python function nor a bound method: CPython checks the keys where the callee's own call path
unpacks them, so which error a built-in raises first depends on the built-in. -/
def kwargsKeysGap [PyReads m V] (f kwargs : V) : m Unit := do
  if (← PyReads.dictLen kwargs) == 0 then return
  let allStr ← allStrKeys (← PyReads.dictEntries kwargs)
  if allStr then return
  match ← PyPure.immView f with
  | some (.method ..) => pure ()
  | some _ => PyPure.gap "a call of a built-in with a keyword that is not a str is not modelled yet"
  | none => match ← PyReads.objView f with
    | some (.func ..) => pure ()
    | _ => PyPure.gap "a call of a built-in with a keyword that is not a str is not modelled yet"

/-- The entry `name` of the built-in type `t`'s own table: a descriptor, `None`, or a gap for a
value the model doesn't hold; `none` if the table has no such name. -/
def builtinEntry [PyPure m V] (t : Builtin) (name : String) : m (Option V) := do
  match t.ownNames.find? (·.1 == name) with
  | none => pure none
  | some (_, k) => match k.descr? with
    | some d => pure (some (PyPure.imm (m := m) (.descr t name d)))
    | none => match k with
      | .builtinMethod =>
        pure (some (PyPure.imm (m := m) (.bound (PyPure.imm (m := m) (.builtin t)) t name .method)))
      | .noneValue => pure (some (PyPure.imm (m := m) .none))
      | _ => PyPure.gap s!"the attribute {t.info.name}.{name} is not modelled yet"

/-- The value of the `str` key `name` in the dict `d`; a dict whose keys may run user code is not
read. -/
def dictFindStr [PyReads m V] (d : V) (name : String) : m (Option V) := do
  let k := PyPure.imm (m := m) (.str (.ofString name))
  PyReads.dictFind d k none fun _ =>
    PyPure.gap "a namespace whose keys run user code is not modelled yet"

/-- The entry `name` of the namespace of the class `c` (a class object or a built-in type), if it
has one; a gap for a name that the class gaps.  `k` is `name` as a `str` key, built once for a walk
of several classes. -/
def lookupOwnK [PyReads m V] (c : V) (name : String) (k : V) : m (Option V) := do
  match ← PyPure.immView c with
  | some (.builtin b) => builtinEntry b name
  | _ => match ← classData? c with
    | some cd =>
      if cd.gapped.contains name then
        PyPure.gap s!"the attribute {cd.name}.{name} is not modelled yet"
      let found ← PyReads.dictFind cd.ns k none fun _ =>
        PyPure.gap "a namespace whose keys run user code is not modelled yet"
      -- `type.__new__` always puts `__doc__` and `__module__` into a class's namespace, so a class
      -- without one is one that a piece made, whose entry CPython's type dict may hold.
      if found.isNone && (name == "__doc__" || name == "__module__") then
        PyPure.gap s!"the attribute {cd.name}.{name} is not modelled yet"
      return found
    | none => pure none

/-- The first entry `name` along the classes `mro`, with `k` as in `lookupOwnK`. -/
def lookupMroK [PyReads m V] (mro : List V) (name : String) (k : V) : m (Option V) :=
  match mro with
  | [] => pure none
  | c :: rest => do
    if let some v ← lookupOwnK c name k then return some v
    lookupMroK rest name k

/-- The first entry `name` along the classes `mro`. -/
def lookupMro [PyReads m V] (mro : List V) (name : String) : m (Option V) :=
  lookupMroK mro name (PyPure.imm (m := m) (.str (.ofString name)))

/-- **`_PyType_Lookup(t, name)`**: the first entry `name` along the MRO of the class `t`. -/
def lookupType [PyReads m V] (t : V) (name : String) : m (Option V) := do
  let some mro ← mroOf t | PyPure.gap "a lookup on a type that is not a class"
  lookupMro mro.toList name

/-- The first class along the MRO of `type(v)` whose own namespace defines `name`, if any. -/
def ownerAlongMro? [PyReads m V] (v : V) (name : String) : m (Option V) := do
  let some mro ← mroOf (← PyReads.classOf v) |
    PyPure.modelInvariant "the type of a value has no MRO"
  let k := PyPure.imm (m := m) (.str (.ofString name))
  for c in mro do
    if (← lookupOwnK c name k).isSome then return some c
  return none

/-- The `tp_name` of the first class along the MRO of the class `cls` that a piece makes as a C
type (`ClassData.cType`), if there is one: a subclass of a C type is made by the C type's
`tp_new`. -/
def cTypeAlong [PyReads m V] (cls : V) : m (Option String) := do
  let some mro ← mroOf cls | return none
  for c in mro do
    if let some cd ← classData? c then
      if cd.cType then return some (cd.tpName.getD cd.name)
  return none

/-- A gap for a read of `__new__` on the class `cls` that would give `object.__new__`, when `cls` is
a C type that a piece makes or a subclass of one (`cTypeAlong`): CPython raises when that
`object.__new__` is called ("object.__new__(X) is not safe"), which the model doesn't follow. -/
def cTypeNewGap [PyReads m V] (cls : V) : m Unit := do
  let some n ← cTypeAlong cls | return
  let viaObject ← match ← lookupType cls "__new__" with
    | some f => pure ((← PyPure.immView f) matches some (.bound _ .object "__new__" _))
    | none => pure true
  if viaObject then PyPure.gap s!"object.__new__ of the C type {n} is not modelled yet"

/-- The built-in type whose `__getattribute__` the class `t` inherits as its default lookup: the
first built-in type along `t`'s MRO whose table has `__getattribute__`.  A `__getattribute__`
descriptor of another built-in type, found earlier on the MRO, is not `t`'s default lookup. -/
def defaultGetattrOwner [PyReads m V] (t : V) : m (Option Builtin) := do
  let some mro ← mroOf t | return none
  for c in mro do
    if let some (.builtin b) ← PyPure.immView c then
      if b.ownNames.any (·.1 == "__getattribute__") then return some b
  return none

/-- `(lookupType t n₁, lookupType t n₂)`, in one walk of the MRO of the class `t`. -/
def lookupType2 [PyReads m V] (t : V) (n₁ n₂ : String) : m (Option V × Option V) := do
  let some mro ← mroOf t | PyPure.gap "a lookup on a type that is not a class"
  let k₁ := PyPure.imm (m := m) (.str (.ofString n₁))
  let k₂ := PyPure.imm (m := m) (.str (.ofString n₂))
  let mut r₁ : Option V := none
  let mut r₂ : Option V := none
  for c in mro do
    if r₁.isNone then r₁ ← lookupOwnK c n₁ k₁
    if r₂.isNone then r₂ ← lookupOwnK c n₂ k₂
    if r₁.isSome && r₂.isSome then break
  return (r₁, r₂)

/-- What `lookupTypeEntry` finds: nothing; a plain value (a `str`, an `int` or `None`) in the
table of the built-in type `b`; or an entry. -/
inductive TypeEntry (V : Type) where
  | none
  | plain (b : Builtin)
  | entry (v : V)

/-- `lookupType t name` in one walk of the MRO, with a plain value of a built-in type's table told
apart.  No descriptor protocol applies to such a value, so an attribute write goes to the
instance, and the model may not hold the value itself. -/
def lookupTypeEntry [PyReads m V] (t : V) (name : String) : m (TypeEntry V) := do
  let some mro ← mroOf t | PyPure.gap "a lookup on a type that is not a class"
  let k := PyPure.imm (m := m) (.str (.ofString name))
  for c in mro do
    match ← PyPure.immView c with
    | some (.builtin b) =>
      if let some (_, kind) := b.ownNames.find? (·.1 == name) then
        if kind == .strValue || kind == .intValue || kind == .noneValue then return .plain b
        if let some v ← builtinEntry b name then return .entry v
    | _ => if let some v ← lookupOwnK c name k then return .entry v
  return .none

/-- Whether the class of `v` is exactly the built-in type `b`. -/
def classIs [PyReads m V] (v : V) (b : Builtin) : m Bool := do
  match ← PyPure.immView (← PyReads.classOf v) with
  | some (.builtin b') => pure (b' == b)
  | _ => pure false

/-- Whether the built-in is a class of dict views: `dict_keys`, `dict_values` or `dict_items`. -/
def _root_.StrataPython.Dyn.Sem.Builtin.isDictView : Builtin → Bool
  | .«dict_keys» | .«dict_values» | .«dict_items» => true
  | _ => false

/-- Whether a read of the getset `name` of the built-in type `t` runs a piece's body under
`getsetHook name`, in a call, so that it can write: a dict view's `mapping`, and the
`__annotations__` of a function and of a class, which make and keep a new dict when there is none. -/
def _root_.StrataPython.Dyn.Sem.Builtin.getsetHasBody (t : Builtin) (name : String) : Bool :=
  (t.isDictView && name == "mapping") ||
    (name == "__annotations__" && (t == .function || t == .type))

/-- Whether `v` is an object whose class is exactly a class of dict views (never a subclass, which
CPython forbids): a dict view, whose operators are its class's own table entries, which a part
fills, as CPython's C slots. -/
def isTableDispatched [PyReads m V] (v : V) : m Bool := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return false
  match ← PyPure.immView (← PyReads.classOf v) with
  | some (.builtin t) => return t.isDictView
  | _ => return false

/-- The value of the getset or member `name` of the built-in type `t` on `obj`, for the ones that
this piece models; a gap for the others. -/
def builtinGetsetGet [PyReads m V] (t : Builtin) (name : String) (obj : V) : m V := do
  let gapIt : m V := PyPure.gap s!"the attribute {t.info.name}.{name} is not modelled yet"
  match t, name with
  | .object, "__class__" => PyReads.classOf obj
  | .type, "__name__" => return PyPure.imm (m := m) (.str (.ofString (← classNameRaw obj)))
  | .type, "__qualname__" => match ← PyPure.immView obj with
    | some (.builtin b) => return PyPure.imm (m := m) (.str (.ofString b.info.qualname))
    | _ => match ← classData? obj with
      | some cd => return PyPure.imm (m := m) (.str (.ofString cd.qualname))
      | none => gapIt
  | .type, "__module__" => match ← PyPure.immView obj with
    | some (.builtin b) => return PyPure.imm (m := m) (.str (.ofString b.info.module))
    | _ => match ← classData? obj with
      | some cd => match ← dictFindStr cd.ns "__module__" with
        | some x => pure x
        | none =>
          -- A C type's module is the part of its `tp_name` before the last dot, or `builtins`
          -- (`type_module`).
          if cd.cType then
            let tp := cd.tpName.getD cd.name
            let parts := tp.splitOn "."
            let mod := if parts.length > 1 then ".".intercalate parts.dropLast else "builtins"
            return PyPure.imm (m := m) (.str (.ofString mod))
          -- `type.__new__` always puts `__module__` into a class's namespace, so this class is one
          -- that a piece made, whose `__module__` CPython's type dict may hold.
          PyPure.gap s!"the attribute {cd.name}.__module__ is not modelled yet"
      | none => gapIt
  | .type, "__mro__" =>
    -- `tp_mro` is `NULL` while the class's `mro()` runs, and after it raised.
    if let some cd ← classData? obj then
      match cd.mro with
      | .c3 _ | .custom _ | .reset _ => pure ()
      | .readying | .failed => return PyPure.imm (m := m) .none
    match ← mroRawOf obj with
    | some mro => return PyPure.imm (m := m) (.tuple mro)
    | none => gapIt
  | .type, "__bases__" => match ← PyPure.immView obj with
    | some (.builtin b) =>
      return PyPure.imm (m := m) (.tuple (b.info.bases.map fun c => PyPure.imm (m := m) (.builtin c)))
    | _ => match ← classData? obj with
      | some cd => return PyPure.imm (m := m) (.tuple cd.bases)
      | none => gapIt
  | .type, "__dict__" => match ← classData? obj with
    | some cd => PyPure.allocObj (PyPure.imm (m := m) (.builtin .mappingproxy)) (.mappingProxy cd.ns obj)
    | none => gapIt
  | .type, "__doc__" => match ← classData? obj with
    | some cd => do
      -- A class without `__doc__` in its namespace is one that a piece made (`type.__new__`
      -- always puts it there), whose doc CPython's `type_ready` may give.
      if cd.gapped.contains "__doc__" then return ← gapIt
      let some doc ← dictFindStr cd.ns "__doc__" | gapIt
      return doc
    | none => gapIt
  -- A native function that a piece makes (`NativeKind.function`) has its names as data.
  | .function, "__name__" => match ← PyReads.objView obj with
    | some (.func n _ _ _ _ _) => return PyPure.imm (m := m) (.str (.ofString n))
    | some (.native { kind := .function, name, .. }) => return PyPure.imm (m := m) (.str (.ofString name))
    | _ => gapIt
  | .function, "__qualname__" => match ← PyReads.objView obj with
    | some (.native { kind := .function, qualname, .. }) =>
      return PyPure.imm (m := m) (.str (.ofString qualname))
    | _ => gapIt
  | .function, "__module__" => match ← PyReads.objView obj with
    | some (.func _ mo _ _ _ _) => pure mo
    | some (.native { kind := .function, «module», .. }) =>
      return PyPure.imm (m := m) (.str (.ofString «module»))
    | _ => gapIt
  -- A read of `__defaults__` or `__kwdefaults__` of a function made by `py.mkClosure` stops with
  -- a gap: the IR doesn't give its defaults.
  | .function, "__defaults__" => match ← PyReads.objView obj with
    | some (.func _ _ _ _ _ (.given d _)) => pure d
    | some (.func _ _ _ _ _ .notGiven) =>
      PyPure.gap ("the __defaults__ of a function whose defaults the IR does not give " ++
        "is not modelled yet")
    | _ => gapIt
  | .function, "__kwdefaults__" => match ← PyReads.objView obj with
    | some (.func _ _ _ _ _ (.given _ kd)) => pure kd
    | some (.func _ _ _ _ _ .notGiven) =>
      PyPure.gap ("the __kwdefaults__ of a function whose defaults the IR does not give " ++
        "is not modelled yet")
    | _ => gapIt
  | .function, "__dict__" => match ← PyReads.objDict obj with
    | some d => pure d
    | none => PyPure.gap "the __dict__ of a function that has none yet is not modelled yet"
  -- The read-only member `__closure__` (`func_memberlist`): `None` for a function that captures
  -- nothing, else the tuple of its cells.
  | .function, "__closure__" => match ← PyReads.objView obj with
    | some (.func _ _ _ _ (some cs) _) =>
      if cs.isEmpty then return PyPure.imm (m := m) .none
      for c in cs do
        unless (← PyReads.objView c) matches some (.cell _) do
          PyPure.modelInvariant "a function's __closure__ holds an object that is not a cell"
      return PyPure.imm (m := m) (.tuple cs)
    | some (.func _ _ _ _ none _) =>
      PyPure.gap "the attribute function.__closure__ of a function that captures a machine cell is not modelled yet"
    | _ => gapIt
  -- `cell_get_contents`.
  | .cell, "cell_contents" => match ← PyReads.objView obj with
    | some (.cell (some v)) => pure v
    | some (.cell none) => raiseBuiltin "ValueError" "Cell is empty"
    | _ => gapIt
  | t, name =>
    -- An exception's state, and the member fields of its class (`None` until set).
    if !t.info.mro.contains .BaseException then gapIt else
    let some (.exc d) ← PyReads.objView obj | gapIt
    match name, (t.ownNames.find? (·.1 == name)).map (·.2) with
    | "args", _ => pure d.args
    | "__context__", _ => pure d.context
    | "__cause__", _ => pure d.cause
    | "__traceback__", _ => pure d.traceback
    | "__suppress_context__", _ => pure (PyPure.imm (m := m) (.bool d.suppressContext))
    | "__dict__", _ => match ← PyReads.objDict obj with
      | some dict => pure dict
      | none => PyPure.gap "the __dict__ of an exception that has none yet is not modelled yet"
    | n, some AttrKind.member =>
      let field := (d.fields.find? (·.1 == n)).map (·.2)
      -- `UnicodeEncodeError` and `UnicodeDecodeError`: `start` and `end` are C integers, 0 until
      -- they are set; the other members are objects, `None` until they are set.
      if t.info.mro.any ([Builtin.UnicodeEncodeError, .UnicodeDecodeError].contains ·) then
        return field.getD (if n == "start" || n == "end" then PyPure.imm (m := m) (.int 0)
          else PyPure.imm (m := m) .none)
      -- The other unicode errors' and the `SyntaxError` family's members are not all objects.
      if t.info.mro.any ([Builtin.UnicodeError, .SyntaxError].contains ·) then gapIt else
      pure (field.getD (PyPure.imm (m := m) .none))
    | _, _ => gapIt

/-- The args tuple `args` with `x` in front. -/
def prepend [PyPure m V] (x args : V) : m V := do
  let some (.tuple xs) ← PyPure.immView args | PyPure.gap "an args value that is not a tuple"
  pure (PyPure.imm (m := m) (.tuple (#[x] ++ xs)))

/-- `AttributeError` for the name `name` of `obj`, with CPython's message `msg` and its fields. -/
def raiseAttr [PyReads m V] {α : Type} (obj : V) (name msg : String) : m α :=
  raiseBuiltin "AttributeError" msg
    #[("name", PyPure.imm (m := m) (.str (.ofString name))), ("obj", obj)]

/-- How deep a dispatch of one call or one attribute access may nest inside one step before the
model gaps: a `property` whose getter is a bound method of a class with `__call__`, and so on. -/
def dispatchDepth : Nat := 100

/-- Whether the class `c` is in the MRO `mro`, by identity. -/
def inMro [PyPure m V] (c : V) (mro : Array V) : m Bool := do
  for x in mro do
    if (← PyPure.identical x c) == .yes then return true
  return false

/-- The class that defines `v`, the name of `v` and its qualified name, when `v` is a slot wrapper:
a built-in type's (`tuple.__getitem__`) or a model class's (`types.GenericAlias.__getitem__`);
`none` for any other value. A model class's wrapper without an owner class stops with a gap. -/
def slotWrapper? [PyReads m V] (v : V) : m (Option (V × String × String)) := do
  if let some (.descr t n .slotWrapper) ← PyPure.immView v then
    return some (PyPure.imm (m := m) (.builtin t), n, s!"{t.info.name}.{n}")
  if let some (.native nf) ← PyReads.objView v then
    if nf.kind == .wrapperDescriptor then
      let some o := nf.owner |
        PyPure.gap s!"the descriptor {nf.qualname} without an owner class is not modelled yet"
      return some (o, nf.name, nf.qualname)
  return none

/-- Whether the exception `x` is an `AttributeError`, of the built-in class or a subclass. -/
def isAttributeError [PyReads m V] (x : V) : m Bool := do
  let some mro ← mroOf (← PyReads.classOf x) | return false
  inMro (PyPure.imm (m := m) (.builtin .AttributeError)) mro

/-- The elements of the tuple `v`, or a gap. -/
def tupleItems [PyPure m V] (v : V) : m (Array V) := do
  let some (.tuple xs) ← PyPure.immView v | PyPure.gap "a value that is not a tuple"
  pure xs

/-- The `self` of a call of the method `name` of the built-in type `t` through its descriptor
(`list.append(l, x)`) or its slot wrapper (`int.__add__(a, b)`, when `wrapper`): the first
argument, which must be an instance of `t`, and the other arguments; CPython's `TypeError`
otherwise. -/
def descrSelf [PyReads m V] (t : Builtin) (name : String) (wrapper : Bool) (args : V) :
    m (V × V) := do
  let xs ← tupleItems args
  let some self := xs[0]? |
    if wrapper then
      raiseBuiltin "TypeError" s!"descriptor '{name}' of '{t.info.name}' object needs an argument"
    else raiseBuiltin "TypeError" s!"unbound method {t.info.name}.{name}() needs an argument"
  let some mro ← mroOf (← PyReads.classOf self) | PyPure.gap "a class without an MRO"
  if !(← inMro (PyPure.imm (m := m) (.builtin t)) mro) then
    if wrapper then
      raiseBuiltin "TypeError"
        s!"descriptor '{name}' requires a '{t.info.name}' object but received a '{← typeName self}'"
    else
      raiseBuiltin "TypeError"
        s!"descriptor '{name}' for '{t.info.name}' objects doesn't apply to a '{← typeName self}' object"
  return (self, PyPure.imm (m := m) (.tuple (xs.extract 1 xs.size)))

/-- CPython's `classmethod_get` check of the class `cls` that the class method `name` of the
built-in type `t` binds to: `TypeError` unless `cls` is a class that is `t` or a subclass of it. -/
def classDescrCheck [PyReads m V] (t : Builtin) (name : String) (cls : V) : m Unit := do
  let tName ← classTpName (PyPure.imm (m := m) (.builtin t))
  if !(← isType cls) then
    raiseBuiltin "TypeError"
      s!"descriptor '{name}' for type '{tName}' needs a type, not a '{← typeName cls}' as arg 2"
  let some mro ← mroOf cls | PyPure.gap "a class without an MRO"
  if !(← inMro (PyPure.imm (m := m) (.builtin t)) mro) then
    raiseBuiltin "TypeError"
      s!"descriptor '{name}' requires a subtype of '{tName}' but received '{← classTpName cls}'"

/-- The class of a call of the class method `name` of the built-in type `t` through its
descriptor (`dict.__dict__["fromkeys"](D, xs)`), as CPython's `classmethoddescr_call`: the first
argument, checked by `classDescrCheck`, and the other arguments. -/
def classDescrSelf [PyReads m V] (t : Builtin) (name : String) (args : V) : m (V × V) := do
  let xs ← tupleItems args
  let some cls := xs[0]? |
    raiseBuiltin "TypeError"
      s!"descriptor '{name}' of '{← classTpName (PyPure.imm (m := m) (.builtin t))}' object needs an argument"
  classDescrCheck t name cls
  return (cls, PyPure.imm (m := m) (.tuple (xs.extract 1 xs.size)))

/-- A gap where whether `d` is a descriptor depends on more than its built-in part: an instance of a
user subclass of `property`, `classmethod`, `staticmethod` or `super`, whose `__get__` or `__set__`
may be the subclass's own, an exception of a user class that defines `__get__`, `__set__` or
`__delete__`, and a class whose metaclass defines one of them. -/
def descrKindCheck [PyReads m V] (d : V) : m Unit := do
  match ← PyReads.objView d with
  | some (.property ..) | some (.classmethod _) | some (.staticmethod _) | some (.member ..)
  | some (.super ..) =>
    if !((← PyPure.immView (← PyReads.classOf d)) matches some (.builtin _)) then
      PyPure.gap "a descriptor of a subclass of a built-in descriptor type is not modelled yet"
  | some (.cls _) =>
    let mt ← PyReads.classOf d
    if !((← PyPure.immView mt) matches some (.builtin _)) then
      for n in ["__get__", "__set__", "__delete__"] do
        if (← lookupType mt n).isSome then
          PyPure.gap "a class whose metaclass defines a descriptor method is not modelled yet"
  | some (.exc _) =>
    let t ← PyReads.classOf d
    if !((← PyPure.immView t) matches some (.builtin _)) then
      for n in ["__get__", "__set__", "__delete__"] do
        if (← lookupType t n).isSome then
          PyPure.gap "an exception whose class defines a descriptor method is not modelled yet"
  | _ => pure ()

/-- Whether the descriptor `d` is a data descriptor: its type has `__set__` or `__delete__`. -/
def isDataDescr [PyReads m V] (d : V) : m Bool := do
  descrKindCheck d
  match ← PyPure.immView d with
  | some (.descr _ _ k) => pure (k == .getset || k == .member)
  | some _ => pure false
  | none => match ← PyReads.objView d with
    | some (.property ..) | some (.member ..) => pure true
    -- `super` has no `tp_descr_set`.
    | some (.super _) => pure false
    | some .inst =>
      let t ← PyReads.classOf d
      return (← lookupType t "__set__").isSome || (← lookupType t "__delete__").isSome
    | _ => pure false

/-- Whether `d` has a `__get__`. -/
def hasGet [PyReads m V] (d : V) : m Bool := do
  descrKindCheck d
  match ← PyPure.immView d with
  | some (.descr ..) => pure true
  | some _ => pure false
  | none => match ← PyReads.objView d with
    | some (.func ..) | some (.classmethod _) | some (.staticmethod _) | some (.property ..)
    | some (.member ..) => pure true
    -- `super`'s `tp_descr_get`, whether `__init__` has bound the object or not.
    | some (.super _) => pure true
    | some (.native nf) =>
      pure (nf.kind == .wrapperDescriptor || nf.kind == .methodDescriptor || nf.kind == .function)
    | some .inst => return (← lookupType (← PyReads.classOf d) "__get__").isSome
    | _ => pure false

/-- Whether binding `d`, an entry found on a metaclass, runs Python code, as CPython's
`lookup_maybe_method` binds it: true for a property, an object whose class has `__get__`, a
classmethod whose callable binds in one of these ways (`cm_descr_get` binds through the callable's
own `__get__`), `type.__doc__` and `type.__annotations__`, which bind a class's own `__doc__` and
`__annotations__` by their `__get__`, and an empty
`super` object, whose binding runs `supercheck`; true also when the fuel `n` runs out. -/
def bindCallsCodeN [PyReads m V] : Nat → V → m Bool
  | 0, _ => pure true
  | n + 1, d => do
    descrKindCheck d
    match ← PyPure.immView d with
    | some (.descr .type "__doc__" .getset) | some (.descr .type "__annotations__" .getset) => pure true
    | some _ => pure false
    | none => match ← PyReads.objView d with
      | some (.property ..) => pure true
      | some .inst => return (← lookupType (← PyReads.classOf d) "__get__").isSome
      | some (.classmethod (some f)) => bindCallsCodeN n f
      -- `super_descr_get` of an object that `__init__` hasn't bound runs `supercheck`, whose
      -- `__class__` lookup may run code; a bound one gives itself.
      | some (.super none) => pure true
      | some (.super (some _)) => pure false
      | _ => pure false

/-- CPython's `descr_check`: `TypeError` unless `obj` is an instance of the class `owner` of the
descriptor `name`. -/
def descrCheck [PyReads m V] (owner : V) (name : String) (obj : V) : m Unit := do
  let some mro ← mroOf (← PyReads.classOf obj) | PyPure.gap "a class without an MRO"
  if !(← inMro owner mro) then
    raiseBuiltin "TypeError"
      s!"descriptor '{name}' for '{← classNameOf owner}' objects doesn't apply to a '{← typeName obj}' object"

/-- Whether the class `a` is a subclass of the class `b`: `b` is in `a`'s MRO as CPython's
`tp_mro` holds it (`mroRawOf`). -/
def isSubclass [PyReads m V] (a b : V) : m Bool := do
  let some mro ← mroRawOf a | return false
  inMro b mro

/-- The solid base of the class `c`: a built-in type's own, or a class object's stored one. -/
def solidBaseOf [PyReads m V] (c : V) : m V := do
  match ← PyPure.immView c with
  | some (.builtin b) => pure (PyPure.imm (m := m) (.builtin b.info.solidBase))
  | _ => match ← classData? c with
    -- A class with slots of its own, or a C type that a piece makes, is its own solid base, which
    -- `None` records.
    | some cd => if (← PyPure.immView cd.solidBase) matches some .none then pure c else pure cd.solidBase
    | none => PyPure.gap "the solid base of a value that is not a class"

/-- CPython's `best_base`: the base whose solid base is the most derived, with CPython's
`TypeError` when the solid bases are not on one chain. -/
def bestBase [PyReads m V] (bases : Array V) : m V := do
  let mut winner : Option (V × V) := none
  for b in bases do
    let sb ← solidBaseOf b
    match winner with
    | none => winner := some (b, sb)
    | some (_, wsb) =>
      if ← isSubclass wsb sb then pure ()
      else if ← isSubclass sb wsb then winner := some (b, sb)
      else raiseBuiltin "TypeError" "multiple bases have instance lay-out conflict"
  match winner with
  | some (b, _) => pure b
  | none => PyPure.gap "a class without bases"

/-- Whether the model can tell that `type.__new__` put no `name` descriptor, `__dict__` or
`__weakref__`, into the namespace of the class object `c`.  It puts a `__dict__` only when `c`'s
instances have a `__dict__` and the instances of `c`'s `tp_base` (`ClassObj.base`) have none
(CPython's `add_dict`), and a `__bases__` write keeps both facts, since its layout check refuses a
new `tp_base` whose instances differ from the old one's in having a `__dict__`.  It puts no
`__weakref__` where `ClassData.weakrefEntry` is false, and none in a subclass of `type`, since
`type`'s instances already take weak references; its solid base is `type`, because such a class
can't have slots of its own. -/
def noImplicitDescr [PyReads m V] (name : String) (c : V) : m Bool := do
  if name == "__dict__" then
    let some cd ← classData? c | return false
    if !cd.instanceDict then return true
    let b := cd.base
    match ← classData? b with
    | some bd => return bd.instanceDict
    | none => match ← PyPure.immView b with
      | some (.builtin t) => return t.info.instanceDict
      | _ => return false
  if let some cd ← classData? c then
    if !cd.weakrefEntry then return true
  return (← PyPure.immView (← solidBaseOf c)) matches some (.builtin .type)

/-- A gap for `__dict__` and `__weakref__` when a user class comes before the first class of `mro`
whose namespace holds the name, or is in `mro` when none holds it, unless `noImplicitDescr` says
that the class has no such descriptor: `type.__new__` may put a descriptor for each in a user
class's namespace (for a class such as `class A: pass`), which the model doesn't hold, so CPython
may find that descriptor first. -/
def implicitDescrGap [PyReads m V] (name : String) (mro : Array V) : m Unit := do
  if name == "__dict__" || name == "__weakref__" then
    let k := PyPure.imm (m := m) (.str (.ofString name))
    for c in mro do
      if (← lookupOwnK c name k).isSome then return
      if (← PyPure.immView c).isNone then
        if !(← noImplicitDescr name c) then
          PyPure.gap s!"the {name} that a user class's namespace holds is not modelled yet"

/-- `implicitDescrGap` along the MRO of the class `cls`, which it reads only for `__dict__` and
`__weakref__`. -/
def implicitDescrGapOf [PyReads m V] (name : String) (cls : V) : m Unit := do
  if name == "__dict__" || name == "__weakref__" then
    implicitDescrGap name ((← mroOf cls).getD #[])

/-- What a class's `tp_new` is: CPython's `slot_tp_new`, which calls the `__new__` that the MRO
gives, decided at the class `decidedAt` of the class's chain of `tp_base`s (every class of the chain
before `decidedAt` has the same `tp_new`); or the `tp_new` of the built-in type `b`. -/
inductive TpNew (V : Type) where
  | slot (decidedAt : V)
  | builtin (b : Builtin)

/-- How many classes the walks of `tpNewOf` and `staticBaseOf` follow, and the walk of
`isSubtypeChain` through classes without an MRO. -/
def tpNewFuel : Nat := 1000

/-- **`PyType_IsSubtype(a, b)`** for the classes `a` and `b`. For a class with an MRO, whether `b`
is in it (`isSubclass`). For a class whose `mro()` hasn't returned, or raised, CPython's
`type_is_subtype_base_chain`: whether `b` is on `a`'s chain of stored `tp_base`s
(`ClassObj.base`), compared by identity, which reads no MRO. From the
first class on the chain that has an MRO, the walk takes at most as many steps as that MRO holds,
since outside a write to `__bases__` the rest of the chain lies in it. During such a write, a class's
MRO can be shorter than its new chain; the walk then goes on along the chain, as CPython's walk does.
Along classes without an MRO, a chain of more than `tpNewFuel` classes stops with a gap. -/
def isSubtypeChain [PyReads m V] (a b : V) : m Bool := do
  let some cd ← classData? a | isSubclass a b
  match cd.mro with
  | .c3 _ | .custom _ | .reset _ => isSubclass a b
  | .readying | .failed => chain tpNewFuel a
where
  /-- Whether `b` is `c` or on the chain of `tp_base`s after `c`, in at most `n` steps: `.inl` the
  answer, or `.inr` the class of the chain where the steps ran out. -/
  inMro : Nat → V → m (Bool ⊕ V)
    | 0, c => pure (.inr c)
    | n + 1, c => do
      if (← PyPure.identical c b) == .yes then return .inl true
      let some next ← baseOf c | return .inl false
      inMro n next
  /-- Whether `b` is `c` or on the chain of `tp_base`s after `c`, where `c` has no MRO, or is the
  class where `inMro`'s steps ran out. From the first class with an MRO, at most as many steps as
  that MRO holds (`inMro`), then on along the chain if the MRO is too short for it. -/
  chain : Nat → V → m Bool
    | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
    | n + 1, c => do
      if (← PyPure.identical c b) == .yes then return true
      let some next ← baseOf c | return false
      match ← mroSize? next with
      | some k => match ← inMro k next with
        | .inl r => pure r
        | .inr c' => chain n c'
      | none => chain n next
  /-- The `tp_base` of the class `c`; `none` for `object`. -/
  baseOf (c : V) : m (Option V) := do
    match ← PyPure.immView c with
    | some (.builtin t) =>
      let bases := t.info.bases.map fun x => PyPure.imm (m := m) (.builtin x)
      -- `object` ends the chain.
      if bases.isEmpty then return none
      return some (← bestBase bases)
    | some _ => PyPure.gap "a base that is not a class"
    | none => match ← classData? c with
      | some cd => return some cd.base
      | none => PyPure.gap "a base that is not a class"
  /-- The size of the MRO of the class `c`, with `c` itself; `none` while it has none. -/
  mroSize? (c : V) : m (Option Nat) := do
    match ← PyPure.immView c with
    | some (.builtin t) => return some (t.info.mro.size)
    | some _ => PyPure.gap "a base that is not a class"
    | none => match ← classData? c with
      | some { mro := .c3 t, .. } | some { mro := .custom t, .. } | some { mro := .reset t, .. } =>
        return some (t.size + 1)
      | some { mro := .readying, .. } | some { mro := .failed, .. } => return none
      | none => PyPure.gap "a base that is not a class"

/-- **The `tp_new` of the class `c`**, as `type_new` and `update_one_slot` set it: `slot_tp_new`
when the `__new__` that the MRO gives first is not a built-in type's own; else the `tp_new` that
`c` inherits from its `tp_base`. It stops with the gap `held` at a class of the chain of
`tp_base`s that a running write to `__bases__` holds. -/
def tpNewOfIn [PyReads m V] (held : String) : Nat → V → m (TpNew V)
  | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
  | n + 1, c => do
    if let some (.builtin b) ← PyPure.immView c then return .builtin b
    let some cd ← classData? c | PyPure.gap "a base that is not a class"
    -- While a write to `__bases__` holds the class (the class written, or one of its subclasses),
    -- its MRO may be new but its `tp_new` is old.
    if cd.basesWrite.isSome then PyPure.gap held
    -- A class with one base, a C3 MRO and no `__new__` of its own has its base's MRO after
    -- itself and its base as `tp_base`, so it has its base's `tp_new`.
    if cd.bases.size == 1 then
      match cd.mro with
      | .c3 _ => if (← dictFindStr cd.ns "__new__").isNone then return ← tpNewOfIn held n cd.base
      | .custom _ | .readying | .failed | .reset _ => pure ()
    if let some f ← lookupType c "__new__" then
      if !((← PyPure.immView f) matches some (.bound _ _ "__new__" _)) then return .slot c
    tpNewOfIn held n cd.base

/-- `tpNewOfIn` for the creation of an instance. -/
def tpNewOf [PyReads m V] : Nat → V → m (TpNew V) :=
  tpNewOfIn "an instance creation of a class that a running __bases__ write holds is not modelled yet"

/-- `tp_new_wrapper`'s `staticbase` of the class `c`: the first class of its chain of `tp_base`s
whose `tp_new` is not `slot_tp_new`, with the built-in type whose `tp_new` that class has; it
goes on from the base of the class where `tpNewOf` decided `slot_tp_new`. -/
def staticBaseOf [PyReads m V] : Nat → V → m (V × Builtin)
  | 0, _ => PyPure.gap "a chain of bases longer than the model follows"
  | n + 1, c => do
    match ← tpNewOf tpNewFuel c with
    | .builtin b => pure (c, b)
    | .slot d =>
      let some cd ← classData? d | PyPure.gap "a base that is not a class"
      staticBaseOf n cd.base

/-- A metaclass's own `__call__` for a call of the class `cls`, other than `type`'s: `type_call`
runs only when there is none. -/
def metaCall? [PyReads m V] (cls : V) : m (Option V) := do
  if ← classIs cls .type then return none
  let some mc ← lookupType (← PyReads.classOf cls) "__call__" | return none
  if (← PyPure.immView mc) matches some (.descr .type "__call__" _) then return none
  return some mc

/-- A gap where `slot_tp_new` reads `cls.__new__` through a metaclass's `__getattribute__` other
than `type`'s, which may give another `__new__` than the class's own. -/
def metaGetattributeCheck [PyReads m V] (cls : V) : m Unit := do
  if let some ga ← lookupType (← PyReads.classOf cls) "__getattribute__" then
    if !((← PyPure.immView ga) matches some (.descr .type "__getattribute__" _)) then
      PyPure.gap "a class call whose metaclass defines __getattribute__ is not modelled yet"

/-- What a class call runs for `__new__`, as `type_call` does. -/
inductive ClassNew (V : Type) where
  /-- The `tp_new` of the built-in type `t`, bound to `self`, called directly (`callTpNew`). -/
  | builtin (self : V) (t : Builtin)
  /-- The `__new__` that the class's MRO gives, called as `slot_tp_new` calls it. -/
  | slot

/-- What a call of the class `cls`, whose MRO gives `new` as its `__new__`, runs for it: when `new`
is a built-in type's `__new__` and that type's C function is `cls`'s `tp_new` (`tpNewOf`), that
`tp_new` itself, without `tp_new_wrapper`'s check; when `cls`'s `tp_new` is `slot_tp_new`, or `new`
is not built in, `new` itself; and `none` when `new` is a built-in type's `__new__` other than
`cls`'s `tp_new`. -/
def tpNewFor [PyReads m V] (cls new : V) : m (Option (ClassNew V)) := do
  match ← PyPure.immView new with
  | some (.bound s u "__new__" _) =>
    match ← tpNewOf tpNewFuel cls with
    | .builtin b =>
      if b == u || (b.newId.isSome && b.newId == u.newId) then return some (.builtin s u)
      else return none
    | .slot _ => return some .slot
  | _ => return some .slot

/-- **The `tp_new` of the built-in type `t`, bound to `self`, called as `type_call` calls it**:
its body, without `tp_new_wrapper`'s check.  The `.tpNew` value that names it is made here and
handed to `callBuiltin` at once, which doesn't keep it: this call is the value's whole life. -/
def callTpNew [PyCalls m V] (self : V) (t : Builtin) (args kwargs : V) : m V :=
  PyCalls.callBuiltin (PyPure.imm (m := m) (.bound self t "__new__" .tpNew)) args kwargs

/-- The special methods that each have a slot of their own in CPython: a class whose method is a
built-in type's slot wrapper runs that type's C slot. A slot that several methods share (`__eq__`
and `__ne__`, `__setattr__` and `__delattr__`, `__add__` and `__radd__`) holds the C function only
when all of them are a built-in type's, so it isn't listed. -/
def loneSlots : List String :=
  ["__repr__", "__str__", "__init__", "__hash__", "__iter__", "__next__", "__call__", "__len__",
    "__contains__", "__int__", "__float__", "__index__", "__bool__", "__get__", "__iadd__",
    "__isub__", "__imul__", "__imatmul__", "__itruediv__", "__ifloordiv__", "__imod__", "__ipow__",
    "__ilshift__", "__irshift__", "__iand__", "__ixor__", "__ior__"]

/-- Whether the attribute `f`, found as the special method `name` on the type `t`, is what CPython
installs as `t`'s C slot: a built-in type's slot wrapper descriptor for `name`, of a type that `t`
subclasses, where `name` has a slot of its own (`loneSlots`). A method-wrapper such as
`x.__repr__` is not one, and neither is a wrapper of a method with a shared slot. -/
def isOwnSlot [PyReads m V] (name : String) (f t : V) : m Bool := do
  if !loneSlots.contains name then return false
  match ← PyPure.immView f with
  | some (.descr b fname .slotWrapper) =>
    if fname != name then return false
    let some mro ← mroOf t | return false
    inMro (PyPure.imm (m := m) (.builtin b)) mro
  | _ => return false

/-! ### What a class call computes with no request

On a built-in type that `typeCallPlanned` admits, the lookups and checks of a class call before
its `__new__` runs, and the lookup of `__init__` on a result whose class is a built-in type, make
no request: a built-in type's table and MRO are constants.  `newPlanOf` and `initPlanOf` (Dom.lean)
give their answers; an instance that knows them (`PyCalls.typePlan?`) takes `typeCallFast` in place
of `typeCallSlow`. -/

/-- The value of `r`, or a gap with its message. -/
def exceptOrGap [PyPure m V] {α : Type} : Except String α → m α
  | .ok a => pure a
  | .error msg => PyPure.gap msg

/-- `f b` when `v` is the built-in constant `b`; `g` when `immView` gives any other answer (an
object included); `immView`'s gap where it stops (a symbolic hash, a loop-invariant marker). -/
def withBuiltin [PyPure m V] {α : Type} (v : V) (f : Builtin → m α) (g : m α) : m α := do
  match ← PyPure.immView v with
  | some (.builtin b) => f b
  | _ => g

/-- The `__init__` part of a class call (`initPart`) from `k`, the class of the new object `obj` as
read for the second time: `run` of the `__init__` that `k` gives and the class read again, or
`done` if there is none. -/
def initFromLookup [PyReads m V] {R : Type} (run : V → V → m R) (done : R) (obj k : V) : m R := do
  let some init ← lookupType k "__init__" | return done
  run init (← PyReads.classOf obj)

/-- The `__init__` part of a class call (`initPart`) from `k`, the class of the new object `obj` as
read first: `initFromLookup` when `obj` is an instance of `cls`, `done` otherwise. -/
def initFromClass [PyReads m V] {R : Type} (run : V → V → m R) (done : R) (cls obj k : V) :
    m R := do
  let some objMro ← mroOf k | return done
  let mut isInst := false
  for c in objMro do
    if (← PyPure.identical c cls) == .yes then isInst := true
  if !isInst then return done
  initFromLookup run done obj (← PyReads.classOf obj)

/-- **The `__init__` part of a call of the class `cls`**, after `__new__` made `obj`, as
`type_call` runs it: when `obj` is an instance of `cls`, `run` of the `__init__` that its class
gives and its class; otherwise `done`.  `obj`'s class is read three times: for the instance check,
for the lookup and for the binding. -/
def initPart [PyReads m V] {R : Type} (run : V → V → m R) (done : R) (cls obj : V) : m R := do
  initFromClass run done cls obj (← PyReads.classOf obj)

/-- What `initFromLookup` does once `__init__` is found as `p`: `done`, the gap, or `run` of the
entry and `obj`'s class read again. -/
def runInitPlan [PyReads m V] {R : Type} (run : V → V → m R) (done : R) (obj : V) :
    InitPlan V → m R
  | .none => pure done
  | .gap msg => PyPure.gap msg
  | .entry init => do run init (← PyReads.classOf obj)

/-- **`initPart` with the lookups on built-in types taken from `ip`** (`initPlanOf`): the same
three reads of `obj`'s class, in the same order.  When `cls` is the built-in type `b` and a read
gives the built-in type `c`, the pure work after it is `ip`'s and `c`'s MRO's; otherwise it is
`initPart`'s from that read. -/
def initPartFast [PyReads m V] {R : Type} (ip : Builtin → InitPlan V) (run : V → V → m R)
    (done : R) (cls obj : V) : m R :=
  withBuiltin cls (fun b => do
    let k₁ ← PyReads.classOf obj
    withBuiltin k₁ (fun c => do
      if !(c.info.kind == .type && c.info.mro.contains b) then return done
      let k₂ ← PyReads.classOf obj
      withBuiltin k₂ (fun c₂ => runInitPlan run done obj (ip c₂))
        (initFromLookup run done obj k₂))
      (initFromClass run done cls obj k₁))
    (initPart run done cls obj)

/-- `type_call`'s call of `__init__` on `obj`: the entry `init` bound by `descrGet` to `obj` and
its class `t`, called with the call's arguments, through `callBuiltin` when it is a built-in type's
own `tp_init` slot (`isOwnSlot`) and by `call` otherwise; `TypeError` unless it returns `None`;
then `obj`. -/
def initCall [PyCalls m V] (call : V → V → V → m V) (descrGet : V → Option V → V → m V)
    (obj args kwargs init t : V) : m V := do
  let initF ← descrGet init (some obj) t
  -- `type_call` runs a built-in type's own `tp_init` as the C slot, with no C level of its own.
  let r ← if ← isOwnSlot "__init__" init (← PyReads.classOf obj) then
      PyCalls.callBuiltin initF args kwargs
    else call initF args kwargs
  if !((← PyPure.immView r) matches some .none) then
    raiseBuiltin "TypeError" s!"__init__() should return None, not '{← typeName r}'"
  return obj

/-- Whether `v` is the built-in type `super`. -/
def isSuperClass [PyPure m V] (v : V) : m Bool := do
  return (← PyPure.immView v) matches some (.builtin .super)

/-- **CPython 3.12's `super_vectorcall`**, a direct call of the built-in `super` with the arguments
`xs`: its checks of the arguments, in its order, with messages that differ from `super_init`'s:
keywords, more than 2 arguments, then an argument 1 that is not a type. -/
def superVectorcallCheck [PyReads m V] (xs : Array V) (kwargs : V) : m Unit := do
  if (← PyReads.dictLen kwargs) > 0 then raiseBuiltin "TypeError" "super() takes no keyword arguments"
  if xs.size > 2 then raiseBuiltin "TypeError" s!"super() expected at most 2 arguments, got {xs.size}"
  if let some t := xs[0]? then
    if !(← isType t) then
      raiseBuiltin "TypeError" s!"super() argument 1 must be a type, not {← typeName t}"

/-- **A call of the class `cls`**, with `call` and `descrGet` for the calls and bindings that it
makes (`typeCallN` gives `callN n` and `descrGetN n`): with `viaMeta`, a metaclass's own
`__call__` if it has one; then, as `type.__call__` (`type_call`), `type(x)`'s one-argument form,
else, after the checks of a direct call of `super` (`superVectorcallCheck`), `__new__`, then
`__init__` if the result is an instance of `cls`.  `typeCallN` takes it
unless the record knows the call (`PyCalls.typePlan?`); at every record of the rule monad whose
reads are the rule monad's, `typeCallFast` with that plan is proved equal to it (`typeCallFast_eq`,
`typeCallN_eq`, `TypePlanCorrect.lean`). -/
def typeCallSlow [PyCalls m V] (call : V → V → V → m V) (descrGet : V → Option V → V → m V)
    (viaMeta : Bool) (cls args kwargs : V) : m V := do
  cTypeNewGap cls
  -- A call of a class goes through `_PyObject_MakeTpCall`, which counts a C level.
  PyReads.withDepth 1 do
    let mt ← PyReads.classOf cls
    if viaMeta then
      if let some mc ← metaCall? cls then
        let g ← descrGet mc (some cls) mt
        return ← call g args kwargs
    let some (.tuple xs) ← PyPure.immView args | PyPure.gap "an args value that is not a tuple"
    if (← PyPure.immView cls) matches some (.builtin .type) then
      -- `type_call`'s one-argument form; with keywords, a direct call (`type_vectorcall`) has its
      -- own error.
      if let #[x] := xs then
        if (← PyReads.dictLen kwargs) == 0 then return ← PyReads.classOf x
        if viaMeta then raiseBuiltin "TypeError" "type() takes no keyword arguments"
      if xs.size != 3 then raiseBuiltin "TypeError" "type() takes 1 or 3 arguments"
    if viaMeta && (← isSuperClass cls) then
      superVectorcallCheck xs kwargs
    let some new ← lookupType cls "__new__" |
      PyPure.gap s!"a class without __new__"
    metaGetattributeCheck cls
    -- `type_call` runs the class's `tp_new`, not the `__new__` that the MRO gives: where that
    -- is a built-in type's, the two must be the same C function.
    let some tpNew ← tpNewFor cls new | PyPure.gap tpNewMismatchGap
    let obj ← match tpNew with
      -- `type_call` calls the type's `tp_new` directly, without `tp_new_wrapper`'s check.
      | .builtin s u => callTpNew s u (← prepend cls args) kwargs
      | .slot => call (← descrGet new none cls) (← prepend cls args) kwargs
    -- `__init__` runs only on an instance of `cls`.
    initPart (initCall call descrGet obj args kwargs) obj cls obj

/-- **`typeCallSlow` for a class whose call the instance knows** (`PyCalls.typePlan?`): `p` gives
what the call runs for `__new__` and for `__init__`.  It makes the same requests in the same
order, and takes from `p` the pure work between them: the lookups, the metaclass checks and
`tpNewFor`.  At the rule monad it is `typeCallSlow` (`typeCallFast_eq`, `TypePlanCorrect.lean`). -/
def typeCallFast [PyCalls m V] (p : NewPlan × (Builtin → InitPlan V))
    (call : V → V → V → m V) (descrGet : V → Option V → V → m V) (cls args kwargs : V) : m V :=
  PyReads.withDepth 1 do
    let some (.tuple _) ← PyPure.immView args | PyPure.gap "an args value that is not a tuple"
    match p.1 with
    | .gap msg => PyPure.gap msg
    | .builtin u =>
      let obj ← callTpNew (PyPure.imm (m := m) (.builtin u)) u (← prepend cls args) kwargs
      initPartFast p.2 (initCall call descrGet obj args kwargs) obj cls obj

mutual
/-- **`f(*args, **kwargs)`**, CPython's `PyObject_Call`, at the dispatch depth `n`: a function
object runs its closure; a built-in callable or a native function its body (`callBuiltin`); a bound
method its function with its object in front; a class `type.__call__`; an instance its type's
`__call__`; a model module's attribute its adapter. -/
def callN [PyCalls m V] : Nat → V → V → V → m V
  | 0, _, _, _ => PyPure.gap "a call dispatch nested deeper than the model follows"
  | n + 1, f, args, kwargs => do
    if let some g := PyPure.modelCallee (m := m) f then return ← callN n g args kwargs
    kwargsKeysGap f kwargs
    match ← PyPure.immView f with
    -- A call of a built-in callable counts one C level: CPython counts one for every built-in
    -- but the FASTCALL ones (`setattr`, `iter`, `dict.get`), which the model overcounts by one.
    -- A class-method descriptor, which CPython calls through `_PyObject_MakeTpCall`, counts two.
    | some (.builtin b) =>
      if b.info.kind == .type then typeCallN n true f args kwargs
      else PyReads.withDepth 1 (PyCalls.callBuiltin f args kwargs)
    | some (.descr t name kind) =>
      if kind == .method || kind == .slotWrapper then
        PyReads.withDepth 1 do
          let (self, rest) ← descrSelf t name (kind == .slotWrapper) args
          PyCalls.callBuiltin (PyPure.imm (m := m) (.bound self t name kind)) rest kwargs
      else if kind == .classMethod then
        PyReads.withDepth 2 do
          let (cls, rest) ← classDescrSelf t name args
          PyCalls.callBuiltin (PyPure.imm (m := m) (.bound cls t name kind)) rest kwargs
      else PyReads.withDepth 1 (PyCalls.callBuiltin f args kwargs)
    | some (.bound _ _ _ k) =>
      if k == .tpNew then PyPure.modelInvariant "a type's tp_new outside a class call"
      else PyReads.withDepth 1 (PyCalls.callBuiltin f args kwargs)
    | some (.method func self) => callN n func (← prepend self args) kwargs
    | some _ => raiseBuiltin "TypeError" s!"'{← typeName f}' object is not callable"
    | none => match ← PyReads.objView f with
      | some (.func ..) =>
        checkKwargs kwargs
        -- A call into Python costs CPython about 2 C levels.
        PyReads.withDepth 2 (PyCalls.callFunc f args kwargs)
      | some (.native _) => PyReads.withDepth 1 (PyCalls.callBuiltin f args kwargs)
      | some (.cls _) => typeCallN n true f args kwargs
      -- An instance of a user class, or an object with opaque state that a piece makes, whose
      -- class's `__call__` (a native, for the latter) is its `tp_call`.
      | some .inst | some (.opaque ..) =>
        let t ← PyReads.classOf f
        match ← lookupType t "__call__" with
        | some c =>
          -- `slot_tp_call` through `_PyObject_MakeTpCall`, which counts a C level.
          PyReads.withDepth 1 do
            let g ← descrGetN n c (some f) t
            callN n g args kwargs
        | none => raiseBuiltin "TypeError" s!"'{← classTpName t}' object is not callable"
      | _ => PyPure.gap "a call of this built-in object is not modelled yet"

/-- **A call of the class `cls`**, `typeCallSlow` with the calls one dispatch deeper, or
`typeCallFast` when the instance knows the call (`PyCalls.typePlan?`). -/
def typeCallN [PyCalls m V] : Nat → Bool → V → V → V → m V
  | 0, _, _, _, _ => PyPure.gap "a call dispatch nested deeper than the model follows"
  | n + 1, viaMeta, cls, args, kwargs =>
    match PyCalls.typePlan? (m := m) cls with
    | some p => typeCallFast p (callN n) (descrGetN n) cls args kwargs
    | none => typeCallSlow (callN n) (descrGetN n) viaMeta cls args kwargs

/-- **`d.__get__(obj, type)`**, for the descriptor `d` found on the class `type`; `obj` is `none`
for a lookup on the class itself (CPython's `NULL`), which differs from the object `None`. -/
def descrGetN [PyCalls m V] : Nat → V → Option V → V → m V
  | 0, _, _, _ => PyPure.gap "a call dispatch nested deeper than the model follows"
  | n + 1, d, obj?, type => do
    let noObj := obj?.isNone
    -- What a `__get__` written in Python receives for `NULL`.
    let obj := obj?.getD (PyPure.imm (m := m) .none)
    match ← PyPure.immView d with
    | some (.descr t name k) => match k with
      | .method | .slotWrapper =>
        if noObj then pure d else do
          -- CPython's message for a slot wrapper of another type depends on whether the
          -- attribute is called as a method, which the IR doesn't show.
          if k == .slotWrapper then
            let some mro ← mroOf (← PyReads.classOf obj) | PyPure.gap "a class without an MRO"
            if !(← inMro (PyPure.imm (m := m) (.builtin t)) mro) then
              PyPure.gap "a slot wrapper bound to an object of another type is not modelled yet"
          descrCheck (PyPure.imm (m := m) (.builtin t)) name obj
          pure (PyPure.imm (m := m) (.bound obj t name k))
      | .classMethod => do
        -- `classmethod_get`: the class is `obj`'s when `type` is `None`.
        let cls ← if (← PyPure.immView type) matches some .none then PyReads.classOf obj else pure type
        classDescrCheck t name cls
        pure (PyPure.imm (m := m) (.bound cls t name k))
      -- `staticmethod.__get__` gives the C function it holds (a Python one is `.pyStaticMethod`),
      -- whose `__self__` is `None`.
      | .staticMethod => pure (PyPure.imm (m := m) (.bound (PyPure.imm (m := m) .none) t name k))
      | .tpNew => PyPure.modelInvariant "a type's tp_new outside a class call"
      | .getset | .member => if noObj then pure d else do
          descrCheck (PyPure.imm (m := m) (.builtin t)) name obj
          -- Some getsets are a piece's body under their hook name (`Builtin.getsetHasBody`),
          -- which no call of the getset descriptor reaches.
          if k == .getset && t.getsetHasBody name then
            return ← PyCalls.callBuiltin
              (PyPure.imm (m := m) (.bound obj t (getsetHook name) .method))
              (PyPure.imm (m := m) (.tuple #[])) (← PyPure.allocDict)
          -- `type_get_doc`: a class's own `__doc__`, bound by its `__get__` when it has one.
          -- `type.__new__` always puts `__doc__` into a class's namespace, so a class without it
          -- is one that a piece made, whose doc CPython's `type_ready` may give.
          if t == .type && name == "__doc__" then
            if let some cd ← classData? obj then
              if cd.gapped.contains "__doc__" then
                PyPure.gap s!"the attribute {cd.name}.__doc__ is not modelled yet"
              let some doc ← dictFindStr cd.ns "__doc__" |
                PyPure.gap s!"the attribute {cd.name}.__doc__ is not modelled yet"
              if ← hasGet doc then return ← descrGetN n doc none obj
              return doc
          builtinGetsetGet t name obj
    | some _ => pure d
    | none => do
      descrKindCheck d
      match ← PyReads.objView d with
      | some (.func ..) => if noObj then pure d else pure (PyPure.imm (m := m) (.method d obj))
      | some (.classmethod none) =>
        -- `classmethod.__new__` leaves the callable `NULL`.
        PyPure.gap "an unset classmethod is not modelled yet"
      | some (.classmethod (some f)) =>
        if (← PyPure.immView f) matches some .none then
          PyPure.gap "a classmethod whose callable is None is not modelled yet"
        -- CPython 3.12's `classmethod` binds through its callable's `__get__`, when it has one.
        if ← hasGet f then descrGetN n f (some type) type else pure (PyPure.imm (m := m) (.method f type))
      -- CPython raises `RuntimeError: uninitialized staticmethod object`.
      | some (.staticmethod none) => PyPure.gap "an unset staticmethod is not modelled yet"
      | some (.staticmethod (some f)) => pure f
      | some (.property fget _ _ _) =>
        if noObj then pure d
        else if (← PyPure.immView fget) matches some .none then
          PyPure.gap "a property without a getter is not modelled yet"
        else callN n fget (PyPure.imm (m := m) (.tuple #[obj])) (← PyPure.allocDict)
      | some (.member owner name i) =>
        if noObj then pure d
        else do
        descrCheck owner name obj
        match ← PyReads.slotGet obj i with
          | some v => pure v
          | none => do
            let tn ← classTpName (← PyReads.classOf obj)
            raiseAttr obj name s!"'{tn}' object has no attribute '{name}'"
      -- A wrapper or method descriptor that a piece makes binds `obj` as CPython's `wrapperdescr_get`
      -- and `method_get` do: after `descr_check` of its owner, a `method-wrapper` or a
      -- `builtin_function_or_method` that captured `obj` after its own captures.
      | some (.native nf) =>
        let bound? : Option (NativeKind × Builtin) := match nf.kind with
          | .wrapperDescriptor => some (.methodWrapper, .«method-wrapper»)
          | .methodDescriptor => some (.builtinFunctionOrMethod, .«builtin_function_or_method»)
          | _ => none
        match bound?, obj? with
        -- A native function binds as a Python function does (`func_descr_get`).
        | none, some o => if nf.kind == .function then pure (PyPure.imm (m := m) (.method d o)) else pure d
        | some (k, cls), some o =>
          let some owner := nf.owner |
            PyPure.gap s!"the descriptor {nf.qualname} without an owner class is not modelled yet"
          if !(← isSubclass (← PyReads.classOf o) owner) then
            -- As for a built-in slot wrapper, CPython's message depends on whether the attribute
            -- is called as a method, which the IR doesn't show.
            if nf.kind == .wrapperDescriptor then
              PyPure.gap "a slot wrapper bound to an object of another type is not modelled yet"
            raiseBuiltin "TypeError" s!"descriptor '{nf.name}' for '{← tpNameOf owner}' objects doesn't apply to a '{← typeName o}' object"
          PyPure.allocObj (PyPure.imm (m := m) (.builtin cls))
            (.native { nf with kind := k, captured := nf.captured.push o })
        | _, _ => pure d
      | some .inst =>
        match ← lookupType (← PyReads.classOf d) "__get__" with
        -- `slot_tp_descr_get` calls `__get__` as it is, with the descriptor first.
        | some g => callN n g (PyPure.imm (m := m) (.tuple #[d, obj, type])) (← PyPure.allocDict)
        | none => pure d
      -- `super_descr_get`: a bound object, or one read with no object or with `None`, is itself.
      | some (.super (some _)) => pure d
      | some (.super none) =>
        if noObj || (← PyPure.immView obj) matches some .none then pure d
        -- CPython runs `supercheck` with a `NULL` type, whose `__class__` lookup may run code, and
        -- then raises `TypeError`.
        else PyPure.gap "binding an empty super object is not modelled yet"
      | _ => pure d
end

/-- **A call of `g`, the special method `name` that CPython's slot dispatch reaches**, bound from
`f`, the attribute found on the type `t`: where `f` is `t`'s own C slot (`isOwnSlot`), it runs as
CPython runs the C slot, with no C level of its own; anything else is called as `callN` calls it. -/
def callSlotN [PyCalls m V] (n : Nat) (name : String) (f t g args kwargs : V) : m V := do
  if ← isOwnSlot name f t then PyCalls.callBuiltin g args kwargs
  else callN n g args kwargs

/-- Whether `f`, an attribute found on a type, is one that CPython's `lookup_maybe_method` calls
unbound, since its type has `Py_TPFLAGS_METHOD_DESCRIPTOR`: a Python function, a method
descriptor or a slot wrapper, built in or native. -/
def isMethodDescriptor [PyReads m V] (f : V) : m Bool := do
  match ← PyPure.immView f with
  | some (.descr _ _ .method) | some (.descr _ _ .slotWrapper) => pure true
  | some _ => pure false
  | none => match ← PyReads.objView f with
    | some (.func ..) => pure true
    | some (.native nf) => pure (nf.kind matches .function | .methodDescriptor | .wrapperDescriptor)
    | _ => pure false

/-- The special method `f`, found on the type `t` of `self`, bound as `lookup_maybe_method` binds
it: a method descriptor (`isMethodDescriptor`) as `descrGetN` binds it, whose errors CPython
raises when it calls it; anything else by its `__get__`, where an exception gives `none`, the
`NULL` that each caller handles as CPython does. -/
def bindMaybe [PyCalls m V] (f self t : V) : m (Option V) := do
  if ← isMethodDescriptor f then return some (← descrGetN dispatchDepth f (some self) t)
  tryCatch (some <$> descrGetN dispatchDepth f (some self) t) fun _ => pure none

/-- The dunder `name`, `f`, found on the type `t` of `self`, called with `args`: bound by its
`__get__` first (a function binds `self`, as CPython's `lookup_maybe_method` and
`vectorcall_unbound` do; a value without `__get__` is called as it is), then called as the slot
dispatch calls it (`callSlotN`). -/
def callFound [PyCalls m V] (name : String) (f self t : V) (args : Array V) (kwargs : V) : m V := do
  let g ← descrGetN dispatchDepth f (some self) t
  callSlotN dispatchDepth name f t g (PyPure.imm (m := m) (.tuple args)) kwargs


/-- The `str` key `name`. -/
def strKey [PyPure m V] (name : String) : V := PyPure.imm (m := m) (.str (.ofString name))

end

end

end StrataPython.Dyn.Sem.Proto
