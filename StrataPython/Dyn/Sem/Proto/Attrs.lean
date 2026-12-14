/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Calls

set_option autoImplicit false

/-!
# Attributes

Generic over the record of primitives, CPython 3.12's attribute protocol, over the lookups of
`Lookup.lean` (`lookupType`, `descrGetN`):

* `getAttr v name`, `PyObject_GetAttr`: a user `__getattribute__`, or the generic lookup of
  `_PyObject_GenericGetAttrWithDict` (data descriptors with a `__get__` on the type, the instance
  dict, other descriptors and class attributes), `type_getattro` on a class, `super_getattro` on
  a `super` object, a module's attributes (a translated module's are the entries of its namespace
  dict); then `__getattr__` when the lookup raises
  `AttributeError`;
* `setAttr v name val`, `PyObject_SetAttr` and `PyObject_DelAttr`: a user `__setattr__` or
  `__delattr__`, else data descriptors, then the instance dict; `type.__setattr__` on a class.

An entry of a built-in type's table that no piece models yet stops with a gap.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- The value of the attribute `name` of the `builtins` module object `v`, named `mod`: an entry of
the `builtins` dict. -/
def moduleAttr [PyReads m V] (v : V) (mod : String) (gapped : Array String) (name : String) :
    m V := do
  if gapped.contains name then PyPure.gap s!"the attribute {mod}.{name} is not modelled yet"
  match ← PyReads.builtinGet name with
  | some x => pure x
  | none => raiseAttr v name s!"module '{mod}' has no attribute '{name}'"

/-- The attribute `name` of the translated module object `v`, named `mod`, once the attributes of
the module type are ruled out, as CPython's `module_getattro` reads it: the entry `name` of the
module's namespace dict, with no fallback to the builtins. A name that the dict lacks stops with a
gap when it is a dunder name (CPython's runner gives the script's module `__file__`, `__loader__`
and others, which Dyn's module lacks), when the dict holds `__getattr__` (CPython calls it) or
`__spec__` (CPython reads `__spec__._initializing`, which may run code), and when the dict's
`__name__` is missing or not an exact `str` (CPython's message is another one then). Otherwise it
raises CPython's `AttributeError`, which names the module by the `__name__` that its dict holds. -/
def translatedModuleAttr [PyReads m V] (v : V) (mod name : String) : m V := do
  let some w ← PyReads.moduleGet mod |
    PyPure.modelInvariant s!"the object of the translated module {mod} outside the module table"
  unless (← PyPure.identical v w) matches .yes do
    PyPure.modelInvariant s!"a second object of the translated module {mod}"
  if let some x ← PyReads.globalGet mod name then return x
  let what := s!"the missing attribute {mod}.{name} of a translated module"
  if name.startsWith "__" && name.endsWith "__" then PyPure.gap s!"{what} is not modelled yet"
  if (← PyReads.globalGet mod "__getattr__").isSome ||
      (← PyReads.globalGet mod "__spec__").isSome then
    PyPure.gap s!"{what}, whose module defines __getattr__ or __spec__, is not modelled yet"
  let some nameV ← PyReads.globalGet mod "__name__" |
    PyPure.gap s!"{what}, whose module has no __name__, is not modelled yet"
  let some (.str s) ← PyPure.immView nameV |
    PyPure.gap s!"{what}, whose module's __name__ is not a str, is not modelled yet"
  raiseAttr v name s!"module '{s.s}' has no attribute '{name}'"

/-- The module `{mod}.{name}` of the module table, if the table has it and it is a made module,
which only a model module's hook makes below a package: CPython's import sets a submodule as an
attribute of its package. Any other module of that name, such as a translated module that
`py.moduleDict` added to the table, stops with a gap. -/
def submoduleOf [PyReads m V] (mod name : String) : m (Option V) := do
  let some sub ← PyReads.moduleGet s!"{mod}.{name}" | return none
  let some (.module _ _ _ (.made _)) ← PyReads.objView sub |
    PyPure.gap s!"the attribute {mod}.{name} is not modelled yet"
  return some sub

/-- A gap where CPython's import of the translated module `mod` (`__main__`), which `sys.modules`
holds, may run Python code that Dyn doesn't run: when the module's dict holds `__spec__` (CPython
reads `__spec__._initializing`), and, for `from mod import …` (`fromList`), when it holds
`__getattr__` (CPython calls it for `__path__`) or `__path__` (importlib's `_handle_fromlist` then
imports submodules). CPython's runner sets the script's `__spec__` to `None`, which Dyn's module
reads as absent. -/
def mainImportGaps [PyReads m V] (mod : String) (fromList : Bool) : m Unit := do
  if (← PyReads.globalGet mod "__spec__").isSome then
    PyPure.gap s!"the import of {mod}, whose module defines __spec__, is not modelled yet"
  if fromList then
    if (← PyReads.globalGet mod "__getattr__").isSome ||
        (← PyReads.globalGet mod "__path__").isSome then
      PyPure.gap s!"from {mod} import of a module that defines __getattr__ or __path__ is not \
        modelled yet"

/-- A gap where `v`'s instance dict decides an attribute, if `v` is a built-in constant whose type
gives its instances a `__dict__` (`exit`, `help`, `builtins.__spec__`): the model holds no dict for
it. -/
def builtinDictGap [PyPure m V] (v : V) (name : String) : m Unit := do
  if let some (.builtin b) ← PyPure.immView v then
    if b.typeOf.info.instanceDict then
      PyPure.gap s!"the attribute {name} of the built-in {b.info.name} is not modelled yet"

/-- `_PyObject_GenericGetAttrWithDict(v, name)`: a data descriptor with a `__get__` on `v`'s
type, then `v`'s `__dict__`, then any other descriptor or class attribute. -/
def genericGetAttr [PyCalls m V] (v t : V) (name : String) : m V := do
  -- A plain value of a built-in type's table is no data descriptor, so the instance dict comes
  -- first; the model may not hold the value itself.
  let descr ← match ← lookupTypeEntry t name with
    | .plain b =>
      if let some dict ← PyReads.objDict v then
        if let some x ← dictFindStr dict name then return x
      builtinEntry b name
    | .entry d => pure (some d)
    | .none => pure none
  if descr.isSome then implicitDescrGapOf name t
  if let some d := descr then
    if (← isDataDescr d) && (← hasGet d) then return ← descrGetN dispatchDepth d (some v) t
  -- The dict of a built-in constant such as exit holds no name that its type has (`gen_types.py`
  -- checks this), so it decides only the names that the type lacks.
  if descr.isNone then builtinDictGap v name
  if let some dict ← PyReads.objDict v then
    -- A user class's `__dict__` descriptor, which `type.__new__` puts in its namespace.
    if name == "__dict__" && descr.isNone then return dict
    -- Its `__weakref__` descriptor is a data descriptor too, so an entry of the dict can't shadow it.
    if name == "__weakref__" && descr.isNone then implicitDescrGapOf name t
    if let some x ← dictFindStr dict name then return x
  match descr with
  | some d => if ← hasGet d then descrGetN dispatchDepth d (some v) t else pure d
  | none =>
    implicitDescrGapOf name t
    raiseAttr v name s!"'{← classTpName t}' object has no attribute '{name}'"

/-- A gap for an access `act` (a read, or a write or deletion) of `__dict__` or `__weakref__` that
reaches the class `cls` while its `mro()` runs, or after its MRO failed (its `mro()` raised, or its
result failed CPython's checks): CPython may find the descriptor that `type.__new__` put in a user
class along the metaclass's MRO, before the entry that the model finds. -/
def noMroImplicitGap [PyReads m V] (act name : String) (cls : V) : m Unit := do
  if name == "__dict__" || name == "__weakref__" then
    if let some cd ← classData? cls then
      if cd.mro matches .readying || cd.mro matches .failed then
        PyPure.gap s!"a {act} of {name} on a class whose MRO is not finished is not modelled yet"

/-- `type_getattro(cls, name)`: a data descriptor with a `__get__` on the metaclass, then the
class's own MRO, then the metaclass's other attributes. While the class's `mro()` runs, its own
side is empty, as `_PyType_Lookup` finds nothing while `tp_mro` is `NULL`. -/
def typeGetAttr [PyCalls m V] (cls : V) (name : String) : m V := do
  if name == "__new__" then cTypeNewGap cls
  let cd? ← classData? cls
  -- A name that the class gaps gaps before the metaclass's data descriptors (`__module__`,
  -- `__doc__`, …) read the class.
  if let some cd := cd? then
    if cd.gapped.contains name then
      PyPure.gap s!"the attribute {cd.name}.{name} is not modelled yet"
  let mt ← PyReads.classOf cls
  let metaAttr ← lookupType mt name
  implicitDescrGapOf name mt
  if let some d := metaAttr then
    if (← isDataDescr d) && (← hasGet d) then return ← descrGetN dispatchDepth d (some cls) mt
  let readying ← match cd? with
    | none => pure false
    | some cd => match cd.mro with
      | .c3 _ | .custom _ => pure false
      | .readying => pure true
      -- CPython runs `PyType_Ready`, and so `mro()`, again for a class whose `mro()` raised.
      | .failed => PyPure.gap "a lookup on a class whose mro() raised is not modelled yet"
      -- `_PyType_Lookup` reads the new MRO, but the class's type slots follow the old one.
      | .reset _ =>
        PyPure.gap "a lookup on a class during a __bases__ write that recomputes its MRO is not modelled yet"
  if !readying then
    -- A class along the class's own MRO may hold an implicit `__weakref__` or `__dict__` descriptor,
    -- which CPython finds before a non-data entry of the metaclass.
    implicitDescrGapOf name cls
    if let some a ← lookupType cls name then
      return ← if ← hasGet a then descrGetN dispatchDepth a none cls else pure a
  match metaAttr with
  | some d => if ← hasGet d then descrGetN dispatchDepth d (some cls) mt else pure d
  | none =>
    raiseAttr cls name s!"type object '{← classTpName cls}' has no attribute '{name}'"

/-- `super_getattro`: the attribute `name` from the classes after `thisType` in the MRO of the
start type `start`, which `super.__init__` stores with the binding (`superInit`). -/
def superGetAttr [PyCalls m V] (sup thisType obj start : V) (name : String) : m V := do
  -- `super_getattro` doesn't look `__class__` up in the MRO: it is the `super` object's own.
  if name == "__class__" then return ← genericGetAttr sup (← PyReads.classOf sup) name
  noMroImplicitGap "read" name obj
  let some mro ← mroOf start | PyPure.gap "super() of a start type that is not a class"
  let mut after := false
  let mut rest : Array V := #[]
  for c in mro do
    if after then rest := rest.push c
    else if (← PyPure.identical c thisType) == .yes then after := true
  match ← lookupMro rest.toList name with
  | some a =>
    implicitDescrGap name rest
    -- `super_getattro` passes `NULL` for the object when it is the start type itself.
    let bindTo : Option V := if (← PyPure.identical obj start) == .yes then none else some obj
    if ← hasGet a then descrGetN dispatchDepth a bindTo start else pure a
  | none =>
    implicitDescrGap name rest
    genericGetAttr sup (← PyReads.classOf sup) name

/-- A gap when `v` is a native function and `name` is one of the attributes that it gaps. -/
def nativeAttrGap [PyReads m V] (v : V) (name : String) : m Unit := do
  if let some (.native f) ← PyReads.objView v then
    if f.gapped.contains name then
      PyPure.gap s!"the attribute {name} of the built-in {f.qualname} is not modelled yet"

/-- Whether `staticmethod(f)` and `classmethod(f)` leave out `functools_wraps`'s reads of `f`
(`wrapperInit`), so that what they would copy gaps where it is read on the wrapper: `f` is an
immediate, or an object of exactly a built-in type that is not a class, a `super` object, an
exception or a member descriptor, since the reads of those may run user code (a `__doc__`
descriptor, the `__eq__` of a key in an exception's `__dict__`, a metaclass's `__getattribute__`)
and write (a class's new `__annotations__`). -/
def wrapsCopyWaits [PyReads m V] (f : V) : m Bool := do
  if (← PyPure.immView f).isSome then return true
  if ← isType f then return false
  match ← PyReads.objView f with
  | some (.super ..) | some (.exc _) | some (.member ..) => return false
  | _ => return (← PyPure.immView (← PyReads.classOf f)) matches some (.builtin _)

/-- The lookup of `getAttr` without a user `__getattr__`: by the kind of `v`. -/
def getAttrCore [PyCalls m V] (v : V) (name : String) : m V := do
  if ← isType v then return ← typeGetAttr v name
  if let some (.method f _) ← PyPure.immView v then
    -- `method_getattro`: the method type's attributes, then the function's.
    if (← lookupType (← PyReads.classOf v) name).isSome then
      return ← genericGetAttr v (← PyReads.classOf v) name
    if (← builtinClass? f) matches some .function then
      nativeAttrGap f name
      return ← genericGetAttr f (← PyReads.classOf f) name
    PyPure.gap
      s!"the attribute {name} of a method whose function isn't a function object is not modelled yet"
  match ← PyReads.objView v with
  | some (.classmethod none) | some (.staticmethod none) =>
    PyPure.gap s!"the attribute {name} of an unset classmethod or staticmethod is not modelled yet"
  | some (.classmethod (some f)) | some (.staticmethod (some f)) =>
    -- What `functools_wraps` copies from a callable whose copy waits (`wrapsCopyWaits`), and that
    -- the model doesn't hold.
    if ["__module__", "__name__", "__qualname__", "__doc__", "__annotations__", "__dict__"].contains name then
      let held ← match ← PyReads.objDict v with
        | some d => pure (name != "__dict__" && (← dictFindStr d name).isSome)
        | none => pure false
      if (← wrapsCopyWaits f) && !held then
        PyPure.gap s!"the {name} of a classmethod or staticmethod of a function is not modelled yet"
    genericGetAttr v (← PyReads.classOf v) name
  -- `super_getattro` of an object that `__init__` hasn't bound is the generic lookup.
  | some (.super none) => genericGetAttr v (← PyReads.classOf v) name
  | some (.super (some b)) => superGetAttr v b.thisType b.obj b.start name
  | some (.module mod gapped _ kind) =>
    -- `module_getattro` is the generic lookup first, which finds the module type's attributes.
    if (← lookupType (← PyReads.classOf v) name).isSome then
      PyPure.gap s!"the attribute {name} of a module, which its type gives, is not modelled yet"
    if gapped.contains name then PyPure.gap s!"the attribute {mod}.{name} is not modelled yet"
    let attrs ← match kind with
      | .builtins => return ← moduleAttr v mod gapped name
      | .translated => return ← translatedModuleAttr v mod name
      | .made attrs => pure attrs
    let own := attrs.find? (·.1 == name)
    -- CPython's import sets each imported submodule on its package, over any attribute that the
    -- package's body gave the same name; a package's attribute that is the submodule itself is
    -- the same either way. A package without an attribute of that name has the submodule when an
    -- import made it, under a name of one segment: a made module, which only a model module's
    -- hook makes below a package. The SDK counts as imported before the program starts, and a
    -- later import sets nothing, so this is CPython's answer only by the duty of the set's writer
    -- to list a model submodule only if its package binds it so for the whole run (`RunModels`).
    if let some sub ← submoduleOf mod name then
      if let some (_, x) := own then
        if (← PyPure.identical x sub) matches .yes then return x
      else if (name.splitOn ".").length == 1 then return sub
      PyPure.gap s!"the attribute {mod}.{name} is not modelled yet"
    if let some (_, x) := own then return x
    -- A module that a piece's body made has only the attributes that the body gave it. CPython's
    -- import also sets dunders such as `__name__` and `__spec__`, and CPython calls a module's
    -- `__getattr__` for a missing name, which the model doesn't.
    if (name.startsWith "__" && name.endsWith "__") || attrs.any (·.1 == "__getattr__") ||
        gapped.contains "__getattr__" then
      PyPure.gap s!"the attribute {mod}.{name} is not modelled yet"
    raiseAttr v name s!"module '{mod}' has no attribute '{name}'"
  | some (.native f) =>
    if f.gapped.contains name then
      PyPure.gap s!"the attribute {name} of the built-in {f.qualname} is not modelled yet"
    genericGetAttr v (← PyReads.classOf v) name
  | _ => genericGetAttr v (← PyReads.classOf v) name

/-- **`getattr(v, name)`**, CPython's `PyObject_GetAttr`: a method that a class of the run's model
modules declares, on its instance (`PyReads.classOrMethod`); a user `__getattribute__` if `v`'s type
has one, else the lookup by kind; then `__getattr__` of the type, when there is one and the lookup
raised `AttributeError`; without `set_attribute_error_context`. -/
def getAttrRaw [PyCalls m V] (v : V) (name : String) : m V := do
  -- A look at the instance's class would stop with a gap.
  let t ← match ← PyReads.classOrMethod v name with
    | .inl t => pure t
    | .inr x => return x
  let nameV := PyPure.imm (m := m) (.str (.ofString name))
  let (ga?, hook?) ← lookupType2 t "__getattribute__" "__getattr__"
  let attempt : m V := do
    match ga? with
    | some ga =>
      match ← PyPure.immView ga with
      | some (.descr b "__getattribute__" _) =>
        if (← defaultGetattrOwner t) == some b then
          -- With a `__getattr__` too, CPython's `slot_tp_getattr_hook` runs a built-in
          -- `__getattribute__` other than the generic one (`type`'s, a module's) through its
          -- wrapper, which counts a C level.
          if hook?.isSome && b != .object && b != .BaseException then
            PyReads.withDepth 1 (getAttrCore v name)
          else getAttrCore v name
        else PyPure.gap s!"the __getattribute__ of the built-in {b.info.name} on another type is not \
          modelled yet"
      | _ => callFound "__getattribute__" ga v t #[nameV] (← PyPure.allocDict)
    | none => getAttrCore v name
  match hook? with
  | none => attempt
  | some hook => tryCatch attempt fun x => do
    if ← isAttributeError x then
      callFound "__getattr__" hook v t #[nameV] (← PyPure.allocDict)
    else throw x

/-- **`getattr(v, name)`**, CPython's `PyObject_GetAttr`: `getAttrRaw`, and an `AttributeError`
that it raises without `name` and `obj` stops with a gap. -/
def getAttr [PyCalls m V] (v : V) (name : String) : m V :=
  tryCatch (getAttrRaw v name) fun x => do
    -- `set_attribute_error_context` writes `name` and `obj` of an `AttributeError` that has
    -- neither, which a rule at `calls` may not do to an exception that it didn't make.
    if ← isAttributeError x then
      if let some (.exc d) ← PyReads.objView x then
        if !(d.fields.any (·.1 == "name")) && !(d.fields.any (·.1 == "obj")) then
          PyPure.gap "an AttributeError without name and obj from an attribute read is not modelled yet"
    throw x

/-- `AttributeError` with the message `msg` and no fields, as CPython's attribute writes raise it. -/
def raiseAttrPlain [PyReads m V] {α : Type} (msg : String) : m α := raiseBuiltin "AttributeError" msg

/-- A write (`val = some x`) or deletion (`none`) of the attribute `n` of the exception `v`, a
getset or member descriptor of the exception class `t` (`k`), with CPython's checks. -/
def excSetAttr [PyWrites m V] (v : V) (t : Builtin) (n : String) (k : DescrKind)
    (val : Option V) : m Unit := do
  let some (.exc _) ← PyReads.objView v |
    PyPure.gap s!"a write to the attribute {t.info.name}.{n} of a value that is not an exception"
  let some x := val | match n with
    | "args" | "__context__" | "__cause__" | "__traceback__" =>
      raiseBuiltin "TypeError" s!"{n} may not be deleted"
    | _ => PyPure.gap s!"deleting the attribute {t.info.name}.{n} is not modelled yet"
  let isNone := (← PyPure.immView x) matches some .none
  let excOrNone (what : String) : m Unit := do
    if !isNone then
      let some mro ← mroOf (← PyReads.classOf x) |
        raiseBuiltin "TypeError" s!"exception {what} must be None or derive from BaseException"
      if !(← inMro (PyPure.imm (m := m) (.builtin .BaseException)) mro) then
        raiseBuiltin "TypeError" s!"exception {what} must be None or derive from BaseException"
  if t == .BaseExceptionGroup && (n == "message" || n == "exceptions") then
    raiseBuiltin "AttributeError" "readonly attribute"
  -- The unicode errors' and the `SyntaxError` family's members are not all objects: `start` and
  -- `end` are C integers, so a write checks its value.
  if t.info.mro.any ([Builtin.UnicodeError, .SyntaxError].contains ·) then
    PyPure.gap s!"a write to the attribute {t.info.name}.{n} is not modelled yet"
  match n with
  | "args" =>
    let items ← (← iterSeq x fun tn => s!"'{tn}' object is not iterable").items
    PyWrites.excSet v (.args (PyPure.imm (m := m) (.tuple items)))
  | "__context__" => excOrNone "context"; PyWrites.excSet v (.context x)
  | "__cause__" => excOrNone "cause"; PyWrites.excSet v (.cause x)
  | "__traceback__" =>
    if !isNone && !((← PyPure.immView x) matches some .traceback) then
      raiseBuiltin "TypeError" "__traceback__ must be a traceback or None"
    PyWrites.excSet v (.traceback x)
  | "__suppress_context__" =>
    let some (.bool b) ← PyPure.immView x | raiseBuiltin "TypeError" "attribute value type must be bool"
    PyWrites.excSet v (.suppressContext b)
  | _ =>
    if k != .member then PyPure.gap s!"a write to the attribute {t.info.name}.{n} is not modelled yet"
    PyWrites.excSet v (.field n (some x))

/-- The gap of an attribute write or deletion on the module `mod`; with `writesGap`, it names the
module. -/
def moduleWriteGap [PyPure m V] {α : Type} (mod : String) (writesGap : Bool) : m α :=
  if writesGap then PyPure.gap s!"an attribute write to the module {mod} is not modelled yet"
  else PyPure.gap "an attribute write to a module is not modelled yet"

/-- Whether CPython may write the classes of the metaclass `mc` by `object`'s own write in C
(`PyObject_GenericSetAttr`), which `hackcheck` then lets `object.__setattr__` and
`object.__delattr__` use: true when a class other than `object` along `mc`'s MRO holds `object`'s
own `__setattr__` or `__delattr__` under either name, or has an MRO that isn't C3's. `hackcheck`
passes only when `mc`, or a class on its chain of `tp_base`s before `type`, has `object`'s write as
its slot. Such a class derives from `type`, whose own wrappers come before `object`'s along its MRO,
so it has that slot only when the lookups of both names find `object`'s own wrappers in the
namespace of a class other than `object`. Every such class is along `mc`'s MRO: an accepted `mro()`
result holds C3's classes (`acceptMro`), so for a custom MRO the answer true is only a margin: the
check then stops with a gap even where CPython raises TypeError. A class whose MRO a running write
to `__bases__` has recomputed (`reset`) also makes the answer true, even when its new MRO is C3's:
its type slots still follow its old MRO. The namespaces are read as they are now. CPython's slots
follow them, except after a write by `object`'s own write, which leaves the slots unchanged.

With `customMro := false`, a custom MRO alone doesn't make the answer true. `setAttr` uses that.
There the hook is `type`'s and `mc`'s slot isn't `type`'s own write (`typeOwnSetAttr`), so it is
`slot_tp_setattro`. CPython's `hackcheck` then walks `mc`'s chain of `tp_base`s and refuses the
hook only at a class on it whose slot is `object`'s write. Such a class derives from `type`, and
has that slot only when its lookups of both names find `object`'s wrappers. `acceptMro` keeps the
built-in types in C3's order, so `type` comes before `object` in that class's MRO, and the
wrappers are in the namespace of a class other than `object`. That class is along `mc`'s MRO,
whose namespaces this function reads whatever the flag. `objectSlotCheck` passes
`customMro := true`: its `hackcheck` searches `mc`'s MRO, whose order a custom MRO changes, for
the class that defines `mc`'s slot. -/
def objectHookOnMeta [PyReads m V] (mc : V) (customMro : Bool := true) : m Bool := do
  let some mro ← mroOf mc | PyPure.gap "a metaclass that is not a class"
  for c in mro do
    if (← PyPure.immView c) matches some (.builtin .object) then continue
    if let some cd ← classData? c then
      match cd.mro with
      | .c3 _ => pure ()
      | .custom _ => if customMro then return true
      | .readying | .failed | .reset _ => return true
    for n in ["__setattr__", "__delattr__"] do
      if let some v ← lookupOwnK c n (PyPure.imm (m := m) (.str (.ofString n))) then
        if let some (.descr .object n' _) ← PyPure.immView v then
          if n' == "__setattr__" || n' == "__delattr__" then return true
  return false

/-- CPython's `hackcheck` for `object`'s slot `what` (`__setattr__` or `__delattr__`) applied to
`self`: TypeError when `self`'s type overrides `object`'s write in C. Of the model's values only a
class does, through `type.__setattr__`: a class's attributes are its metaclass's to write. When the
metaclass may use `object`'s own write instead (`objectHookOnMeta`), it stops with a gap: CPython
then writes the class's dict without updating the class's slots. -/
def objectSlotCheck [PyReads m V] (self : V) (what : String) : m Unit := do
  if ← isType self then
    let mc ← PyReads.classOf self
    if ← objectHookOnMeta mc then
      PyPure.gap s!"object.{what} on a class whose metaclass may use object's own write is not modelled yet"
    raiseBuiltin "TypeError" s!"can't apply this {what} to {← classTpName mc} object"

/-- An attribute write (`val = some x`) or deletion (`none`) on the instance `v`, as
`PyObject_GenericSetAttr` does it: a data descriptor on the type, else `v`'s `__dict__`. -/
def genericSetAttr [PyWrites m V] (v t : V) (name : String) (val : Option V) : m Unit := do
  match ← PyReads.objView v with
  -- A native function that a piece makes (`NativeKind.function`) is a Python function in CPython,
  -- whose writes go to its getsets and its `__dict__`, which the native doesn't follow.
  | some (.native { kind := .function, qualname, .. }) =>
    PyPure.gap s!"an attribute write to the function {qualname} is not modelled yet"
  -- CPython's module type writes by this generic write, to the module's `__dict__`. The model holds
  -- a made module's attributes in its view, with no dict to write, and a translated module's in its
  -- namespace dict, which the module table links to it (`ModuleKind`). A write could change that
  -- dict, or the dict of `builtins`, as CPython's does, but the model stops there instead, as
  -- `setattr` on a module does. So `setattr`, `object.__setattr__` and `object.__delattr__` stop
  -- here alike, on every module.
  | some (.module mod _ writesGap _) => moduleWriteGap mod writesGap
  -- What `functools_wraps` copied from a callable whose copy waits (`wrapsCopyWaits`) is in
  -- CPython's `__dict__`, where a deletion finds it, but not in the model's.
  | some (.classmethod (some f)) | some (.staticmethod (some f)) =>
    if val.isNone && ["__module__", "__name__", "__qualname__", "__doc__", "__annotations__"].contains name
        && (← wrapsCopyWaits f) then
      let held ← match ← PyReads.objDict v with
        | some d => pure (← dictFindStr d name).isSome
        | none => pure false
      if !held then
        PyPure.gap s!"a deletion of the {name} of a classmethod or staticmethod is not modelled yet"
  | _ => pure ()
  if let some cd ← classData? t then
    if cd.instanceWritesGap then
      PyPure.gap s!"an attribute write to an instance of {cd.name} is not modelled yet"
  -- Its message is built only when it is raised.
  let noAttr : m Unit := do raiseAttrPlain s!"'{← classTpName t}' object has no attribute '{name}'"
  let (plain, descr) ← match ← lookupTypeEntry t name with
    | .plain .. => pure (true, none)
    | .entry d => pure (false, some d)
    | .none => pure (false, none)
  if descr.isSome then implicitDescrGapOf name t
  -- With no `__dict__`, a name that the type has is read-only.
  let noDict : m Unit := do
    builtinDictGap v name
    if plain || descr.isSome then
      raiseAttrPlain s!"'{← classNameOf t}' object attribute '{name}' is read-only"
    else noAttr
  if let some d := descr then
    if ← isDataDescr d then
      match ← PyPure.immView d with
      | some (.descr .function "__name__" _) =>
        let some x := val | return ← raiseBuiltin "TypeError" "__name__ must be set to a string object"
        let some s ← strArg? "a function __name__" x |
          return ← raiseBuiltin "TypeError" "__name__ must be set to a string object"
        return ← PyWrites.funcSetName v s
      | some (.descr .function "__annotations__" _) =>
        -- `func_set_annotations`: `None` and a deletion empty it, and the next read makes a new
        -- empty dict (`funcAnnotationsGet`); a dict subclass's instance is kept as it is.
        let x? ← match val with
          | none => pure none
          | some x => if (← PyPure.immView x) matches some .none then pure none else pure (some x)
        if let some x := x? then
          if !(← isDictLike x) then
            return ← raiseBuiltin "TypeError" "__annotations__ must be set to a dict object"
        return ← PyWrites.funcSetAnnotations v x?
      | some (.descr t' n k) =>
        if t'.info.mro.contains .BaseException then return ← excSetAttr v t' n k val
        return ← PyPure.gap s!"a write to the attribute {t'.info.name}.{n} is not modelled yet"
      | _ => match ← PyReads.objView d with
        | some (.property _ fset fdel _) =>
          let f := if val.isSome then fset else fdel
          if (← PyPure.immView f) matches some .none then
            return ← PyPure.gap "a write to a property without a setter or deleter is not modelled yet"
          let args := match val with
            | some x => PyPure.imm (m := m) (.tuple #[v, x])
            | none => PyPure.imm (m := m) (.tuple #[v])
          discard <| callN dispatchDepth f args (← PyPure.allocDict)
          return
        | some (.member owner n i) =>
          descrCheck owner n v
          match val with
          | some x => return ← PyWrites.slotSet v i x
          | none =>
            if (← PyReads.slotGet v i).isNone then return ← raiseAttrPlain n
            return ← PyWrites.slotDel v i
        | some .inst =>
          let dt ← PyReads.classOf d
          let (hook, args) := match val with
            | some x => ("__set__", #[v, x])
            | none => ("__delete__", #[v])
          match ← lookupType dt hook with
          | some f =>
            discard <| callFound hook f d dt args (← PyPure.allocDict)
            return
          | none => return ← raiseAttrPlain s!"__{if val.isSome then "set" else "delete"}__"
        | _ => pure ()
  -- The `__weakref__` and `__dict__` descriptors that `type.__new__` puts in a user class's
  -- namespace take a write or a deletion before the instance dict does.
  if descr.isNone && (name == "__weakref__" || (name == "__dict__" && (← PyReads.objDict v).isNone)) then
    implicitDescrGapOf name t
  if name == "__dict__" && (← PyReads.objDict v).isSome then
    PyPure.gap "assigning or deleting an instance's __dict__ is not modelled yet"
  -- A function or an exception makes its `__dict__` on its first attribute write.
  let dict? ← match ← PyReads.objDict v with
    | some d => pure (some d)
    | none => match ← PyReads.objView v with
      | some (.func ..) | some (.exc _) =>
        if val.isSome then some <$> PyWrites.objEnsureDict v else pure none
      | _ => pure none
  let some dict := dict? | noDict
  let k := strKey (m := m) name
  match val with
  | some x => PyWrites.dictSet dict k x none fun _ =>
      PyPure.gap "an instance dict whose keys run user code is not modelled yet"
  | none =>
    let r ← PyWrites.dictDelete dict k none fun _ =>
      PyPure.gap "an instance dict whose keys run user code is not modelled yet"
    if r.isNone then noAttr

/-- A gap when CPython's write to the class `cd` may not reach the method cache of a class below
it (`cd.cacheCuts`, which a write to `__bases__` counts): CPython may then keep finding the old
value on that class, while the model finds the new one. -/
def cacheCutGap [PyPure m V] (cd : ClassData V) : m Unit := do
  if cd.cacheCuts > 0 then
    PyPure.gap "an attribute write that CPython's method cache may not see is not modelled yet"

/-- The most steps that a walk over the lists of subclasses takes; past it, the walk stops with a
gap. `Builtins.visitSubclasses` counts each class that it visits, the one it starts from included,
and `resetBelow` each time a list of subclasses holds a class. -/
def subclassVisitFuel : Nat := 100000

/-- The value that the bucket `b` holds for `v`, where `eq` tells the objects of the bucket apart. -/
def bucketFind?.{u} {n : Type → Type u} [Monad n] {W α : Type} (eq : W → W → n Bool)
    (b : Array (W × α)) (v : W) : n (Option α) := do
  for (x, a) in b do
    if ← eq x v then return some a
  return none

/-- The bucket `b` with the value `a` for `v`, where `eq` tells the objects of the bucket apart: in
`v`'s place when `b` holds `v`, else at the end. -/
def bucketSet.{u} {n : Type → Type u} [Monad n] {W α : Type} (eq : W → W → n Bool)
    (b : Array (W × α)) (v : W) (a : α) : n (Array (W × α)) := do
  let mut out : Array (W × α) := #[]
  let mut found := false
  for (x, y) in b do
    if !found && (← eq x v) then
      out := out.push (x, a)
      found := true
    else out := out.push (x, y)
  return if found then out else out.push (v, a)

/-- A table from objects to values, keyed by identity: an object's `addrHash` picks its bucket, and
`isOp` tells the objects of a bucket apart. -/
abbrev IdTable (V α : Type) := Std.HashMap Hash (Array (V × α))

/-- The value that the table `t` holds for the object `v`. -/
def IdTable.find? [PyPure m V] {α : Type} (t : IdTable V α) (v : V) : m (Option α) := do
  bucketFind? isOp (t.getD (← PyPure.addrHash v) #[]) v

/-- The table `t` with the value `a` for the object `v`. -/
def IdTable.set [PyPure m V] {α : Type} (t : IdTable V α) (v : V) (a : α) : m (IdTable V α) := do
  let h ← PyPure.addrHash v
  return t.insert h (← bucketSet isOp (t.getD h #[]) v a)

/-- Whether one of the classes `subs`, or a class below one of them through the lists of
subclasses, has the MRO that a running write to `__bases__` has recomputed (`reset`). It looks at
each class once; past `fuel` steps (`subclassVisitFuel`), it stops with a gap. -/
def resetBelow [PyReads m V] (subs : Array V) (fuel : Nat := subclassVisitFuel) : m Bool := do
  let mut todo := subs
  let mut seen : IdTable V Unit := {}
  for _ in [:fuel] do
    let some s := todo.back? | return false
    todo := todo.pop
    if (← seen.find? s).isSome then continue
    seen ← seen.set s ()
    let some sd ← classData? s | PyPure.modelInvariant "a linked class that is not a class object"
    if sd.mro matches .reset _ then return true
    todo := todo ++ sd.subclasses
  if todo.isEmpty then return false
  PyPure.gap "a write to a special name of a class over more subclasses than the model follows"

/-- Whether `name` is a special name, of the form `__x__`. -/
def isSpecialName (name : String) : Bool :=
  name.length > 4 && name.startsWith "__" && name.endsWith "__"

/-- An attribute write or deletion on the class `cls`, as `type.__setattr__` does it: an immutable
type refuses, and a built-in type that isn't immutable gaps; a class whose namespace the model
doesn't hold as CPython's dict (`ClassData.nsFollowsCPython`) gaps; `type`'s own `__bases__`
descriptor runs `type_set_bases`; a name that the model doesn't follow there gaps, and so does a
class whose writes CPython's method cache may not see (`cacheCutGap`); else the namespace. -/
def typeSetAttr [PyWrites m V] (cls : V) (name : String) (val : Option V) : m Unit := do
  match ← PyPure.immView cls with
  | some (.builtin b) =>
    if !b.info.immutable then
      PyPure.gap s!"an attribute write to the mutable built-in type {b.info.name} is not modelled yet"
    raiseBuiltin "TypeError" s!"cannot set '{name}' attribute of immutable type '{b.info.tpName}'"
  | _ => pure ()
  let some cd ← classData? cls | PyPure.gap "an attribute write to a class that is not a class"
  if cd.immutable then
    raiseBuiltin "TypeError" s!"cannot set '{name}' attribute of immutable type '{← classTpName cls}'"
  if !cd.nsFollowsCPython then
    PyPure.gap s!"an attribute write to the class {cd.name} is not modelled yet"
  if name == "__del__" then PyPure.gap "a class with a finalizer is not modelled yet"
  noMroImplicitGap "write or deletion" name cls
  -- `type.__setattr__` is the generic write on the class: a data descriptor of the metaclass first.
  let mt ← PyReads.classOf cls
  implicitDescrGapOf name mt
  if let some d ← lookupType mt name then
    -- `type`'s own `__bases__` runs `type_set_bases`, whose body is the method table's
    -- (`typeSetBasesHook`); its `check_set_special_type_attr` refuses a deletion first.
    if (← PyPure.immView d) matches some (.descr .type "__bases__" .getset) then
      let some x := val |
        raiseBuiltin "TypeError" s!"cannot delete '__bases__' attribute of immutable type '{← classTpName cls}'"
      discard <| PyCalls.callBuiltin (PyPure.imm (m := m) (.bound cls .type typeSetBasesHook .getset))
        (PyPure.imm (m := m) (.tuple #[x])) (← PyPure.allocDict)
      return
    -- `type`'s own `__annotations__` writes the class's namespace, as the code below does.
    if (← isDataDescr d) && !((← PyPure.immView d) matches some (.descr .type "__annotations__" _)) then
      PyPure.gap "a class attribute write through the metaclass's data descriptor is not modelled yet"
  -- A write replaces the `__weakref__` entry that CPython's namespace may hold and the model's
  -- doesn't, and a deletion removes it.
  if name == "__weakref__" then implicitDescrGap name #[cls]
  -- A write of `__new__` changes the class's `tp_new` by `update_one_slot`'s rules, which depend
  -- on the `tp_new` the class had before, so the class's namespace no longer tells it.
  if (name.startsWith "__" && name.endsWith "__") &&
      ["__class__", "__bases__", "__name__", "__qualname__", "__module__", "__mro__", "__dict__",
        "__doc__", "__new__"].contains name then
    PyPure.gap s!"a write to the attribute {name} of a class is not modelled yet"
  let special := isSpecialName name
  -- While a write to `__bases__` holds the class, `update_slot` would read MROs that the write
  -- hasn't finished.
  if cd.basesWrite.isSome && special then
    PyPure.gap s!"a write to the special name {name} of a class during a write to __bases__ is not modelled yet"
  -- `update_slot` also recomputes the type slots of the classes below the class, along their MROs.
  -- For a class whose MRO a running write to `__bases__` has recomputed, they follow the new MRO,
  -- and they still do after the write is undone.
  if special then
    if ← resetBelow cd.subclasses then
      PyPure.gap s!"a write to the special name {name} of a class below which a running __bases__ write has recomputed an MRO is not modelled yet"
  -- After a special name's write, `update_slot` looks the name up on the class, which runs
  -- `PyType_Ready`, and so `mro()`, again for a class whose `mro()` raised.
  match cd.mro with
  | .c3 _ | .custom _ | .readying | .reset _ => pure ()
  | .failed =>
    if special then
      PyPure.gap "a write of a special attribute to a class whose mro() raised is not modelled yet"
  cacheCutGap cd
  let k := strKey (m := m) name
  match val with
  | some x => PyWrites.dictSet cd.ns k x none fun _ => PyPure.gap "a namespace key that runs user code"
  | none =>
    let r ← PyWrites.dictDelete cd.ns k none fun _ => PyPure.gap "a namespace key that runs user code"
    if r.isNone then
      -- CPython's namespace of the class may hold a `__weakref__` descriptor that `type.__new__`
      -- put there, and the model's namespace doesn't hold it.
      implicitDescrGap name #[cls]
      -- `type_set_annotations` names only the attribute.
      if name == "__annotations__" then raiseAttrPlain name
      raiseAttrPlain s!"type object '{← classTpName cls}' has no attribute '{name}'"
    -- `numSlotOf` can't tell the number slot of `+` and `*` from the namespace after this.
    if ["__add__", "__radd__", "__mul__", "__rmul__"].contains name then
      PyWrites.classNoteNumDelete cls name
    -- After this deletion, CPython's `update_slot` finds no `__next__` on a class whose MRO is not
    -- set yet, even when a base has one, and sets `tp_iternext` to `_PyObject_NextNotImplemented`.
    -- `PyType_Ready` then adds a `__next__` slot wrapper for it to the namespace, which the model
    -- doesn't do.
    if name == "__next__" && cd.mro matches .readying then
      PyPure.gap "a deletion of __next__ from a class whose MRO is not finished is not modelled yet"

/-- Whether the `tp_setattro` slot of the metaclass `mc`, which writes the attributes of `mc`'s
classes, is `type`'s own write (`type_setattro`). By `update_one_slot`, it is when the lookup of
`__setattr__` along `mc`'s MRO finds `type`'s own `__setattr__`, and the lookup of `__delattr__`
finds `type`'s own `__delattr__`, whatever the order of that MRO. The slot follows the namespaces as
they are now:
- `type`'s write of either name to a class along `mc`'s MRO runs `update_slot`, which recomputes the
  slots of that class and of its subclasses;
- `update_slot` skips a subclass that holds the name itself, and the subclasses below it. Their
  lookups still find the same entry: the class written isn't a built-in type, and `acceptMro` puts
  each class before each of its bases that isn't one, so the skipped class comes before the class
  written in each of their MROs;
- `object`'s own write doesn't recompute the slots, and the model stops with a gap at every such
  write to a class.
While a running write to `__bases__` has recomputed `mc`'s MRO, `mc`'s slot still follows its old
MRO, and `mroOf` stops with a gap. -/
def typeOwnSetAttr [PyReads m V] (mc : V) : m Bool := do
  let some mro ← mroOf mc | return false
  for n in ["__setattr__", "__delattr__"] do
    let some v ← lookupMro mro.toList n | return false
    let some (.descr b n' _) ← PyPure.immView v | return false
    unless b == .type && n' == n do return false
  return true

/-- **`setattr(v, name, x)`** (`val = some x`) or **`delattr(v, name)`** (`none`), CPython's
`PyObject_SetAttr`: a user `__setattr__` or `__delattr__`, else by the kind of `v`. These stop with
a gap: a built-in hook on a class whose metaclass doesn't have `type`'s own write as its slot
(`typeOwnSetAttr`) and may use `object`'s own write (`objectHookOnMeta`, where a custom MRO alone
doesn't count), and `type`'s hook on an object that isn't a class. -/
def setAttr [PyWrites m V] (v : V) (name : String) (val : Option V) : m Unit := do
  let t ← PyReads.classOf v
  let hookName := if val.isSome then "__setattr__" else "__delattr__"
  -- `object`'s and `type`'s own hooks are the generic writes below.
  let builtinHook (n : String) : m Bool := do
    let some hook ← lookupType t n | return true
    return match ← PyPure.immView hook with
      | some (.descr b n' _) => (b == .object || b == .type) && n' == n
      | _ => false
  if let some hook ← lookupType t hookName then
    if !(← builtinHook hookName) then
      let nameV := strKey (m := m) name
      let args := match val with
        | some x => #[nameV, x]
        | none => #[nameV]
      discard <| callFound hookName hook v t args (← PyPure.allocDict)
      return
    -- CPython refuses `type`'s hook on an object that isn't a class. On a class whose metaclass
    -- doesn't have `type`'s own write as its slot and may use `object`'s own write, it may refuse
    -- the hook, or write the class's dict without `update_slot`. A custom MRO alone doesn't
    -- matter here (`objectHookOnMeta`'s `customMro`). This is the check for a write to
    -- `__bases__` too, as `typeSetAttr` runs only from here. The model doesn't run the built-in
    -- `type.__setattr__` or `type.__delattr__` yet. A model of them needs its own `hackcheck`, as
    -- `objectSlotCheck` is for `object`'s.
    if let some (.descr b _ _) ← PyPure.immView hook then
      if ← isType v then
        let msg := s!"{hookName} on a class whose metaclass may use object's own write is not modelled yet"
        if b == .object then PyPure.gap msg
        else unless ← typeOwnSetAttr t do
          if ← objectHookOnMeta t (customMro := false) then PyPure.gap msg
      else if b == .type then
        PyPure.gap s!"type's {hookName} on an object that isn't a class is not modelled yet"
  let write : m Unit := do
    if ← isType v then return ← typeSetAttr v name val
    genericSetAttr v t name val
  -- `__setattr__` and `__delattr__` share one slot: when the other one is the class's own, CPython
  -- runs the built-in hook through its wrapper, which counts a C level.
  if ← builtinHook (if val.isSome then "__delattr__" else "__setattr__") then write
  else PyReads.withDepth 1 write


/-- The import of the one module `module`, without the packages above it: the module from the module
table, or, at its first import, the module that a piece's body makes (`importHook`), which adds it
to the table; a module that no piece makes stops with a gap. A translated module gives its object
only to an import of `__main__`, the name under which the script runs, as the import's whole name
(`whole`), not as a package step, and only past `mainImportGaps` (`fromList` tells whether the
import is a `from` import). Any other import of a translated module stops with a gap, as does a package step, such as `__main__` in
`import __main__.sub` (CPython raises `ModuleNotFoundError` there). So does a body that raises
after it added its module to the table: CPython removes the failed module from `sys.modules`, and
a rule can't remove a table entry. A body that gives a program a module object (a modelled
`__import__` or `sys.modules`, for example) goes through `importModule`, or tests the module's kind
(`ModuleKind`). -/
def importOne [PyCalls m V] (module : String) (whole fromList : Bool) : m V := do
  if let some v ← PyReads.moduleGet module then
    if let some (.module _ _ _ .translated) ← PyReads.objView v then
      unless whole && module == "__main__" do
        PyPure.gap s!"import of the translated module {module} is not modelled yet"
      mainImportGaps module fromList
    return v
  let hook := PyPure.imm (m := m) (.bound (PyPure.imm (m := m) .none) .module (importHook module) .method)
  let args := PyPure.imm (m := m) (.tuple #[])
  let v ← tryCatch (PyCalls.callBuiltin hook args (← PyPure.allocDict)) fun x => do
    -- The body raised after it added its module to the table.
    if (← PyReads.moduleGet module).isSome then
      PyPure.gap s!"the failed import of {module} is not modelled yet"
    throw x
  -- CPython's import gives the module that the table holds after the body, which may be another
  -- one than the body returns; the next import finds the module in the table.
  if let some w ← PyReads.moduleGet module then return w
  PyReads.moduleAdd module v
  return v

/-- **`import module`**: each package above the module first, outermost first (`a`, then `a.b`, for
`a.b.c`), as CPython's import does, then the module itself, each by `importOne`; `fromList` tells
whether the import is a `from` import. -/
def importModule [PyCalls m V] (module : String) (fromList : Bool) : m V := do
  importCheck
  let parts := module.splitOn "."
  for i in List.range (parts.length - 1) do
    discard <| importOne (".".intercalate (parts.take (i + 1))) false false
  importOne module true fromList

/-- `from module import name`: an entry of the `builtins` module, or CPython's `ImportError`;
any other module stops with a gap. -/
def importFrom [PyCalls m V] (module name : String) : m V := do
  importCheck
  if module != "builtins" then
    -- `IMPORT_FROM` reads the attribute of the imported module; a missing one, whose
    -- `ImportError` names the module's file, stops with a gap.
    let mod ← importModule module true
    return ← tryCatch (getAttrRaw mod name) fun x => do
      if ← isAttributeError x then
        PyPure.gap s!"from {module} import {name} of a name that the module lacks is not modelled yet"
      throw x
  match ← PyReads.builtinGet name with
  | some v => pure v
  | none =>
    -- `IMPORT_FROM` reads an attribute of the module object, and the module type's own
    -- attributes, such as `__dict__`, are all dunder names.
    if name.startsWith "__" && name.endsWith "__" then
      PyPure.gap s!"from builtins import {name} is not modelled yet"
    let msg := s!"cannot import name '{name}' from 'builtins' (unknown location)"
    raiseBuiltin "ImportError" msg
      #[("msg", PyPure.imm (m := m) (.str (.ofString msg))),
        ("name", PyPure.imm (m := m) (.str (.ofString "builtins"))),
        ("path", PyPure.imm (m := m) .none),
        ("name_from", PyPure.imm (m := m) (.str (.ofString name)))]

end

end

end StrataPython.Dyn.Sem.Proto
