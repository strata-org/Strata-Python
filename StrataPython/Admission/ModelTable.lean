/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission.ModelMro

set_option autoImplicit false

/-!
# The admission pass: what each PySpec model class defines

A PySpec model stands for a library, so a program must not depend on what the model doesn't
define (`docs/PythonToDyn.md` §11, "The admission rule for PySpec models"). This module gives
what the admission pass needs to know: the names that each model class defines, its MRO
(`ModelMro.lean`), and the operations with the special methods that CPython 3.12 looks
up for each. The pass checks an operation only on a fresh instance and only when `nodeOperations`
gives it (`Operation.checkedByPass`); the analysis-based rule `model-special-methods` covers the
others. A name that a standard-library class provides, `object`'s included, counts as not
defined: in the model it gives the standard library's answer, while the library may give another.

The pass rejects every program class whose base is a model class, so the MROs here hold only model
and standard-library classes.
-/

namespace StrataPython.Admission.Model

open StrataPython.Specs

public section

/-! ## Classes and their MRO -/

/-- What one model class defines. -/
structure ModelClassInfo where
  module : String
  /-- Its path in the module, outer classes first. -/
  path : Array String
  /-- The names that its class body stores and the model defines: its methods, class
      variables and nested classes, and the synthesized `__init__`, but not its fields. -/
  ownNames : Std.HashSet String
  /-- The names that its class body stores but the model doesn't define as the library does:
      its overloaded methods, which an extern with no contract stands for, `__module__`, which
      names the model's module, `__doc__`, the synthesized `__getattr__`, and its fields. A field
      may have a value in the class body (`x: int = 0`), which then hides a base's attribute of
      that name; the declarations don't always say whether it has one. A lookup stops at these
      names, and no base answers. -/
  held : Std.HashSet String
  /-- Whether CPython sets `__hash__` to None in its dict: it defines `__eq__` and not
      `__hash__`. -/
  hashNone : Bool
  /-- Its bases, in order. -/
  bases : Array ClassNode
  /-- The names that its declaration binds more than once (`boundTwice`). -/
  twice : Std.HashSet String := {}
  /-- Its declaration's fields, nested classes and methods by name, and its class variables by
      name with the first one's value, so that a read of a name looks each kind up once. -/
  fields : Std.HashMap String StrataPython.Specs.ClassField := {}
  nested : Std.HashSet String := {}
  classVars : Std.HashMap String String := {}
  methods : Std.HashSet String := {}
deriving Inhabited

/-- What the admission pass needs to know about a model set's classes. -/
structure AdmissionInfo where
  /-- Every model class, keyed by its module and path. -/
  classes : Std.HashMap (String × Array String) ModelClassInfo := {}
  /-- The MRO of every model class, or `none` where CPython's computation fails. -/
  mros : Std.HashMap ClassNode (Option (List ClassNode)) := {}
deriving Inhabited

/-- The bases of the class `n` of the model set `classes` (`ClassNode.basesIn`). -/
def nodeBases (classes : Std.HashMap (String × Array String) ModelClassInfo) :
    ClassNode → Option (Array ClassNode) :=
  ClassNode.basesIn fun
    | .model m p => classes[(m, p)]?.map (·.bases)
    | .std _ => none

/-- A depth bound for the class hierarchy of `classes`. Bases come before their subclasses
(PySpec rejects a base that isn't declared before), so a path of bases holds each model class
once, then standard-library classes, each once. A cycle runs the fuel out, which gives no MRO and
admits nothing. -/
def depthBound (classes : Std.HashMap (String × Array String) ModelClassInfo) : Nat :=
  classes.size + stdBases.size + 1

/-- The MRO of `n`, or `none` where CPython would fail to compute it. -/
def AdmissionInfo.mroOf (a : AdmissionInfo) (n : ClassNode) : Option (Array ClassNode) :=
  match a.mros[n]? with
  | some r => r.map (·.toArray)
  | none => (((linearize (nodeBases a.classes) (depthBound a.classes) n).run' a.mros).run).map
      (·.toArray)

/-- The names that the class declaration `d` binds more than once: as two of a field, a nested
class, a class variable and a method (an overload counts as the method), or twice as a nested
class, a class variable or a method other than an overloaded one. CPython's class body keeps the
last binding, but the declaration doesn't keep the order of its kinds, so the rules don't know
which one the class holds. Two fields of one name are one field. -/
def boundTwice (d : StrataPython.Specs.ClassDef) : Std.HashSet String := Id.run do
  let plain := (d.methods.filter (!·.isOverload)).map (·.name)
  let mut seen : Std.HashSet String := {}
  let mut twice : Std.HashSet String := {}
  -- A name of two kinds: each kind's names count once each.
  for names in [d.fields.map (·.name), d.subclasses.map (·.name), d.classVars.map (·.name),
      d.methods.map (·.name)] do
    let mut here : Std.HashSet String := {}
    for n in names do
      if !here.contains n then
        if seen.contains n then twice := twice.insert n
        here := here.insert n
        seen := seen.insert n
  -- A name bound twice as one kind.
  for names in [d.subclasses.map (·.name), d.classVars.map (·.name), plain] do
    let mut once : Std.HashSet String := {}
    for n in names do
      if once.contains n then twice := twice.insert n
      once := once.insert n
  return twice

/-- What each class of the model table `t` defines, with its MRO. -/
def admissionInfo (t : Table) : AdmissionInfo := Id.run do
  let mut classes : Std.HashMap (String × Array String) ModelClassInfo := {}
  for c in t.classes do
    let d := c.decl
    let hasInit := c.declares t "__init__"
    let plain := (d.methods.filter (!·.isOverload)).map (·.name)
    let plainSet : Std.HashSet String := plain.foldl (·.insert ·) {}
    let fields : Std.HashMap String StrataPython.Specs.ClassField :=
      d.fields.foldl (fun m f => if m.contains f.name then m else m.insert f.name f) {}
    -- A name bound twice is held, not defined: the rules don't know which binding the class keeps.
    let twice := boundTwice d
    let ownNames : Std.HashSet String := (plain ++ d.classVars.map (·.name) ++
      d.subclasses.map (·.name) ++ (if hasInit then #[] else #["__init__"])).foldl
        (fun s n => if fields.contains n || twice.contains n then s else s.insert n) {}
    let overloaded := ((d.methods.filter (·.isOverload)).map (·.name)).filter (!plainSet.contains ·)
    -- A synthesized `__getattr__` stands for no method of the library, and CPython stores
    -- `__doc__ = None` in a class body without a docstring. A field may hide a base's name.
    let held : Std.HashSet String := (overloaded ++ d.fields.map (·.name) ++ twice.toArray ++
      #["__module__", "__doc__"] ++ (if c.declares t "__getattr__" then #[] else #["__getattr__"])).foldl
        (·.insert ·) {}
    -- CPython's `__hash__` rule sees every name that the body stores.
    let stores (n : String) := ownNames.contains n || held.contains n
    let bases := d.bases.map t.baseNode
    classes := classes.insert (c.module, c.path)
      { module := c.module, path := c.path, ownNames, held, bases, twice, fields
        nested := d.subclasses.foldl (·.insert ·.name) {}
        classVars := d.classVars.foldl (fun m v => if m.contains v.name then m else m.insert v.name v.value) {}
        methods := d.methods.foldl (·.insert ·.name) {}
        hashNone := stores "__eq__" && !stores "__hash__" }
  let fuel := depthBound classes
  let mros := (classes.keys.forM fun (m, p) =>
    discard (linearize (nodeBases classes) fuel (.model m p))).run {} |>.run.2
  return { classes, mros }

/-! ## Names -/

/-- What finds a name along an MRO. -/
inductive Owner where
  /-- A model class defines it. -/
  | model (module : String) (path : Array String)
  /-- A standard-library class comes first, or a model class holds the name without defining
      it, such as an overloaded method or a `__hash__` set to None: the library may give
      another answer. -/
  | other
deriving Inhabited, BEq, Repr

/-- Whether a model class defines the name. -/
def Owner.isDefined : Owner → Bool
  | .other => false
  | _ => true

/-- What finds `name` along `mro`. -/
def AdmissionInfo.lookup (a : AdmissionInfo) (mro : Array ClassNode) (name : String) : Owner :=
  let find (n : ClassNode) : Option Owner := match n with
    | .model m p => match a.classes[(m, p)]? with
      | some i =>
        if i.ownNames.contains name then some (.model m p)
        else if i.held.contains name || (name == "__hash__" && i.hashNone) then some .other
        else none
      | none => some .other
    | .std _ => some .other
  (mro.toList.findSome? find).getD .other

/-- Whether a model class of the MRO of the model class `c` holds `__new__`, which may return an
instance of another class, so that `c(...)` may not be an instance of `c`. For a class whose MRO the
pass can't compute, `false`: the rules admit nothing on its instances anyway. -/
def AdmissionInfo.declaresNew (a : AdmissionInfo) (c : String × Array String) : Bool :=
  match a.mroOf (.model c.1 c.2) with
  | none => false
  | some mro => mro.any fun
    | .model m p => (a.classes[(m, p)]?).any fun i =>
      i.ownNames.contains "__new__" || i.held.contains "__new__"
    | .std _ => false

/-- The names that a class attribute read finds on the metaclass `type` before the class's MRO:
`type`'s data descriptors. `type` gives them from the model's class, which may differ from the
library's, e.g. `__module__` names where the library defines the class. -/
def typeDataDescriptors : Array String :=
  #["__name__", "__qualname__", "__module__", "__doc__", "__dict__", "__bases__", "__base__",
    "__mro__", "__annotations__", "__type_params__", "__abstractmethods__", "__text_signature__",
    "__basicsize__", "__itemsize__", "__flags__", "__weakrefoffset__", "__dictoffset__"]

/-- Whether the model defines `name` on the class `c`, so that the program may read `c.name`. -/
def AdmissionInfo.classDefines (a : AdmissionInfo) (c : ClassNode) (name : String) : Bool :=
  !typeDataDescriptors.contains name &&
    ((a.mroOf c).any fun mro => (a.lookup mro name).isDefined)

/-! ## Operations -/

/-- A binary operator with special methods. -/
inductive BinOp where
  | add | sub | mul | matmul | truediv | floordiv | mod | divmod | pow | lshift | rshift
  | and | or | xor
deriving Inhabited, DecidableEq, Repr

/-- Every binary operator. -/
@[expose] def BinOp.all : List BinOp :=
  [.add, .sub, .mul, .matmul, .truediv, .floordiv, .mod, .divmod, .pow, .lshift, .rshift, .and,
    .or, .xor]

/-- The name of the operator in its special methods: `add` in `__add__`. -/
def BinOp.name : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .matmul => "matmul"
  | .truediv => "truediv" | .floordiv => "floordiv" | .mod => "mod" | .divmod => "divmod"
  | .pow => "pow" | .lshift => "lshift" | .rshift => "rshift" | .and => "and" | .or => "or"
  | .xor => "xor"

/-- The operator as a program writes it, `+`; `divmod` is a function. -/
def BinOp.symbol : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .matmul => "@" | .truediv => "/"
  | .floordiv => "//" | .mod => "%" | .divmod => "divmod" | .pow => "**" | .lshift => "<<"
  | .rshift => ">>" | .and => "&" | .or => "|" | .xor => "^"

/-- A comparison operator. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving Inhabited, DecidableEq, Repr

/-- Every comparison operator. -/
@[expose] def CmpOp.all : List CmpOp := [.eq, .ne, .lt, .le, .gt, .ge]

/-- The name of the operator in its special method: `lt` in `__lt__`. -/
def CmpOp.name : CmpOp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

/-- The operator that CPython calls on the right operand: `y < x` calls `x.__gt__`. -/
def CmpOp.reflected : CmpOp → CmpOp
  | .eq => .eq | .ne => .ne | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le

/-- The operator as a program writes it. -/
def CmpOp.symbol : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- Which operand of a binary operation or a comparison the instance `x` is. -/
inductive Side where
  | left | right
deriving Inhabited, DecidableEq, Repr

/-- An abstract class of `collections.abc` whose `__subclasshook__` makes `isinstance` test which
methods a class has, without calling them. -/
inductive HookAbc where
  | hashable | awaitable | coroutine | asyncIterable | asyncIterator | asyncGenerator | iterable
  | iterator | reversible | generator | sized | container | collection | callable | buffer
deriving Inhabited, DecidableEq, Repr

/-- Every such abstract class. -/
@[expose] def HookAbc.all : List HookAbc :=
  [.hashable, .awaitable, .coroutine, .asyncIterable, .asyncIterator, .asyncGenerator, .iterable,
    .iterator, .reversible, .generator, .sized, .container, .collection, .callable, .buffer]

/-- The class's name in `collections.abc`. -/
def HookAbc.name : HookAbc → String
  | .hashable => "Hashable" | .awaitable => "Awaitable" | .coroutine => "Coroutine"
  | .asyncIterable => "AsyncIterable" | .asyncIterator => "AsyncIterator"
  | .asyncGenerator => "AsyncGenerator" | .iterable => "Iterable" | .iterator => "Iterator"
  | .reversible => "Reversible" | .generator => "Generator" | .sized => "Sized"
  | .container => "Container" | .collection => "Collection" | .callable => "Callable"
  | .buffer => "Buffer"

/-- The methods that the class's `__subclasshook__` checks, in CPython 3.12. -/
def HookAbc.methods : HookAbc → Array String
  | .hashable => #["__hash__"] | .awaitable => #["__await__"]
  | .coroutine => #["__await__", "send", "throw", "close"]
  | .asyncIterable => #["__aiter__"] | .asyncIterator => #["__aiter__", "__anext__"]
  | .asyncGenerator => #["__aiter__", "__anext__", "asend", "athrow", "aclose"]
  | .iterable => #["__iter__"] | .iterator => #["__iter__", "__next__"]
  | .reversible => #["__reversed__", "__iter__"]
  | .generator => #["__iter__", "__next__", "send", "throw", "close"]
  | .sized => #["__len__"] | .container => #["__contains__"]
  | .collection => #["__len__", "__iter__", "__contains__"] | .callable => #["__call__"]
  | .buffer => #["__buffer__"]

/-- An operation that CPython performs through special methods of the type of an operand `x`.
An operation that this type doesn't list is not admitted on an instance of a model class. The
admission pass checks only the operations that `nodeOperations` gives an operand
(`Operation.checkedByPass`), and only on a fresh instance `C(...)`: `x + y` needs
`binary .add .left` for `x`, and `binary .add .right` for `y`. Every other operation on a model
instance falls to the analysis-based rule `model-special-methods`. -/
inductive Operation where
  /-- `bool(x)`, `if x`, `while x`, `not x`, `x and y`, `x or y`. -/
  | truth
  /-- `len(x)`. -/
  | len
  /-- `iter(x)`, `for _ in x`, comprehensions, `a, b = x` and `{*x}`; the loop's `next` is
      the iterator's operation. -/
  | iter
  /-- `next(x)`. -/
  | next
  /-- `async for _ in x`. -/
  | asyncIter
  /-- `y in x`. -/
  | contains
  /-- `x[k]`. -/
  | getItem
  /-- `x[k] = v`. -/
  | setItem
  /-- `del x[k]`. -/
  | delItem
  /-- `x(...)`. -/
  | call
  /-- `with x`. -/
  | with
  /-- `async with x`. -/
  | asyncWith
  /-- `await x`. -/
  | await
  /-- `hash(x)`. -/
  | hash
  /-- `x` as a dict key or a set element. -/
  | hashKey
  /-- `x` compared for equality as an element: `x in lst`, `lst.index(x)`, `lst.count(x)`,
      `lst.remove(x)`, and `y in lst` where `x` is an element of `lst`. `nodeOperations` gives it
      only to `x` in `x in [...]` and `x in (...)`, with a list or tuple display; the
      analysis-based rule `model-special-methods` covers the other forms. -/
  | eqElement
  /-- `x` ordered as an element by `sorted`, `list.sort` and `min`, on either side of `<`: `1 < x`
      calls `x.__gt__`. `nodeOperations` never gives it, so the analysis-based rule
      `model-special-methods` covers it. -/
  | ltElement
  /-- `x` ordered as an element by `max`, on either side of `>`. `nodeOperations` never gives it,
      so the analysis-based rule `model-special-methods` covers it. -/
  | gtElement
  /-- `x` summed as an element by `sum`. `nodeOperations` never gives it, so the analysis-based
      rule `model-special-methods` covers it. -/
  | sumElement
  /-- `list(x)`, `tuple(x)`, `[*x]`, `(*x,)`, `f(*x)`, `sorted(x)` and `lst.extend(x)`, which
      ask `x` for its length after `__iter__`. -/
  | toList
  /-- `s % x` for a `str` or `bytes` `s`, whose methods depend on the format. -/
  | formatPercent
  /-- `str(x, encoding)`, `bytes(x, encoding)` and `int(x, base)`, which decode or parse `x`
      instead of calling a special method of it. -/
  | decode
  /-- `str(x)`, `print(x)`, `f"{x!s}"`. -/
  | str
  /-- `repr(x)`, `ascii(x)`, `f"{x!r}"`. -/
  | repr
  /-- `format(x, spec)`, `f"{x}"`. -/
  | format
  /-- `int(x)`. -/
  | int
  /-- `float(x)`. -/
  | float
  /-- `complex(x)`. -/
  | complex
  /-- `operator.index(x)`, `x` as an index or a slice bound. `nodeOperations` never gives it, so
      the analysis-based rule `model-special-methods` covers it. -/
  | index
  /-- `bytes(x)`. -/
  | bytes
  /-- `abs(x)`. -/
  | abs
  /-- `round(x)`. -/
  | round
  /-- `math.floor(x)`. `nodeOperations` never gives it, so the analysis-based rule
      `model-special-methods` covers it. -/
  | floor
  /-- `math.ceil(x)`. `nodeOperations` never gives it, so the analysis-based rule
      `model-special-methods` covers it. -/
  | ceil
  /-- `math.trunc(x)`. `nodeOperations` never gives it, so the analysis-based rule
      `model-special-methods` covers it. -/
  | trunc
  /-- `-x`. -/
  | neg
  /-- `+x`. -/
  | pos
  /-- `~x`. -/
  | invert
  /-- `reversed(x)`. -/
  | reversed
  /-- `x op y` (`.left`) or `y op x` (`.right`). -/
  | binary (op : BinOp) (side : Side)
  /-- `x op= y`. `nodeOperations` never gives it, so the analysis-based rule
      `model-special-methods` covers it. For `y op= x`, `x` needs `binary op .right`, except
      where `y`'s in-place method reads `x` otherwise: a dict's `d |= x` reads `x.keys` and
      `x.__getitem__`, or iterates `x`, and never calls `x.__ror__`. So `nodeOperations` gives `x`
      in `y |= x` the operations `iter` and `getItem` too, since `y` may be a dict. -/
  | inplace (op : BinOp)
  /-- `x op y` (`.left`) or `y op x` (`.right`). -/
  | compare (op : CmpOp) (side : Side)
  /-- `x.f = v`. -/
  | setAttr
  /-- `del x.f`. -/
  | delAttr
  /-- `x` as a class attribute of a program class: stored in its body, or set with `P.a = x`
      or `setattr(P, "a", x)`. CPython then treats `x` as a descriptor. -/
  | classAttribute
  /-- `callable(x)`, which tests whether the type has `__call__`, without calling it. -/
  | callable
  /-- `isinstance(x, A)`, or `issubclass(C, A)` for a model class `C`, for an abstract class `A`
      of `collections.abc` whose `__subclasshook__` tests which methods the type has, such as
      `Iterable`; `typing`'s aliases, such as `typing.Iterable`, give the same tests. Every other
      abstract class is not in this type, so its tests are not admitted: `os.PathLike` and the
      abstract context managers of `contextlib`, which have a hook too, and the classes without
      one, such as `Sequence` or `Mapping`, which answer from a registry that the library's code
      may fill. `nodeOperations` never gives it, so the analysis-based rule `model-special-methods`
      covers it. -/
  | isAbc (a : HookAbc)
deriving Inhabited, DecidableEq, Repr

/-- Every operation. -/
@[expose] def Operation.all : List Operation :=
  [.truth, .len, .iter, .next, .asyncIter, .contains, .getItem, .setItem, .delItem, .call, .with,
    .asyncWith, .await, .hash, .hashKey, .eqElement, .ltElement, .gtElement, .sumElement, .toList,
    .formatPercent, .decode, .str, .repr, .format, .int, .float, .complex, .index, .bytes, .abs, .round,
    .floor, .ceil, .trunc, .neg, .pos, .invert, .reversed, .setAttr, .delAttr, .classAttribute,
    .callable] ++
  HookAbc.all.map .isAbc ++
  BinOp.all.flatMap (fun o => [.binary o .left, .binary o .right, .inplace o]) ++
  CmpOp.all.flatMap (fun o => [.compare o .left, .compare o .right])

/-- Whether the admission pass checks `op` on a fresh instance of a model class: whether
`nodeOperations` gives it to an operand. -/
def Operation.checkedByPass : Operation → Bool
  | .ltElement | .gtElement | .sumElement | .index | .floor | .ceil | .trunc | .inplace _
  | .isAbc _ => false
  | _ => true

/-- The special methods of `op`, in CPython 3.12's lookup order, and whether CPython uses every
one of them rather than the first one that the type defines. An operation without methods is
never admitted. -/
def Operation.methods : Operation → Array String × Bool
  | .truth => (#["__bool__", "__len__"], false)
  | .len => (#["__len__"], false)
  | .iter => (#["__iter__", "__getitem__"], false)
  | .next => (#["__next__"], false)
  | .asyncIter => (#["__aiter__", "__anext__"], true)
  | .contains => (#["__contains__", "__iter__", "__getitem__"], false)
  | .getItem => (#["__getitem__"], false)
  | .setItem => (#["__setitem__"], false)
  | .delItem => (#["__delitem__"], false)
  | .call => (#["__call__"], false)
  | .with => (#["__enter__", "__exit__"], true)
  | .asyncWith => (#["__aenter__", "__aexit__"], true)
  | .await => (#["__await__"], false)
  | .hash => (#["__hash__"], false)
  | .hashKey => (#["__hash__", "__eq__"], true)
  | .eqElement => (#["__eq__"], false)
  | .ltElement => (#["__lt__", "__gt__"], true)
  | .gtElement => (#["__gt__", "__lt__"], true)
  | .sumElement => (#["__radd__", "__add__"], true)
  | .toList => (#["__iter__", "__len__"], true)
  | .formatPercent | .decode => (#[], false)
  | .str => (#["__str__"], false)
  | .repr => (#["__repr__"], false)
  | .format => (#["__format__"], false)
  | .int => (#["__int__", "__index__", "__trunc__"], false)
  | .float => (#["__float__", "__index__"], false)
  | .complex => (#["__complex__", "__float__", "__index__"], false)
  | .index => (#["__index__"], false)
  | .bytes => (#["__bytes__"], false)
  | .abs => (#["__abs__"], false)
  | .round => (#["__round__"], false)
  | .floor => (#["__floor__"], false)
  | .ceil => (#["__ceil__"], false)
  | .trunc => (#["__trunc__"], false)
  | .neg => (#["__neg__"], false)
  | .pos => (#["__pos__"], false)
  | .invert => (#["__invert__"], false)
  | .reversed => (#["__reversed__"], false)
  | .binary o .left => (#[s!"__{o.name}__"], false)
  | .binary o .right => (#[s!"__r{o.name}__"], false)
  | .inplace .divmod => (#[], false)
  | .inplace o => (#[s!"__i{o.name}__", s!"__{o.name}__"], false)
  | .compare o .left => (#[s!"__{o.name}__"], false)
  | .compare o .right => (#[s!"__{o.reflected.name}__"], false)
  | .setAttr => (#["__setattr__"], false)
  | .delAttr => (#["__delattr__"], false)
  | .classAttribute => (#["__set_name__", "__get__", "__set__", "__delete__"], true)
  | .callable => (#["__call__"], true)
  | .isAbc a => (a.methods, true)

/-- The operation as a program writes it, for messages. -/
def Operation.text : Operation → String
  | .truth => "bool(x)" | .len => "len(x)" | .iter => "iter(x)" | .next => "next(x)"
  | .asyncIter => "async for _ in x" | .contains => "y in x" | .getItem => "x[k]"
  | .setItem => "x[k] = v" | .delItem => "del x[k]" | .call => "x(...)" | .with => "with x"
  | .asyncWith => "async with x" | .await => "await x" | .hash => "hash(x)"
  | .hashKey => "x as a dict key or a set element" | .eqElement => "x in lst"
  | .ltElement => "sorted with x" | .gtElement => "max with x" | .sumElement => "sum with x"
  | .toList => "list(x)" | .formatPercent => "s % x" | .decode => "str(x, encoding)"
  | .str => "str(x)" | .repr => "repr(x)"
  | .format => "format(x)" | .int => "int(x)" | .float => "float(x)" | .complex => "complex(x)"
  | .index => "operator.index(x)" | .bytes => "bytes(x)" | .abs => "abs(x)"
  | .round => "round(x)" | .floor => "math.floor(x)" | .ceil => "math.ceil(x)"
  | .trunc => "math.trunc(x)" | .neg => "-x" | .pos => "+x" | .invert => "~x"
  | .reversed => "reversed(x)"
  | .binary .divmod .left => "divmod(x, y)" | .binary .divmod .right => "divmod(y, x)"
  | .binary o .left => s!"x {o.symbol} y" | .binary o .right => s!"y {o.symbol} x"
  | .inplace o => s!"x {o.symbol}= y"
  | .compare o .left => s!"x {o.symbol} y" | .compare o .right => s!"y {o.symbol} x"
  | .setAttr => "x.f = v" | .delAttr => "del x.f" | .classAttribute => "x in a class body"
  | .callable => "callable(x)" | .isAbc a => s!"isinstance(x, collections.abc.{a.name})"

/-- Whether the program may apply `op` to an instance whose type has the MRO `mro`:
a model class defines the special method that CPython looks up first, or every one
of them where CPython uses them all, before any standard-library class of the MRO. A model class
that defines `__eq__` and not `__hash__` has `__hash__ = None`, so `hash` is not admitted. -/
def AdmissionInfo.admitsOperation (a : AdmissionInfo) (mro : Array ClassNode) (op : Operation) :
    Bool :=
  let (methods, all) := op.methods
  let needed := if all then methods.toList else methods.toList.take 1
  !needed.isEmpty && needed.all fun m => (a.lookup mro m).isDefined

end -- public section

end StrataPython.Admission.Model
