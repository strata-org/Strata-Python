/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Builtins.Classes
public import StrataPython.Dyn.Sem.Proto.Iter
public import StrataPython.Dyn.Sem.Proto.Values
public import StrataPython.Dyn.Sem.Contracts.Regex

set_option autoImplicit false

/-!
# The contract operations, over the record of primitives

Generic over the record of primitives, as the other combinators of `Sem/Proto/` are.  Each follows
its operation's docstring in `StrataPython/Dyn/Env.lean`:

* the arguments of a call: `argOf`, `extraKwargs`, `bindsTo`;
* the tests: `stdClass`, `typeIsSubclass`, `reSearch`, `strIsOneOf`, `intIsOneOf`,
  `isImmutableScalar`, `dictKeysWithin`; `isInstance` and `len` are the combinators of `isinstance`
  and `len`;
* the quantifiers: `quantIn` (`allIn`, `anyIn`) and `quantItems` (`allItems`, `anyItems`), which
  run the operation's region once per member.

A key or a value counts as a `str` here only if it is exactly a `str`, which the model keeps as an
immediate; an instance of a subclass of `str` is an object, and never counts, except for the subject
of `reSearch`, as its docstring says. So, apart from the quantifiers' bodies, only `isInstance` and
`len` run user code, as `isinstance` and `len` do. An operand that is unassigned (`undef`) is no
`str`, `int`, tuple or dict, so the operations whose docstrings are total in their operand's kind
treat it as one of the other kinds, and the operations that would raise stop with a gap on it, since
CPython has no unassigned values.
-/

namespace StrataPython.Dyn.Sem.Contracts

open StrataPython.Dyn.Sem

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- The characters of `v` if it is exactly a `str`. -/
def exactStr? [PyPure m V] (v : V) : m (Option String) := do
  match ← PyPure.immViewAll v with
  | some (.str s) => pure (some s.s)
  | _ => pure none

/-- The elements of `v` if it is exactly a tuple. -/
def exactTuple? [PyPure m V] (v : V) : m (Option (Array V)) := do
  match ← PyPure.immViewAll v with
  | some (.tuple xs) => pure (some xs)
  | _ => pure none

/-- Whether `v` is exactly a dict: an object whose class is `dict`. -/
def isExactDict [PyReads m V] (v : V) : m Bool := do
  if (← PyPure.immViewAll v).isSome || (← PyPure.isUndef v) then return false
  return (← Proto.builtinClass? v) matches some .dict

/-- The keys of the dict `d` that are exactly `str`s, with each entry's position and value, and
whether every key is exactly a `str`; `none` if `d` is not exactly a dict.  The record's fold
takes the keys that it knows to be exactly `str`s with a loop (`strEntries_eq` at the rule
monad). -/
def strEntries? [PyReads m V] (d : V) : m (Option (Array (Option String × V))) := do
  unless ← isExactDict d do return none
  let es ← PyReads.dictEntries d
  return some (← List.toArray <$> PyPure.segMapList
    (fun e => (PyPure.keyStrFast m e).map fun s => (some s.s, e.2.1))
    (fun (k, v, _) => return (← exactStr? k, v)) es.toList)

/-- `py.argOf args kwargs pos name default`: `args[pos]` if `args` is exactly a tuple and `pos` is
in range, else the value of the key of `kwargs` that is exactly the `str` `name`, if `kwargs` is
exactly a dict, else `default`.  A dict holds at most one key equal to `name`. -/
def argOf [PyReads m V] (args kwargs : V) (pos : Int) (name : String) (default : V) : m V := do
  if let some xs ← exactTuple? args then
    if 0 ≤ pos then
      if h : pos.toNat < xs.size then return xs[pos.toNat]
  if let some es ← strEntries? kwargs then
    if let some (_, v) := es.find? (·.1 == some name) then return v
  return default

/-- `py.extraKwargs kwargs names`: a new dict of the entries of `kwargs`, in order, but those whose
key is exactly a `str` among `names`; an empty dict if `kwargs` is not exactly a dict.  The new
dict keeps each entry's stored hash, so no hash or comparison runs. -/
def extraKwargs [PyReads m V] (kwargs : V) (names : Array String) : m V := do
  let some es ← strEntries? kwargs | PyPure.allocDict
  let drop := es.map fun (k, _) => match k with
    | some s => names.contains s
    | none => false
  PyReads.allocDictFrom kwargs fun i => !(drop[i]?.getD false)

/-- `py.bindsTo args kwargs nPos varKw names`: whether binding `args` and `kwargs` to the
parameters `names` raises none of the `TypeError`s that the docstring lists. -/
def bindsTo [PyReads m V] (args kwargs : V) (nPos : Int) (varKw : Bool) (names : Array String) :
    m Bool := do
  let some xs ← exactTuple? args | return false
  let some es ← strEntries? kwargs | return false
  let some keys := es.mapM (·.1) | return false
  if nPos < 0 || nPos.toNat > names.size || xs.size > nPos.toNat then return false
  let positional := names.extract 0 xs.size
  if keys.any positional.contains then return false
  if !varKw && !keys.all names.contains then return false
  return true

/-- `py.stdClass module name`: the class that the module `module` of CPython 3.12's standard
library defines as `name`.  Only `builtins` is modelled; a name of `builtins` that isn't a type is
not well defined.  Either stops with a gap. -/
def stdClass [PyPure m V] (module name : String) : m V := do
  unless module == "builtins" do
    PyPure.gap s!"py.stdClass: the module {module} is not modelled"
  match Builtin.ofName? name with
  | some b =>
    if Builtin.dictNames.contains name && b.info.kind == .type then
      return PyPure.imm (m := m) (.builtin b)
    PyPure.gap s!"py.stdClass: builtins.{name} is not a class"
  | none => PyPure.gap s!"py.stdClass: builtins.{name} is not a class"

/-- Whether the class `c`'s metaclass is `abc.ABCMeta` or a subclass of it: then a registration or
a `__subclasshook__` of the standard library could count. -/
def hasABCMeta [PyReads m V] (c : V) : m Bool := do
  let some mro ← Proto.mroOf (← PyReads.classOf c) | return false
  for t in mro do
    if let some cd ← Proto.classData? t then
      if cd.module == "abc" && cd.qualname == "ABCMeta" then return true
  return false

/-- `py.typeIsSubclass v cls`: whether `type(v)`, by its stored MRO, is `cls` or a subclass of it,
or of one class of the tuple `cls`.  `cls` must be a class or a flat tuple of classes, else
`TypeError`; every element is checked first.  An instance of a subclass of `tuple` stops with a
gap, and so does an undefined operand or element. -/
def typeIsSubclass [PyReads m V] (v cls : V) : m Bool := do
  if (← PyPure.isUndef v) || (← PyPure.isUndef cls) then
    PyPure.gap "py.typeIsSubclass: an operand is undefined"
  let cs ← match ← PyPure.immViewAll cls with
    | some (.tuple cs) => pure cs
    | _ =>
      if (← Proto.builtinBase? cls) matches some .tuple then
        PyPure.gap "py.typeIsSubclass: an instance of a subclass of tuple is not modelled"
      pure #[cls]
  for c in cs do
    if ← PyPure.isUndef c then PyPure.gap "py.typeIsSubclass: an operand is undefined"
  for c in cs do
    unless ← Proto.isType c do
      Proto.raiseBuiltin "TypeError" "typeIsSubclass() arg 2 must be a class or a tuple of classes"
  for c in cs do
    if ← hasABCMeta c then
      PyPure.gap "py.typeIsSubclass: a class whose metaclass is abc.ABCMeta is not modelled"
  let some mro ← Proto.mroOf (← PyReads.classOf v) |
    PyPure.modelInvariant "py.typeIsSubclass: the type of a value has no MRO"
  for c in cs do
    for t in mro do
      match ← PyPure.identical t c with
      | .yes => return true
      | .no => pure ()
      | .unknown => PyPure.gap "py.typeIsSubclass: the identity of two classes is unknown"
  return false

/-- `py.isInstance v cls`: `isinstance(v, cls)`. -/
def isInstance [PyCalls m V] (v cls : V) : m Bool := do
  if (← PyPure.isUndef v) || (← PyPure.isUndef cls) then
    PyPure.gap "py.isInstance: an operand is undefined"
  Builtins.isinstanceN Proto.dispatchDepth v cls

/-- `py.len v`: `len(v)`, as a Python `int`. -/
def len [PyCalls m V] (v : V) : m V := do
  if ← PyPure.isUndef v then PyPure.gap "py.len: an operand is undefined"
  return PyPure.imm (m := m) (.int (← Proto.pyLen v))

/-- The first class along the MRO of `type(s)` whose own namespace defines `name`, if any. -/
def ownerAlongMro? [PyReads m V] (s : V) (name : String) : m (Option V) := do
  let some mro ← Proto.mroOf (← PyReads.classOf s) |
    PyPure.modelInvariant "py.reSearch: the type of a value has no MRO"
  let k := PyPure.imm (m := m) (.str (.ofString name))
  for c in mro do
    if (← Proto.lookupOwnK c name k).isSome then return some c
  return none

/-- `py.reSearch pattern s`: whether `re.search(pattern, s)` finds a match. A pattern outside the
subset that `Regex.parse` reads, an invalid one included, stops with a gap before `s` is looked at,
as CPython compiles the pattern first; so does an undefined `s`. A `str`, or an instance of a
subclass of `str`, is searched. Otherwise the first class along the MRO of `type(s)` that defines
`__buffer__` decides: `bytes` raises `TypeError`, unless a class of the MRO defines
`__release_buffer__`: CPython runs it first, so the rule stops with a gap; any other class stops
with a gap, since CPython calls its `__buffer__`; and if no class defines it, the `TypeError` names
the type. -/
def reSearch [PyReads m V] (pattern : String) (s : V) : m Bool := do
  let some r := Regex.parse pattern |
    PyPure.gap "py.reSearch: a pattern outside the modelled subset of re"
  if ← PyPure.isUndef s then PyPure.gap "py.reSearch: an operand is undefined"
  let str? ← match ← PyPure.immViewAll s with
    | some (.str t) => pure (some t)
    | some _ => pure none
    | none => PyReads.strView s
  if let some t := str? then return Regex.search Regex.pyClasses r t.chars.get
  match ← ownerAlongMro? s "__buffer__" with
  | none =>
    Proto.raiseBuiltin "TypeError"
      s!"expected string or bytes-like object, got '{← Proto.typeName s}'"
  | some c =>
    if (← PyPure.immView c) matches some (.builtin .bytes) then
      -- `bytes` and `object` define no `__release_buffer__`, so an owner is a program's class.
      if (← ownerAlongMro? s "__release_buffer__").isSome then
        PyPure.gap "py.reSearch: a subject whose class defines __release_buffer__ is not modelled"
      Proto.raiseBuiltin "TypeError" "cannot use a string pattern on a bytes-like object"
    PyPure.gap "py.reSearch: a subject whose class defines __buffer__ is not modelled"

/-- `py.strIsOneOf v lits`: whether `v` is exactly a `str` with the characters of one of `lits`. -/
def strIsOneOf [PyPure m V] (v : V) (lits : Array String) : m Bool := do
  match ← exactStr? v with
  | some s => return lits.contains s
  | none => return false

/-- `py.intIsOneOf v lits`: whether `v` is exactly an `int`, not a `bool`, whose value is one of
`lits`.  An `int` whose value depends on the hash seed stops with a gap. -/
def intIsOneOf [PyPure m V] (v : V) (lits : Array Int) : m Bool := do
  match ← PyPure.immViewAll v with
  | some (.int i) => return lits.contains i
  | some (.symHash _) => PyPure.gap "py.intIsOneOf: an int whose value depends on the hash seed"
  | _ => return false

/-- `py.isImmutableScalar v`: whether the type of `v` is exactly `int`, `float`, `complex`, `bool`,
`str`, `bytes` or `NoneType`.  The model has no `complex` value. -/
def isImmutableScalar [PyPure m V] (v : V) : m Bool := do
  match ← PyPure.immViewAll v with
  | some (.int _) | some (.symHash _) | some (.float _) | some (.bool _) | some (.str _)
  | some (.bytes _) | some .none => return true
  | _ => return false

/-- `py.dictKeysWithin d keys`: whether `d` is exactly a dict whose keys are all exactly `str`s
among `keys`. -/
def dictKeysWithin [PyReads m V] (d : V) (keys : Array String) : m Bool := do
  let some es ← strEntries? d | return false
  return es.all fun (k, _) => match k with
    | some s => keys.contains s
    | none => false

/-- The members of the container `c` for the quantifier `op`, read from its own storage: the
elements of a `list` or `tuple`, the members of a `set` or `frozenset` in CPython's order, or the
keys of a `dict`, instances of their subclasses included; `none` for any other value.  A set whose
order the model doesn't know stops with a gap, and so does an undefined `c`. -/
def members? [PyReads m V] (op : String) (c : V) : m (Option (Array V)) := do
  if ← PyPure.isUndef c then PyPure.gap s!"{op}: an operand is undefined"
  match ← PyPure.immViewAll c with
  | some (.tuple xs) => return some xs
  | some _ => return none
  | none =>
    match ← Proto.builtinBase? c with
    | some .tuple => match ← PyReads.tupleView c with
      | some xs => return some xs
      | none => PyPure.modelInvariant s!"{op}: a tuple without its elements"
    | some .list => match ← PyReads.listView c with
      | some (xs, _) => return some xs
      | none => PyPure.modelInvariant s!"{op}: a list without its elements"
    | some .set | some .frozenset => match ← PyReads.setView c with
      | some vw =>
        -- A set of at most one member has one order.
        let ms? := if vw.unordered.size ≤ 1 then some vw.unordered else vw.inOrder?
        match ms? with
        | some ms => return some (ms.map (·.1))
        | none => PyPure.gap s!"{op}: a set whose order the model doesn't know"
      | none => PyPure.modelInvariant s!"{op}: a set without its members"
    | some .dict => return some ((← PyReads.dictEntries c).map (·.1))
    | _ => return none

/-- The result of the quantifier `op`'s body on `args`: its `base.Bool`; its `error` is raised. -/
def bodyBool [PyPure m V] (op : String) (args : Array V) : m Bool := do
  match ← PyPure.immView (← PyPure.region 0 args) with
  | some (.bool b) => return b
  | _ => PyPure.modelInvariant s!"{op}: a body that gives no base.Bool"

/-- Run the body of `op` on each of `argss` in order, and combine the results with `all` or, if
`any`, with `any`.  It doesn't stop at a decisive result, since a later body's error wins over
it; it stops at the first error, which it raises. -/
def quantify [PyPure m V] (op : String) (any : Bool) (argss : Array (Array V)) : m Bool := do
  let mut r := !any
  for args in argss do
    let b ← bodyBool op args
    r := if any then r || b else r && b
  return r

/-- `py.allIn c` (`any` false) and `py.anyIn c` (`any` true). -/
def quantIn [PyReads m V] (any : Bool) (c : V) : m Bool := do
  let op := if any then "anyIn" else "allIn"
  let some xs ← members? s!"py.{op}" c |
    Proto.raiseBuiltin "TypeError" s!"{op}() argument must be a list, tuple, set, frozenset or \
      dict, not '{← Proto.typeName c}'"
  quantify s!"py.{op}" any (xs.map fun x => #[x])

/-- `py.allItems d` (`any` false) and `py.anyItems d` (`any` true): over the entries of the dict
`d`, an instance of a subclass included. -/
def quantItems [PyReads m V] (any : Bool) (d : V) : m Bool := do
  let op := if any then "anyItems" else "allItems"
  if ← PyPure.isUndef d then PyPure.gap s!"py.{op}: an operand is undefined"
  let isDict := (← PyPure.immViewAll d).isNone && (← Proto.builtinBase? d) matches some .dict
  unless isDict do
    Proto.raiseBuiltin "TypeError" s!"{op}() argument must be a dict, not '{← Proto.typeName d}'"
  quantify s!"py.{op}" any ((← PyReads.dictEntries d).map fun (k, v, _) => #[k, v])

end

end

end StrataPython.Dyn.Sem.Contracts
