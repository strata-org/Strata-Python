/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Lists
public import StrataPython.Admission.Inventory
public import StrataPython.Admission.PyLateV0.Rules.Builtins

/-! # The admission pass's list of builtins

The list holds every builtin name, method and data attribute that the pass admits, one kind per
key: the functions, the callable classes, the classes that are admitted only as types, the methods
and the data attributes, each keyed by `(owner, name)` at the class that owns it in CPython 3.12's
MRO. Each entry cites its source (`Source`): one of PyLate v0's tables, a PySpec model with the
pass's allow-list of its members, or a row of docs/PyHardInputRestrictions.md.
`StrataPythonTest/Admission/BuiltinsTest.lean` ties each entry whose source is one of PyLate v0's
tables to that table. A gate of the release build checks the signatures of every callable entry
that `builtinRuleSet` doesn't give against CPython 3.12: the builtins of the restrictions' rows,
the exception classes' constructors, the exception methods, and the callables of `sys` and
`json` (`StrataPython/Admission/PyLateV0/harness/gates/admission_signatures.py`).

The member rules (`Admission/Members.lean`) query the list; `admittedBuiltins` are the names of
its functions and classes, and `admittedModules` the modules that it admits without a model.
-/

namespace StrataPython.Admission

public section

/-- Where an entry of the list comes from: one of PyLate v0's tables, a PySpec model with the
pass's allow-list of its members, or a row of docs/PyHardInputRestrictions.md. -/
inductive Source where
  /-- A rule of `builtinRuleSet` (`StrataPython/Admission/PyLateV0/Rules/Builtins.lean`). -/
  | builtinRuleSet
  /-- `builtinExceptionRule` (`StrataPython/Admission/PyLateV0/Transfers/Calls.lean`). -/
  | builtinExceptionRule
  /-- `builtinProperty` (`StrataPython/Admission/PyLateV0/Tables/BuiltinOutcomes.lean`). -/
  | builtinProperty
  /-- `exceptionAttrsOf` (`StrataPython/Admission/PyLateV0/Tables/MethodInventory.lean`), which
  PyLate v0's attribute read gives as any value (`Transfers/Objects.lean`). -/
  | exceptionAttrsOf
  /-- `reservedNames` (`StrataPython/Admission/PyLateV0/Syntax/Check.lean`). -/
  | reservedNames
  /-- `typingWhitelist` (`StrataPython/Admission/PyLateV0/Syntax/Check.lean`). -/
  | typingWhitelist
  /-- The import `from dataclasses import dataclass` that PyLate v0's reader admits
  (`StrataPython/Admission/PyLateV0/Syntax/Check.lean`). -/
  | dataclassImport
  /-- A PySpec model of the module, with the pass's allow-list of its members. -/
  | model (module : String)
  /-- A row of docs/PyHardInputRestrictions.md, by its ID. -/
  | restriction (row : String)
  deriving Repr, BEq, Inhabited

/-- How a call may pass a parameter. -/
inductive ParamKind where
  | positionalOnly
  | positionalOrKeyword
  | keywordOnly
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A parameter of a signature. -/
structure Param where
  name : String
  kind : ParamKind
  required : Bool := true
  deriving Repr, BEq, Inhabited

/-- The parameters that a call binds, as CPython binds them: the named parameters in order, and
whether `*args` and `**kwargs` take the rest. -/
structure CallSignature where
  params : List Param := []
  varPos : Bool := false
  varKw : Bool := false
  deriving Repr, BEq, Inhabited

/-- A positional-only parameter. -/
def po (n : String) : Param := { name := n, kind := .positionalOnly }
/-- An optional positional-only parameter. -/
def poOpt (n : String) : Param := { name := n, kind := .positionalOnly, required := false }
/-- A parameter that a call may pass by position or by keyword. -/
def pk (n : String) : Param := { name := n, kind := .positionalOrKeyword }
/-- An optional parameter that a call may pass by position or by keyword. -/
def pkOpt (n : String) : Param := { name := n, kind := .positionalOrKeyword, required := false }
/-- A keyword-only parameter. -/
def ko (n : String) : Param := { name := n, kind := .keywordOnly }
/-- An optional keyword-only parameter. -/
def koOpt (n : String) : Param := { name := n, kind := .keywordOnly, required := false }

/-- The signature with parameters `ps`. -/
def sig (ps : List Param) (varPos := false) (varKw := false) : CallSignature :=
  { params := ps, varPos, varKw }

/-- Whether a call binds `s` whatever its starred arguments hold, as CPython 3.12 binds it:
`pos` is the number of its plain positional arguments before its first starred one, `starred`
whether it has a starred positional argument, and `kws` its keywords' names, `none` for a `**`,
which may hold any name. A starred argument may fill any number of the positional parameters
after the plain ones, so with one the signature must take `*args`, and none of those parameters
may be required or named by a keyword. A name that two keywords give is a TypeError. -/
@[expose] def CallSignature.binds (s : CallSignature) (pos : Nat) (starred : Bool)
    (kws : List (Option String)) : Bool :=
  let positional := s.params.filter (·.kind != .keywordOnly)
  let filled := positional.take pos
  let rest := positional.drop pos
  let names := kws.filterMap id
  let byKeyword (p : Param) : Bool := p.kind != .positionalOnly && names.contains p.name
  kws.all (·.isSome) && names.eraseDups.length == names.length &&
    (pos ≤ positional.length || s.varPos) &&
    (!starred || (s.varPos && rest.all (!·.required))) &&
    names.all (fun k => match s.params.find? (·.name == k) with
      -- A keyword that names a positional-only parameter goes to `**kwargs`, if there is one.
      | some p =>
        if p.kind == .positionalOnly then s.varKw
        else !(filled.any (·.name == k)) && !(starred && rest.any (·.name == k))
      | none => s.varKw) &&
    s.params.all fun p =>
      !p.required || filled.any (·.name == p.name) || byKeyword p

/-- How a method takes its receiver. -/
inductive MethodKind where
  /-- An instance method: a call through the class passes the receiver first. -/
  | inst
  /-- A class method, e.g. `dict.fromkeys`: no call passes a receiver. -/
  | classMethod
  /-- A static method, e.g. `str.maketrans`. -/
  | staticMethod
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A builtin function or class that a program may call. -/
structure Callable where
  name : String
  /-- The forms of a call that the list admits: a call must bind one of them. -/
  signatures : List CallSignature
  /-- Whether the admitted forms are only some of CPython's, e.g. `iter(iterable)` but not
  `iter(callable, sentinel)`. A read of such a builtin other than as a callee is rejected: a call
  through another name may use a form that the list doesn't admit. -/
  narrower : Bool := false
  /-- The types of the values that a call gives, by their keys in `cpythonInventory`. An element
  or an argument that the call hands back, e.g. `next(it)`'s, adds none: its type is already one
  of the program's. -/
  results : List String
  source : Source
  deriving Repr, Inhabited

/-- A builtin method, at the class that owns it in CPython 3.12's MRO. -/
structure Method where
  owner : String
  name : String
  kind : MethodKind := .inst
  signature : CallSignature
  /-- As `Callable.results`. -/
  results : List String
  source : Source
  deriving Repr, Inhabited

/-- A builtin data attribute, at the class that owns it in CPython 3.12's MRO, with the types of
its values, as `Callable.results`. -/
structure DataAttr where
  owner : String
  name : String
  results : List String
  source : Source
  deriving Repr, Inhabited

/-! ## Functions and classes -/

/-- The iterators that `iter` gives for the builtin values, by their keys in
`cpythonInventory`. -/
def builtinIterators : List String :=
  ["list_iterator", "tuple_iterator", "str_ascii_iterator", "str_iterator", "set_iterator",
   "dict_keyiterator", "dict_valueiterator", "dict_itemiterator", "range_iterator",
   "longrange_iterator", "bytes_iterator"]

/-- PyLate v0's signature `s`, as the list writes it. -/
def ofPyLate (s : PyLateV0.RuleDriven.Signature) : CallSignature :=
  { params := s.parameters.map fun p =>
      { name := p.name, required := p.required
        kind := match p.kind with
          | .positionalOnly => .positionalOnly
          | .positionalOrKeyword => .positionalOrKeyword
          | .keywordOnly => .keywordOnly }
    varPos := s.varPos, varKw := s.varKw }

/-- The key of PyLate v0's rule for a method that the list keys at CPython's owner `owner`, e.g.
`gen.throw` for `generator.throw`, or for a function or class `name` itself. -/
def pyLateKey (owner name : String) : String :=
  if owner.isEmpty then name else s!"{if owner == "generator" then "gen" else owner}.{name}"

/-- The signature of PyLate v0's rule `key` of `builtinRuleSet`, which is the single source of the
signatures of the list's entries from `builtinRuleSet`. `BuiltinsTest` checks that every such
entry has its rule. -/
def pyLateSignature? (key : String) : Option CallSignature :=
  (PyLateV0.RuleDriven.builtinRuleSet.rules.find? (·.key.render == key)).map
    (ofPyLate ·.callable.signature)

/-- A function or class that PyLate v0 models by a rule of `builtinRuleSet`, with that rule's
signature. Without a rule, it admits no call. -/
private def pyLateCallable (n : String) (results : List String) (narrower := false) : Callable :=
  { name := n, signatures := (pyLateSignature? n).toList, results, narrower,
    source := .builtinRuleSet }

/-- A function or class that a row of docs/PyHardInputRestrictions.md admits. -/
private def rowCallable (row n : String) (ss : List CallSignature) (results : List String)
    (narrower := false) : Callable :=
  { name := n, signatures := ss, results, narrower, source := .restriction row }

/-- The builtin functions that the pass admits, with their signatures: PyLate v0's, and for those
of docs/PyHardInputRestrictions.md, CPython 3.12's, or the forms of it that the list admits
(`admission_signatures.py`). -/
def admittedFunctions : List Callable := [
  pyLateCallable "len" ["int"],
  pyLateCallable "print" ["NoneType"],
  pyLateCallable "isinstance" ["bool"],
  -- A program class's `__iter__` may give any of the program's values.
  pyLateCallable "iter" (builtinIterators ++ ["generator"]) (narrower := true),
  pyLateCallable "next" [],
  rowCallable "CMPR-4" "sum" [sig [po "iterable", pkOpt "start"]] ["int"],
  rowCallable "CMPR-4" "min" [sig [po "iterable", koOpt "key"],
    sig [po "arg1", po "arg2", koOpt "key"] (varPos := true)] [] (narrower := true),
  rowCallable "CMPR-4" "max" [sig [po "iterable", koOpt "key"],
    sig [po "arg1", po "arg2", koOpt "key"] (varPos := true)] [] (narrower := true),
  rowCallable "CMPR-4" "sorted" [sig [po "iterable", koOpt "key", koOpt "reverse"]] ["list"],
  rowCallable "CMPR-4" "any" [sig [po "iterable"]] ["bool"],
  rowCallable "CMPR-4" "all" [sig [po "iterable"]] ["bool"],
  rowCallable "REFL-1" "getattr" [sig [po "object", po "name", poOpt "default"]] [],
  rowCallable "REFL-1" "hasattr" [sig [po "obj", po "name"]] ["bool"],
  rowCallable "REFL-1" "setattr" [sig [po "obj", po "name", po "value"]] ["NoneType"],
  rowCallable "EQHS-2" "id" [sig [po "obj"]] ["int"]
]

/-- The signature of the constructor of a builtin exception class, as PyLate v0's
`builtinExceptionRule` gives it: most take any positional arguments and no keywords,
`UnicodeDecodeError` and `UnicodeEncodeError` exactly five, `AttributeError` the keywords `name`
and `obj`, and `NameError` and `UnboundLocalError` `name`. -/
def exceptionSignature (e : String) : CallSignature :=
  if e == "UnicodeDecodeError" || e == "UnicodeEncodeError" then
    sig (["encoding", "object", "start", "end", "reason"].map po)
  else if e == "AttributeError" then sig [koOpt "name", koOpt "obj"] (varPos := true)
  else if e == "NameError" || e == "UnboundLocalError" then sig [koOpt "name"] (varPos := true)
  else sig [] (varPos := true)

/-- The builtin classes that the pass admits as callees and as values, with the signatures of
their calls: PyLate v0's collections, `range` and `str`, its exception classes
(`builtinExceptions`) but `UnicodeError`, and those of docs/PyHardInputRestrictions.md but `map`
and `filter`. The Python semantics has no body for a call of these three yet. `reversed` gives the
result of its argument's `__reversed__`, or its own iterator. -/
def admittedCallableClasses : List Callable := [
  pyLateCallable "range" ["range"],
  pyLateCallable "list" ["list"],
  pyLateCallable "tuple" ["tuple"],
  pyLateCallable "set" ["set"],
  pyLateCallable "dict" ["dict"],
  pyLateCallable "str" ["str"],
  rowCallable "D1.5" "frozenset" [sig [poOpt "iterable"]] ["frozenset"],
  rowCallable "D1.5" "zip" [sig [koOpt "strict"] (varPos := true)] ["zip"],
  rowCallable "D1.5" "enumerate" [sig [pk "iterable", pkOpt "start"]] ["enumerate"],
  rowCallable "D1.5" "reversed" [sig [po "sequence"]]
    ["reversed", "list_reverseiterator", "dict_reversekeyiterator", "dict_reversevalueiterator",
     "dict_reverseitemiterator", "range_iterator"],
  rowCallable "CGEN-1" "type" [sig [po "object"]] ["type"] (narrower := true),
  rowCallable "CGEN-5" "property" [sig [pkOpt "fget", pkOpt "fset", pkOpt "fdel", pkOpt "doc"]]
    ["property"],
  rowCallable "CGEN-5" "classmethod" [sig [po "function"]] ["classmethod"],
  rowCallable "CGEN-5" "staticmethod" [sig [po "function"]] ["staticmethod"],
  rowCallable "SHAPE-8" "super" [sig []] ["super"] (narrower := true)
] ++ (builtinExceptions.filter (· != "UnicodeError")).map fun e =>
  { name := e, signatures := [exceptionSignature e], results := [e]
    source := .builtinExceptionRule }

/-- The builtin classes that the pass admits only as types: in an annotation, as the second
argument of `isinstance`, as a base, in an `except` clause, as an operand of `==` or `!=` (CGEN-1's
`type(x) == int`), as the value of a type alias, or bound once to a name that only such positions
read. PyLate v0 models `int`, `float`, `bool`, `complex` and `object` only there
(`reservedNames` in `StrataPython/Admission/PyLateV0/Syntax/Check.lean`): its reader refuses a call
of one. `map` and `UnicodeError` are types only because the Python semantics has no body for a
call of them yet. -/
def typeOnlyClasses : List (String × Source) :=
  ["int", "float", "bool", "complex", "object"].map (·, .reservedNames) ++
    [("map", .restriction "D1.5"), ("UnicodeError", .builtinExceptionRule)]

/-- The builtins the pass admits: the names of the list's functions, callable classes and
classes admitted only as types. They are PyLate v0's (`pyLateBuiltins`) and those that
docs/PyHardInputRestrictions.md admits (`restrictionBuiltins`), except those that a by-design
rule rejects (`builtinDenied`) and those that the Python semantics has no body for yet
(`builtinsWithoutBody`); `BuiltinsTest` checks this. PyLate v0's reader refuses a module
that uses any of the others at run time, so PyLate v0 gives such a module no hints. Several are
admitted only in the forms that their rows give, which the rules check: `@property`,
`@classmethod` and `@staticmethod` on a method, zero-argument `super()`, `type(x)` and `id(x)` in
their comparisons, `id(x)` as an argument of `print`, the attribute builtins as callees, and the
lazy builtins where something consumes them once. In an annotation, each is a type or no type, as
the annotation rules decide. -/
def admittedBuiltins : List String :=
  (admittedFunctions ++ admittedCallableClasses).map (·.name) ++ typeOnlyClasses.map (·.1)

/-- The builtins that PyLate v0 models or docs/PyHardInputRestrictions.md admits, but that the pass
rejects as not yet (`notYetBuiltins`): the Python semantics has no body for them yet, so a program
that called one would stop there with a gap. -/
def builtinsWithoutBody : List String := ["delattr", "filter"]

/-- The builtins that the pass rejects as not yet (`unmodelled-builtin`): those that it doesn't
admit (`admittedBuiltins`) and that no by-design rule rejects (`builtinDenied`). The exception
classes and the constants, whose names start with a capital letter, and the names that start with
`_` are left out. -/
def notYetBuiltins : List String :=
  StrataPython.cpythonBuiltins.filter fun b =>
    !admittedBuiltins.contains b && (builtinDenied b).isNone && !b.startsWith "_" &&
      !b.front.isUpper

/-! ## Methods and data attributes -/

/-- A method that PyLate v0 models by a rule of `builtinRuleSet`, with that rule's signature.
`BuiltinsTest` checks that the rule exists. -/
private def pyLateMethod (owner n : String) (results : List String) (kind : MethodKind := .inst) :
    Method :=
  { owner, name := n, kind, signature := (pyLateSignature? (pyLateKey owner n)).getD (sig []),
    results, source := .builtinRuleSet }

/-- The builtin methods of the list: those that PyLate v0 models, each at its CPython
owner (`gen` is CPython's `generator`), with PyLate v0's signature, and `property.setter`, which
CGEN-5 admits as a decorator. A method that gives an element of its receiver, e.g. `list.pop`,
adds no result type. -/
def methodEntries : List Method := [
  pyLateMethod "list" "append" ["NoneType"],
  pyLateMethod "list" "insert" ["NoneType"],
  pyLateMethod "list" "extend" ["NoneType"],
  pyLateMethod "list" "pop" [],
  pyLateMethod "list" "remove" ["NoneType"],
  pyLateMethod "list" "clear" ["NoneType"],
  pyLateMethod "list" "copy" ["list"],
  pyLateMethod "list" "count" ["int"],
  pyLateMethod "list" "index" ["int"],
  pyLateMethod "list" "sort" ["NoneType"],
  pyLateMethod "list" "reverse" ["NoneType"],
  pyLateMethod "set" "add" ["NoneType"],
  pyLateMethod "set" "discard" ["NoneType"],
  pyLateMethod "set" "remove" ["NoneType"],
  pyLateMethod "set" "pop" [],
  pyLateMethod "set" "clear" ["NoneType"],
  pyLateMethod "set" "copy" ["set"],
  pyLateMethod "set" "union" ["set"],
  pyLateMethod "set" "intersection" ["set"],
  pyLateMethod "set" "difference" ["set"],
  pyLateMethod "set" "symmetric_difference" ["set"],
  pyLateMethod "set" "update" ["NoneType"],
  pyLateMethod "set" "difference_update" ["NoneType"],
  pyLateMethod "set" "intersection_update" ["NoneType"],
  pyLateMethod "set" "symmetric_difference_update" ["NoneType"],
  pyLateMethod "str" "encode" ["bytes"],
  pyLateMethod "str" "format_map" ["str"],
  pyLateMethod "str" "translate" ["str"],
  pyLateMethod "generator" "send" [],
  pyLateMethod "generator" "throw" [],
  pyLateMethod "set" "issubset" ["bool"],
  pyLateMethod "set" "issuperset" ["bool"],
  pyLateMethod "set" "isdisjoint" ["bool"],
  pyLateMethod "tuple" "count" ["int"],
  pyLateMethod "tuple" "index" ["int"],
  pyLateMethod "range" "count" ["int"],
  pyLateMethod "range" "index" ["int"],
  pyLateMethod "dict" "get" [],
  pyLateMethod "dict" "pop" [],
  pyLateMethod "dict" "keys" ["dict_keys"],
  pyLateMethod "dict" "values" ["dict_values"],
  pyLateMethod "dict" "items" ["dict_items"],
  pyLateMethod "dict" "setdefault" [],
  pyLateMethod "dict" "update" ["NoneType"],
  pyLateMethod "dict" "copy" ["dict"],
  pyLateMethod "dict" "fromkeys" ["dict"]
    (kind := .classMethod),
  pyLateMethod "dict" "clear" ["NoneType"],
  pyLateMethod "str" "upper" ["str"],
  pyLateMethod "str" "lower" ["str"],
  pyLateMethod "str" "strip" ["str"],
  pyLateMethod "str" "lstrip" ["str"],
  pyLateMethod "str" "rstrip" ["str"],
  pyLateMethod "str" "title" ["str"],
  pyLateMethod "str" "capitalize" ["str"],
  pyLateMethod "str" "casefold" ["str"],
  pyLateMethod "str" "swapcase" ["str"],
  pyLateMethod "str" "replace" ["str"],
  pyLateMethod "str" "join" ["str"],
  pyLateMethod "str" "format" ["str"],
  pyLateMethod "str" "removeprefix" ["str"],
  pyLateMethod "str" "removesuffix" ["str"],
  pyLateMethod "str" "ljust" ["str"],
  pyLateMethod "str" "rjust" ["str"],
  pyLateMethod "str" "center" ["str"],
  pyLateMethod "str" "zfill" ["str"],
  pyLateMethod "str" "expandtabs" ["str"],
  pyLateMethod "str" "startswith" ["bool"],
  pyLateMethod "str" "endswith" ["bool"],
  pyLateMethod "str" "isalnum" ["bool"],
  pyLateMethod "str" "isalpha" ["bool"],
  pyLateMethod "str" "isascii" ["bool"],
  pyLateMethod "str" "isdecimal" ["bool"],
  pyLateMethod "str" "isdigit" ["bool"],
  pyLateMethod "str" "isidentifier" ["bool"],
  pyLateMethod "str" "islower" ["bool"],
  pyLateMethod "str" "isnumeric" ["bool"],
  pyLateMethod "str" "isprintable" ["bool"],
  pyLateMethod "str" "isspace" ["bool"],
  pyLateMethod "str" "istitle" ["bool"],
  pyLateMethod "str" "isupper" ["bool"],
  pyLateMethod "str" "count" ["int"],
  pyLateMethod "str" "find" ["int"],
  pyLateMethod "str" "rfind" ["int"],
  pyLateMethod "str" "index" ["int"],
  pyLateMethod "str" "rindex" ["int"],
  pyLateMethod "str" "split" ["list"],
  pyLateMethod "str" "rsplit" ["list"],
  pyLateMethod "str" "splitlines" ["list"],
  pyLateMethod "bytes" "capitalize" ["bytes"],
  pyLateMethod "bytes" "lower" ["bytes"],
  pyLateMethod "bytes" "upper" ["bytes"],
  pyLateMethod "bytes" "title" ["bytes"],
  pyLateMethod "bytes" "swapcase" ["bytes"],
  pyLateMethod "bytes" "isalnum" ["bool"],
  pyLateMethod "bytes" "isalpha" ["bool"],
  pyLateMethod "bytes" "isascii" ["bool"],
  pyLateMethod "bytes" "isdigit" ["bool"],
  pyLateMethod "bytes" "islower" ["bool"],
  pyLateMethod "bytes" "isspace" ["bool"],
  pyLateMethod "bytes" "istitle" ["bool"],
  pyLateMethod "bytes" "isupper" ["bool"],
  pyLateMethod "bytes" "hex" ["str"],
  pyLateMethod "bytes" "strip" ["bytes"],
  pyLateMethod "bytes" "lstrip" ["bytes"],
  pyLateMethod "bytes" "rstrip" ["bytes"],
  pyLateMethod "bytes" "find" ["int"],
  pyLateMethod "bytes" "rfind" ["int"],
  pyLateMethod "bytes" "index" ["int"],
  pyLateMethod "bytes" "rindex" ["int"],
  pyLateMethod "bytes" "count" ["int"],
  pyLateMethod "bytes" "ljust" ["bytes"],
  pyLateMethod "bytes" "rjust" ["bytes"],
  pyLateMethod "bytes" "center" ["bytes"],
  pyLateMethod "bytes" "partition" ["tuple"],
  pyLateMethod "bytes" "rpartition" ["tuple"],
  pyLateMethod "bytes" "split" ["list"],
  pyLateMethod "bytes" "rsplit" ["list"],
  pyLateMethod "bytes" "splitlines" ["list"],
  pyLateMethod "bytes" "zfill" ["bytes"],
  pyLateMethod "bytes" "expandtabs" ["bytes"],
  pyLateMethod "bytes" "replace" ["bytes"],
  pyLateMethod "bytes" "removeprefix" ["bytes"],
  pyLateMethod "bytes" "removesuffix" ["bytes"],
  pyLateMethod "bytes" "startswith" ["bool"],
  pyLateMethod "bytes" "endswith" ["bool"],
  pyLateMethod "bytes" "decode" ["str"],
  pyLateMethod "bytes" "join" ["bytes"],
  pyLateMethod "bytes" "translate" ["bytes"],
  pyLateMethod "bytes" "fromhex" ["bytes"] (kind := .classMethod),
  pyLateMethod "bytes" "maketrans" ["bytes"] (kind := .staticMethod),
  pyLateMethod "dict" "popitem" ["tuple"],
  pyLateMethod "generator" "close" ["NoneType"],
  pyLateMethod "str" "maketrans" ["dict"]
    (kind := .staticMethod),
  pyLateMethod "str" "partition" ["tuple"],
  pyLateMethod "str" "rpartition" ["tuple"],
  { owner := "property", name := "setter", signature := sig [po "fset"], results := ["property"]
    source := .restriction "CGEN-5" },
  -- PyLate v0 reads this one as a value of an exception (`exceptionAttrsOf`); its signature is
  -- CPython 3.12's, which `admission_signatures.py` checks.
  { owner := "BaseException", name := "add_note", signature := sig [po "note"],
    results := ["NoneType"], source := .exceptionAttrsOf }
]

/-- The methods of `methodEntries` that the pass admits: every entry except one from
`builtinRuleSet` whose rule is missing: such a method admits no call. `BuiltinsTest` checks that no
rule is missing. -/
def admittedMethods : List Method :=
  methodEntries.filter fun m =>
    m.source != .builtinRuleSet || (pyLateSignature? (pyLateKey m.owner m.name)).isSome

/-- A data attribute that PyLate v0 reads opaquely, as any value (`exceptionAttrsOf`, which
`StrataPython/Admission/PyLateV0/Transfers/Objects.lean` reads). -/
private def exceptionAttr (owner n : String) (results : List String) : DataAttr :=
  { owner, name := n, results, source := .exceptionAttrsOf }

/-- The builtin data attributes that the pass admits, each at its CPython owner: the numbers'
and `range`'s that PyLate v0 models (`builtinProperty`), and the exceptions' that PyLate v0
reads (`exceptionAttrsOf`), whose values may be any of the program's, but those of
`membersWithoutBody`. The other two names of `exceptionAttrsOf` are methods: `add_note`
(`admittedMethods`) and `with_traceback` (`membersWithoutBody`). -/
def admittedDataAttrs : List DataAttr :=
  (["real", "imag", "numerator", "denominator"].map fun n =>
    { owner := "int", name := n, results := ["int"], source := .builtinProperty }) ++
  (["float", "complex"].flatMap fun t => ["real", "imag"].map fun n =>
    { owner := t, name := n, results := ["float"], source := .builtinProperty }) ++
  (["start", "stop", "step"].map fun n =>
    { owner := "range", name := n, results := ["int"], source := .builtinProperty }) ++
  [exceptionAttr "BaseException" "args" ["tuple"],
   exceptionAttr "SystemExit" "code" [],
   exceptionAttr "AttributeError" "name" ["str", "NoneType"],
   exceptionAttr "AttributeError" "obj" [],
   exceptionAttr "NameError" "name" ["str", "NoneType"],
   exceptionAttr "StopIteration" "value" []] ++
  (["UnicodeEncodeError", "UnicodeDecodeError"].flatMap fun e =>
    [exceptionAttr e "encoding" ["str"], exceptionAttr e "end" ["int"],
     exceptionAttr e "object" ["str", "bytes"], exceptionAttr e "reason" ["str"],
     exceptionAttr e "start" ["int"]]) ++
  [exceptionAttr "OSError" "errno" [],
   exceptionAttr "OSError" "filename" [], exceptionAttr "OSError" "filename2" [],
   exceptionAttr "OSError" "strerror" []]

/-- The method and the data attribute that PyLate v0 reads on an exception (`exceptionAttrsOf`),
by their keys `(owner, name)`, but that the list leaves out: the Python semantics has no body for
them yet, so a program that used one would stop there with a gap. -/
def membersWithoutBody : List (String × String) :=
  [("BaseException", "with_traceback"), ("OSError", "characters_written")]

/-! ## Stdlib modules -/

/-- The modules of CPython that the pass admits, with their members and each member's source:
`typing`'s members that PyLate v0's reader admits (`typingWhitelist`), but `ReadOnly`, which
CPython 3.12's `typing` lacks; `dataclasses.dataclass`, which PyLate v0's reader admits, and
`FrozenInstanceError`, which a write to a frozen dataclass raises, the one kind of dataclass that
EQHS-1 admits; and the members of `sys` and `json` that the pass allows when a PySpec model
declares them (`sysAdmittedMembers`, `jsonAdmittedMembers`). -/
def stdlibMembers : List (String × List (String × Source)) := [
  ("typing", ["TypedDict", "Optional", "List", "Dict", "Set", "Tuple", "Union", "Literal",
    "Annotated", "Required", "NotRequired", "Any", "Never", "NoReturn"].map
      (·, .typingWhitelist)),
  ("dataclasses", [("dataclass", .dataclassImport),
    ("FrozenInstanceError", .restriction "EQHS-1")]),
  ("sys", sysAdmittedMembers.map (·, .model "sys")),
  ("json", jsonAdmittedMembers.map (·, .model "json"))
]

/-- The modules of CPython that the pass admits without a model, with their members: those of
`stdlibMembers` whose members cite no model. PySpec specs admit more (`check`'s `specs`). A
submodule is its own entry. -/
def admittedModules : List (String × List String) :=
  stdlibMembers.filterMap fun (m, ms) =>
    if ms.any (·.2 matches .model _) then none else some (m, ms.map (·.1))

/-- The members `module` admits, if the pass admits the module (`admittedModules`). -/
def admittedMembers? (module : String) : Option (List String) :=
  (admittedModules.find? (·.1 == module)).map (·.2)

/-- A function or class of a CPython module that the pass admits when a model of the module
declares it, with the forms of a call that the pass admits. These are the pass's own, not the
model's: a keyword that takes a callback or a class, e.g. `json.loads`'s `object_hook` or `cls`,
or `json.dumps`'s `default`, runs code that no rule sees. -/
structure StdlibCallable where
  module : String
  name : String
  /-- As `Callable.signatures`. -/
  signatures : List CallSignature
  /-- As `Callable.results`. A call's value has one of these types, whatever a model of the
  module declares (`callTypes`). -/
  results : List String
  /-- As `Callable.narrower`. -/
  narrower : Bool := false
  source : Source
  deriving Repr, Inhabited

/-- The callables among the members of `sys` and `json` that the pass admits (`stdlibMembers`):
`json.loads` and `json.dumps` with their one argument and no keyword, `json.JSONDecodeError`'s
constructor, and the two functions of `sys` that read a limit of CPython. -/
def stdlibCallables : List StdlibCallable := [
  { module := "json", name := "loads", signatures := [sig [pk "s"]], narrower := true
    results := ["dict", "list", "str", "int", "float", "bool", "NoneType"], source := .model "json" },
  { module := "json", name := "dumps", signatures := [sig [pk "obj"]], narrower := true
    results := ["str"], source := .model "json" },
  { module := "json", name := "JSONDecodeError", signatures := [sig [pk "msg", pk "doc", pk "pos"]]
    results := ["json.decoder.JSONDecodeError"], source := .model "json" },
  { module := "sys", name := "getrecursionlimit", signatures := [sig []], results := ["int"]
    source := .model "sys" },
  { module := "sys", name := "get_int_max_str_digits", signatures := [sig []], results := ["int"]
    source := .model "sys" }
]

/-! ## The types that a program's values may have -/

/-- The types that join a program's type set only under a condition, by their keys in
`cpythonInventory`: `bytearray` and `memoryview` when a model declares `bytes`, and `ImportError`
when an admitted `from` import names a name that its module binds on some paths only, or the
program imports in a cycle. `ModuleNotFoundError` needs a module that isn't there, which no admitted
import names. -/
def conditionalTypes : List String :=
  ["bytearray", "memoryview", "ImportError", "ModuleNotFoundError"]

/-- The builtin types that a value of an admitted program may have, by their keys in
`cpythonInventory`: every type of the table but those of `conditionalTypes`. The table holds the
types of the literals and displays, of the results of the admitted entries (`results`) and of the
admitted stdlib members, the objects that a definition, a decorator or a comprehension makes (a
function, a method, a class, a property, a generator), the iterators, also that of a class with
`__getitem__` and no `__iter__`, the traceback that `__exit__` gets, and the builtin exception
classes, which CPython may raise, but the exception groups, which only `except*` and asyncio
make. A program's own set adds the types of `conditionalTypes` whose condition holds.

The member rules rely on the set: they admit a read of a name that no type of the set, no program
class and no class of the PySpec models has as one that raises AttributeError. So the set guarantees
this: in an admitted program without a computed read, every value has a type of the set but a class,
a module, an instance of a program class, an instance of a model class, an instance of a library
subclass of a declared builtin type (`model-element-types`), and a value that the program reads from
an instance of a model class by a name that the model doesn't declare (below). That rests on the
rules that decide which values a program may make: the admitted builtins and members, with their
results (`results`), the literals and displays, the objects that a definition, a decorator, a
comprehension or an iteration makes, and the rejection of the rest, e.g. a dunder read
(`unmodelled-dunder`), a slice (`slice`) and a builtin that the list lacks, such as `slice()`
(`unmodelled-builtin`). A value that a model function returns, or that a field that a model declares
holds, is an instance of the declared type, by the trusted assumption `model-element-types`
(docs/PythonToDyn.md §6.10, item 10), and the rules reject a model that declares a type that the set
lacks, e.g. `-> slice` (`model-contract`). A value that outside code passes to a root function, and
every value that it holds, is one of these too, and a builtin one has no instance attribute but
those that the table lists for its class, by the trusted assumption *Outside code*
(docs/PythonToDyn.md §6.10, item 4).

In a module that a value that a model gives may reach, what the member rules claim about a read
through such a value by a name that the model doesn't declare rests on `model-special-methods`,
which the verdict lists as unchecked there. A model lists the methods and class attributes of its
library's classes (`faithful-models`), but not the attributes that the library sets on an instance,
so the library's object may have the name. Such a module also gets an extra rejection: a plain read,
or a `getattr` with a literal name and no default, of a name that no type of the set, no program
class and no model class has. A program with a root function whose parameter's annotation admits a
builtin type that the set lacks, e.g. `x: object` (`closedAnnotation`), gets the same extra
rejection in every module, which the guarantee doesn't rest on: *Outside code* excludes such a
value.

In a program that accesses an attribute by a computed name, i.e. with a `getattr`, `hasattr` or
`setattr` whose name isn't a string literal, what the member rules claim about each access by a
computed name, about the values that a computed read gives and the objects that a computed write
changes, and about the reads, calls and writes that follow, e.g. `c.replace()` on the code object of
`getattr(f, "__co" + "de__")` or `k.m()` after `setattr(k, "m" + "", g)`, rests on
`computed-attribute-name`, which the verdict lists as unchecked in every module. A program with such
a `getattr` or `setattr` also gets an extra rejection: a plain read, or a `getattr` with a literal
name and no default, of a name that no type of the program's type set and no program class has. A
computed `hasattr` doesn't add it, since it gives only a bool and writes no attribute.

The guarantee rests on the rules above that decide which values a program may make, and
`BuiltinsTest` checks that every entry's results are in the set. `AdmissionTest` checks the set
against what it observes under CPython 3.12 on the runs of every module of the admitted tests and
corpus programs without a computed read (`inventory_coverage.py`): each value that it sees, also one
bound to no name, must have a type of `baseTypeSet`, the set without its conditional types. It
doesn't run a program with PySpec models, whose libraries CPython lacks. It doesn't see a value
inside a container deeper than one level or past its 50th element, nor a value that only code
outside the program's files makes and that no expression that the program evaluates, no local and no
such container holds. Nor does it see such a value that the program holds only in a local that it
rebinds before the frame's next line, call, return or exception event, e.g.
`for t in map(slice, [1]): t = 0` on one line. Nor does it compare the two runs' paths where a
branch depends on an object's address, e.g. through `id`, an identity hash or the order of a set of
program objects: its plain run and its traced run may take different paths there. -/
def baseTypeSet : List String :=
  (cpythonInventory.map (·.1)).filter (!conditionalTypes.contains ·)

/-! ## Lookups, built once -/

/-- The callable entries, by name. -/
def callableByName : Std.HashMap String Callable :=
  (admittedFunctions ++ admittedCallableClasses).foldl (fun m c => m.insert c.name c) {}

/-- The method entries, by `(owner, name)`. -/
def methodByKey : Std.HashMap (String × String) Method :=
  admittedMethods.foldl (fun m e => m.insert (e.owner, e.name) e) {}

/-- The keys `(owner, name)` of the method entries. -/
def listedMethods : Std.HashSet (String × String) :=
  (admittedMethods.map fun e => (e.owner, e.name)).foldl (·.insert ·) {}

/-- The keys `(owner, name)` of the data attribute entries. -/
def listedDataAttrs : Std.HashSet (String × String) :=
  (admittedDataAttrs.map fun e => (e.owner, e.name)).foldl (·.insert ·) {}

/-- The entries of `stdlibCallables`, by `(module, name)`. -/
def stdlibCallableByKey : Std.HashMap (String × String) StdlibCallable :=
  stdlibCallables.foldl (fun m e => m.insert (e.module, e.name) e) {}

/-- The names of `typeOnlyClasses`. -/
def typeOnlyClassNames : Std.HashSet String :=
  typeOnlyClasses.foldl (fun s (n, _) => s.insert n) {}

/-- Whether the list holds the member `(owner, name)`, as a method or a data attribute. -/
def isListedMember (owner name : String) : Bool :=
  listedMethods.contains (owner, name) || listedDataAttrs.contains (owner, name)

end

end StrataPython.Admission
