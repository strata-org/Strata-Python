/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Env
public import StrataPython.Dyn.Sem.Generated.Types
-- Constructing an `Env` value needs its representation at code-generation time.
import StrataDyn.Env.WF
import StrataDyn.DSL

set_option autoImplicit false

/-!
# The typed Python environment

`PyCoreEnv` is what the specialiser targets: the translator's module after ref-to-reg,
rewritten from what the abstract interpreter concluded at each point, so that each operation is
the typed operation its operands' classes select, each value lives in the type its class gives,
and each edge the analysis proved dead is gone.  It extends `Py`, for `py.Value` and the
specification language of contracts, and declares its own operations under `pyc`.

One approximation holds of every operation: the typed environment does not count the recursion
depth as the Python semantics does (`docs/PythonToDyn.md` §13).  A call between a typed module's
functions counts no Python frame, and a typed rule need not stop where the Python operation it
specialises stops with its depth gap.  So past CPython's limits, where CPython may raise
`RecursionError` (for its frames, or for its C depth inside one operation, as `1 == s` can), a
typed operation or call may still give its result, and every row's meaning, an exact one
included, holds below those limits.

## Bodies and contracts

Each operation a typed module may apply has a row (`PyCoreEnv/Rows.lean`), which says where it
may be applied: anywhere, in a contract only, or in a `requires` or an `ensures` clause only
(`Admit`).  A function's body applies `Py`'s operations only where they have rows: the literals,
which inject a base constant or register into `py.Value`, a list comprehension's append to its
accumulator, a comprehension's filter (`py.compIf`), the exception state of a handler and the
completions.  Every other `Py` operation has no row, and
most of them dispatch on their operands' classes: `PyCoreEnv.Checked.check`
(`PyCoreEnv/Typed.lean`) refuses one in a body or a clause, with a call of a value rather than of a function, a predicate applied where its
state does not exist and a class named otherwise than by a string constant.  A contract's clause
may use the operations with rows, `py.strIsOneOf` and the quantifier over a list reference
`pyc.listAll` among them, for contracts only, but not the generic quantifier `py.allIn`, which
the specialiser rewrites into the typed one where the clause tests its collection to be a list;
a frame or a ghost any of `Py`'s operations, as the specification language of an extern function
over `py.Value`.

## Types

* `py.Value`, any Python value: what a value whose class the analysis does not pin to one is,
  what an extern function takes and returns, and what an exception is.
* Python's `int`, `bool` and `str` in registers, as Base's `Int`, `Bool` and `String`: an exact
  `int` is its integer, an exact `bool` its truth value, an exact `str` its characters.  An
  instance of a subclass is none of them.
* Nominal reference types, `pyc.ListRef`, `pyc.DictRef`, `pyc.TupleRef` and `pyc.IterRef`: a
  reference to an object whose class is exactly `list`, `dict`, `tuple` or `list_iterator`, and
  for a dict, every key of which is exactly a `str`: the slice in which a lookup by a `str`
  compares no key by user code.  The type states the referent's class, and for a dict that
  slice, and nothing else about its contents, which a write through another reference may
  change; a fact about contents is a downcast of the value a read returns.  The slice is kept:
  no operation of `PyCoreEnv` adds a key that is not a `str`, and that no model does either is
  a premise about the models, as Core's representation of a dict, with only `str` keys, already
  assumes.

## Coercions

The injection of a register type into `py.Value` is `Py`'s literal (`py.intLit`, `py.strLit`,
`py.boolLit`), and its downcast `pyc.asInt`, `pyc.asStr` or `pyc.asBool`; a reference type's are
`pyc.listVal` and `pyc.dictVal`, and `pyc.asList` and `pyc.asDict`.  A downcast is a fault where
the value is not exactly of the type's class.  The class test is `pyc.typeIs`.  A downcast is
where a fact of the analysis enters: the specialiser applies one where the database says the
value has that class, and a module that applies one elsewhere is not well defined.  A
reference's injection and downcast keep its address: the `py.Value` and the reference name one
object.

## Partial operations

An operation that Python lets raise of its own, on operands of the classes its types state, is
declared three times, and the row of its raising form relates them (`Row.raising`): its
*raising form*, Python's operation with an `err` successor that receives the exception; its
*total form*, the same operation without the successor, a fault off its domain; its *domain*,
the test of the operands on which it does not raise; and the class it raises off the domain.  Applicability is in the operands' types, so
off the slice the specialiser selects another operation or a helper (below); it is never a
Python exception.  The specialiser emits the raising form wherever the edge is live, so that a
policy's obligation on that edge stays there, and the total form only where the analysis proved
the edge dead.  The raising form's exception has the exception being handled as its
`__context__`, so a raising form reads the state.

## Unions and calls

A value that may have several classes stays `py.Value`.  An operation on it is a call of an
ordinary module function the specialiser generates, a *helper*, which tests the classes with
`pyc.typeIs`, applies the typed operation in each arm, injects the result into `py.Value` where
the arms join, keeps Python's error for the mixed cases it reaches, and ends with
`pyc.assert(false, …)`.  A helper has no contract and is no entry: what it does is checked where
it is called.  A checked module says which of its functions are helpers (`Checked.helpers`).  A
resolved call is `base.callCode` of a module function or of an extern function, with positional
arguments.

Each docstring states what the operation means, with CPython 3.12 as the reference.
-/

namespace StrataPython.Dyn

open Strata.Dyn

/-- The typed Python environment: `Py`, with Python's values by class, typed operations,
coercions, the contract predicates of the models and the statements of a policy. -/
public environment PyCoreEnv extends Py where
  namespace pyc
  open base py

  /-- A reference to an object whose class is exactly `list`. -/
  type ListRef
  /-- A reference to an object whose class is exactly `dict`, every key of which is exactly a
  `str`. -/
  type DictRef
  /-- A reference to an object whose class is exactly `tuple`. -/
  type TupleRef
  /-- A reference to an iterator over a list, whose class is exactly `list_iterator`: the list
  it walks and how many elements it has yielded. -/
  type IterRef

  -- Coercions.

  /-- Whether the type of `v` is exactly one of the classes `classes`, each a literal naming a
  distinguished class object: a builtin class of `typeIsClasses` by its name, `"int"`,
  `"bool"`, `"NoneType"`, `"str"`, `"list"`, `"tuple"`, `"dict"`, `"list_iterator"`; or a class a
  model declares, by its module and name, `"botocore.client.EC2"` (`ClassName`), which is no
  metaclass and no builtin class.  A fault where one of `classes` names no class object, or a
  model's class that is a metaclass, whose instances are classes, or a builtin class, whose
  instances are values of their own, whatever the others are and in whatever order.  Exact,
  so `"int"` alone excludes `True`.  It runs no user code, and reads the state: an instance's
  class can change.  Whether a value is a class is `isClass`. -/
  reads insn typeIs (v : Value) (*classes : String) : Bool
  /-- The list `list`, as a value: the same object. -/
  pure insn listVal (list : ListRef) : Value
  /-- The dict `dict`, as a value: the same object. -/
  pure insn dictVal (dict : DictRef) : Value
  /-- The integer the `int` `v` is.  A fault where `v` is not exactly an `int`. -/
  pure insn asInt (v : Value) : Int
  /-- The characters of the `str` `v`.  A fault where `v` is not exactly a `str`. -/
  pure insn asStr (v : Value) : String
  /-- The truth value of the `bool` `v`.  A fault where `v` is not exactly a `bool`. -/
  pure insn asBool (v : Value) : Bool
  /-- The tuple `tuple`, as a value: the same object. -/
  pure insn tupleVal (tuple : TupleRef) : Value
  /-- The list `v` is.  A fault where `v` is not exactly a `list`. -/
  pure insn asList (v : Value) : ListRef
  /-- The dict `v` is.  A fault where `v` is not exactly a `dict` or has a key that is not
  exactly a `str`. -/
  reads insn asDict (v : Value) : DictRef
  /-- The tuple `v` is.  A fault where `v` is not exactly a `tuple` of `length` elements. -/
  pure insn asTuple (v : Value) (length : Int) : TupleRef

  -- Booleans and integers.

  /-- `not operand`, on a `bool`. -/
  pure insn boolNot as "not" (operand : Bool) : Bool
  /-- `lhs == rhs`, on `int`s. -/
  pure insn intEq (lhs rhs : Int) : Bool
  /-- `lhs < rhs`, on `int`s. -/
  pure insn intLt (lhs rhs : Int) : Bool
  /-- `lhs <= rhs`, on `int`s. -/
  pure insn intLe (lhs rhs : Int) : Bool
  /-- `lhs > rhs`, on `int`s. -/
  pure insn intGt (lhs rhs : Int) : Bool
  /-- `lhs >= rhs`, on `int`s. -/
  pure insn intGe (lhs rhs : Int) : Bool
  /-- `lhs + rhs`, on `int`s, which have no bound. -/
  pure insn intAdd (lhs rhs : Int) : Int
  /-- Python's `lhs % rhs` on `int`s: the remainder takes the divisor's sign, so that
  `lhs == (lhs // rhs) * rhs + lhs % rhs` with `//` rounding down.  Raises
  `ZeroDivisionError("integer modulo by zero")` where `rhs` is `0`. -/
  reads insn intMod (lhs rhs : Int) (^err (exc : Value)) : Int
  /-- `intMod`'s total form: a fault where `rhs` is `0`. -/
  pure insn intModTotal (lhs rhs : Int) : Int
  /-- `intMod`'s domain: whether `rhs` is not `0`. -/
  pure insn intModDefined (lhs rhs : Int) : Bool
  /-- `format(x, "")`, the decimal digits of the `int` `x`, with a `-` if it is negative.  Raises
  `ValueError` where `x` has more digits than CPython's limit on integer string conversion,
  4300 by default, which a program that changes it is outside of.  It reads no recursion depth:
  past CPython's C limit, where CPython raises `RecursionError`, it still gives the digits, as the
  typed environment's approximation allows. -/
  reads insn intFormat (x : Int) (^err (exc : Value)) : String
  /-- `intFormat`'s total form: a fault where `x` has more digits than the limit. -/
  pure insn intFormatTotal (x : Int) : String
  /-- `intFormat`'s domain: whether `x` has at most as many digits as the limit. -/
  pure insn intFormatDefined (x : Int) : Bool

  -- Strings.

  /-- `lhs + rhs`, on `str`s: their concatenation. -/
  pure insn strConcat (lhs rhs : String) : String
  /-- `lhs == rhs`, on `str`s: whether they have the same characters. -/
  pure insn strEq (lhs rhs : String) : Bool
  /-- `v == s` for a `v` that is exactly `None`, a `bool`, an `int`, a `float` or a `str`:
  whether `v` is a `str` with the characters of `s`.  On those classes `==` runs no user code, and
  below CPython's recursion limit it raises nothing: at C-depth exhaustion CPython may raise
  `RecursionError` where this answers false (the approximation in the module doc).  A fault where
  `v` is of another class. -/
  pure insn strEqual (v : Value) (s : String) : Bool

  -- Dicts by `str` key.  The key and every key of the dict are exactly `str`s, so a lookup runs
  -- no user code: hashing and comparing them are builtin.

  /-- `key in d`: whether `d` has the key `key`. -/
  reads insn dictHas (d : DictRef) (key : String) : Bool
  /-- `d[key]`.  Raises `KeyError(key)` where `d` has no key `key`. -/
  reads insn dictGet (d : DictRef) (key : String) (^err (exc : Value)) : Value
  /-- `dictGet`'s total form: a fault where `d` has no key `key`. -/
  reads insn dictGetTotal (d : DictRef) (key : String) : Value
  /-- `d.get(key, default)`: the value of the key `key` of `d` if it has one, and `default`
  otherwise.  Python evaluates `default` before the call, whether it is used or not. -/
  reads insn dictGetOr (d : DictRef) (key : String) (default : Value) : Value
  /-- A new dict with no key: a dict display, before its entries. -/
  pure insn dictNew : DictRef
  /-- `d[key] = value`, in place. -/
  insn dictSet (d : DictRef) (key : String) (value : Value) : Unit

  -- Lists, indexed as Python indexes them: a negative index counts from the end, so `index` is
  -- in range where `-len(list) <= index < len(list)`.  An index past a C `Py_ssize_t`,
  -- `-2^63 <= index < 2^63`, is out of range too, and the raising forms raise what CPython does
  -- for it, `IndexError("cannot fit 'int' into an index-sized integer")`, not the message of
  -- their row; Core models an exception by its class, which is the same.

  /-- A new list of `elems`, in order: a list display. -/
  pure insn listNew (*elems : Value) : ListRef
  /-- Whether `index` is in range for `list`. -/
  reads insn listIndexValid (list : ListRef) (index : Int) : Bool
  /-- `list[index]`.  Raises `IndexError("list index out of range")` where `index` is not in
  range. -/
  reads insn listGet (list : ListRef) (index : Int) (^err (exc : Value)) : Value
  /-- `listGet`'s total form: a fault where `index` is not in range. -/
  reads insn listGetTotal (list : ListRef) (index : Int) : Value
  /-- `list[index] = value`, in place.  Raises `IndexError("list assignment index out of
  range")` where `index` is not in range. -/
  insn listSet (list : ListRef) (index : Int) (value : Value) (^err (exc : Value)) : Unit
  /-- `listSet`'s total form: a fault where `index` is not in range. -/
  insn listSetTotal (list : ListRef) (index : Int) (value : Value) : Unit
  /-- `list.append(value)`, in place. -/
  insn listAppend (list : ListRef) (value : Value) : Unit
  /-- `len(list)`: how many elements `list` has now. -/
  reads insn listLen (list : ListRef) : Int

  -- Iterating a list.

  /-- `iter(list)`: a new iterator over `list`, at its first element. -/
  pure insn listIter (list : ListRef) : IterRef
  /-- Whether `iter` will yield an element: it is not exhausted, and has yielded fewer elements
  than its list has now. -/
  reads insn iterHasNext (iter : IterRef) : Bool
  /-- `next(iter)`: the element of its list at the count of the elements it has yielded, which it
  then advances.  Raises `StopIteration()` where `iterHasNext` does not hold, and is then
  exhausted for good: it yields nothing more even if its list grows. -/
  insn iterNext (iter : IterRef) (^err (exc : Value)) : Value
  /-- `iterNext`'s total form: a fault where `iterHasNext` does not hold. -/
  insn iterNextTotal (iter : IterRef) : Value
  /-- Make `iter` exhausted for good, in place: what `iterNext` does where it raises. -/
  insn iterExhaust (iter : IterRef) : Unit

  -- Tuples.

  /-- A tuple of `elems`, in order: a tuple display.  The tuple has no identity
  (`docs/PythonToDyn.md` §2): CPython may give one object for two displays with equal elements (its
  one empty tuple, or a display of constants that its compiler folds), so no module may rely on a
  tuple's identity. -/
  pure insn tupleNew (*elems : Value) : TupleRef
  /-- Whether `index` is in range for `tuple`: `-len(tuple) <= index < len(tuple)`.  An index
  past a C `Py_ssize_t` is out of range, and raises as a list's does. -/
  pure insn tupleIndexValid (tuple : TupleRef) (index : Int) : Bool
  /-- `tuple[index]`.  Raises `IndexError("tuple index out of range")` where `index` is not in
  range. -/
  reads insn tupleGet (tuple : TupleRef) (index : Int) (^err (exc : Value)) : Value
  /-- `tupleGet`'s total form: a fault where `index` is not in range. -/
  pure insn tupleGetTotal (tuple : TupleRef) (index : Int) : Value

  -- Comprehensions.

  /-- A list comprehension over a list, `[… for item in src …]`, as CPython 3.12 runs it: a new
  empty list, then `each` once per element of `src`, in order, with `out` the new list and
  `item` the element, as the list iterator walks `src`: the element at index `i` while `i` is
  less than the length `src` has at that step.  Returns the new list.  An exception `each`
  returns as `error` goes to `err`, and the list is dropped.  Unlike `py.listComp`, nothing else
  raises: neither `iter(src)` nor its `__next__` runs user code. -/
  insn listComp (src : ListRef) (&each (out : ListAcc) (item : Value) : raising Unit)
    (^err (exc : Value)) : ListRef
  /-- A dict comprehension over a list, `{… for item in src …}`: as `listComp`, building a new
  empty dict, with `out` the new dict.  Returns it, every key of which is exactly a `str`: only
  `compStore` adds to it, whose key is one. -/
  insn dictComp (src : ListRef) (&each (out : DictAcc) (item : Value) : raising Unit)
    (^err (exc : Value)) : DictRef
  /-- A comprehension's `for` clause after the first, over a list: `each` once per element of
  `src`, as `listComp` walks it, with no accumulator of its own.  An exception `each` returns as
  `error` goes to `err`; nothing else raises. -/
  insn compFor (src : ListRef) (&each (item : Value) : raising Unit) (^err (exc : Value)) : Unit
  /-- Runs `key`, then `value`, then stores the value under the key in `out`: CPython's `MAP_ADD`
  with a key that is exactly a `str`, whose hash and comparisons run no user code.  For a key
  already there, the dict keeps its first key object and position, and takes the new value.  An
  exception `key` or `value` returns goes to `err`; nothing else raises. -/
  insn compStore (out : DictAcc) (&key : raising String) (&value : raising Value)
    (^err (exc : Value)) : Unit

  -- Contract quantifiers.

  /-- Whether `body` returns `ok(true)` for every element of the list `list`: `py.allIn` over a
  list, by its reference.  It runs `body` on each element the list stores, in order, and does not
  stop at a `false`: if `body` returns an `error` for some element, it raises the error of the
  first such element, whatever the others give.  The collection's class is its type, so it raises
  nothing of its own.  Its row admits it in contracts only (`Rows`). -/
  reads insn listAll (list : ListRef) (&body (x : Value) : raising Bool) (^err (exc : Value)) : Bool

  -- Contract predicates: what a model's contract says of a value it takes or returns.

  /-- Whether `v` is an object that the call allocated: it exists in the state the call returns
  in, and did not in the state at the call.  An object is one Python's semantics keeps in its
  store, with an identity of its own, whether a call may change it or not, a `frozenset` or an
  instance whose class forbids writes included (`StrataPython/Dyn/Sem/Value.lean`); false for
  any other value, an exact `int`, `str` or `tuple` say, which Python may share or make anew, or
  a builtin, so a clause that calls a new tuple fresh is false.  Only an `ensures` clause applies
  it. -/
  reads insn isFresh (v : Value) : Bool
  /-- Whether `v` is an exception, or an object, itself no class, whose class a module defines
  or a model declares: not a builtin class's instance, such as a list, a dict or `object()`.  It
  reads the state: what an object is, and whether its class is a metaclass, are there. -/
  reads insn isInstanceObject (v : Value) : Bool
  /-- The class of the instance `obj`.  A fault where `obj` is not an instance object. -/
  reads insn instanceClass (obj : Value) : Value
  /-- Whether `v` is a class object: a builtin class, or a class the module or a model made,
  whatever its metaclass.  Not `typeIs(v, "type")`, which excludes a class whose metaclass is
  another, nor Python's `isinstance(v, type)`, which a `__class__` property can satisfy: it runs
  no user code.  It reads the state. -/
  reads insn isClass (v : Value) : Bool
  /-- Whether the initial heap holds the class `cls`, with the method resolution order `mro`,
  itself first, or with any if none is given, each named as a `ClassName`, a builtin's or a
  model's: a premise about the heap a function starts from, which no code of the module
  makes. -/
  reads insn isInitialClass (cls : String) (*mro : String) : Bool

  -- Exceptions.

  /-- A new exception of the builtin class `cls`, one of `PyCoreEnv.newErrorClasses`, whose
  state is its arguments, with the one argument `message`, its `__context__` the exception being
  handled: what Python raises with that message. -/
  reads insn newError (cls message : String) : Value
  /-- `except cls:` for the builtin exception class named `cls`, one of
  `PyCoreEnv.excMatchClasses`: whether `cls` is in the method resolution order of the class of
  the exception `exc`.  It runs no user code and does not raise: an `except` of a class that is
  not an exception class raises `TypeError`, which this operation does not model, so the
  specialiser selects it only for a class of `excMatchClasses`. -/
  reads insn excMatch (exc : Value) (cls : String) : Bool

  -- A policy, and a helper's coverage.

  /-- An obligation: `cond` must hold here, and `message` says what asks it, a policy or a
  helper's coverage of its cases.  Nothing established it: a run on which it does not hold is a
  finding.  It ends in the same failure as a downcast off its class, but a theorem about typed
  runs may not count it among the runs a well-defined module does not have. -/
  pure insn assert (cond : Bool) (message : String) : Unit
  end pyc

namespace PyCoreEnv

/-- The builtin classes `pyc.typeIs` names: those Core's values tell apart.  `type` is not one:
a class value does not say its metaclass. -/
@[expose] public def typeIsClasses : List String :=
  ["int", "bool", "NoneType", "str", "list", "tuple", "dict", "list_iterator"]

/-- A class as an operation names it, by a string constant: a builtin class by its `__name__`,
`"int"`, or a class a model declares by its module and name, `"botocore.client.EC2"`. -/
public inductive ClassName where
  | builtin (name : String)
  | model (module name : String)
deriving DecidableEq, Repr

/-- The parts of `s` between its dots.  It splits the characters, not the string, since
`String.splitOn`'s well-founded recursion does not reduce in the kernel; a test, not a proof,
checks that the parts are those of `s.splitOn "."`
(`StrataPythonTestExtra/PyCoreEnvClassNameTest.lean`). -/
@[expose] public def dotParts (s : String) : List String := (s.toList.splitOn '.').map String.ofList

/-- The class `s` names: a model's where it has a dot, its module before the last one, else a
builtin's; `none` where a dotted part is empty.  The kernel evaluates it in a module that also
imports the bodies of `List.splitOn` and `String.intercalate`
(`StrataPythonTest/Dyn/PyCoreEnvKernelTest.lean`). -/
@[expose] public def ClassName.parse (s : String) : Option ClassName :=
  let parts := dotParts s
  if parts.any (·.isEmpty) then none
  else match parts.reverse with
    | [name] => some (.builtin name)
    | name :: module => some (.model (".".intercalate module.reverse) name)
    | [] => none

/-- The classes an operation may name: any, or the builtin classes `builtins` by name and, if
`models`, any class a model declares, by a dotted name whose module is none of the
`reservedModules`.  That a dotted name designates a class some model declares is
a premise on the module's producer: the check has no model's declarations to resolve it
against, and a class test of a name that designates no class fails when it runs. -/
public inductive Classes where
  | any
  | among (builtins : List String) (models : Bool)

/-- The modules no model's class is in: `builtins`, whose classes go by their `__name__` alone,
and `pyhard`, which holds the markers. -/
@[expose] public def reservedModules : List String := ["builtins", "pyhard"]

/-- Whether `cls` names a class of `cs`: of a model, only by a dotted name outside the
`reservedModules`, whatever classes `cs` takes. -/
@[expose] public def Classes.takes (cs : Classes) (cls : String) : Bool :=
  match cs, ClassName.parse cls with
  | _, none => false
  | _, some (.model module _) =>
    !reservedModules.contains module && match cs with
      | .any => true
      | .among _ models => models
  | .any, some (.builtin _) => true
  | .among builtins _, some (.builtin name) => builtins.contains name

/-- The builtin class the name `name` designates as a `ClassName.builtin`: the builtin type of
that `__name__`, which is not always a name of `builtins` (`NoneType`, `list_iterator`). -/
@[expose] public def builtinNamed? (name : String) : Option Sem.Builtin :=
  Sem.Builtin.allConstants.find? fun b =>
    b.info.kind == .type && b.info.module == "builtins" && b.info.name == name

/-- The classes `pyc.typeIs` takes: one of `typeIsClasses`, or a model's. -/
@[expose] public def typeIsTakes : Classes := .among typeIsClasses true

/-- The builtin exception classes `pyc.newError` makes: those whose state is their arguments. -/
@[expose] public def newErrorClasses : List String :=
  ["Exception", "ArithmeticError", "LookupError", "TypeError", "ValueError", "KeyError",
   "IndexError", "ZeroDivisionError", "RuntimeError"]

/-- The builtin exception classes `pyc.excMatch` matches: its domain, which the specialiser
selects it within, the typed-module check admits, and the lowering's table takes.  `except` of
another class, which is not an exception class, raises `TypeError`. -/
@[expose] public def excMatchClasses : List String :=
  ["BaseException", "Exception", "ArithmeticError", "LookupError", "TypeError", "ValueError",
   "KeyError", "IndexError", "ZeroDivisionError", "RuntimeError", "StopIteration"]

end PyCoreEnv

end StrataPython.Dyn
