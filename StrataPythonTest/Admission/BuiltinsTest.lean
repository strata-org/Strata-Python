/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Builtins
public import StrataPython.Admission.PyLateV0.Rules.Builtins
public import StrataPython.Admission.PyLateV0.Transfers.Calls
public import StrataPython.Admission.PyLateV0.Syntax.Check
meta import StrataPython.Admission.Builtins
meta import StrataPython.Admission.PyLateV0.Rules.Builtins
meta import StrataPython.Admission.PyLateV0.Transfers.Calls
meta import StrataPython.Admission.PyLateV0.Syntax.Check

/-! # Tests that tie the admission pass's list of builtins to its sources

Each entry whose source is one of PyLate v0's tables is in that table: a rule of `builtinRuleSet`
with the same signature, an exception class that `builtinExceptionRule` builds, a property that
`builtinProperty` reads, an attribute that `exceptionAttrsOf` lists, a class of `reservedNames`,
or a member of `typingWhitelist`. The list's functions and classes, `admittedBuiltins`, are
PyLate v0's builtins and those of the restrictions' rows that no by-design rule rejects, and every
entry's result types are in `baseTypeSet`.
-/

namespace StrataPython.Admission.BuiltinsTest

open StrataPython.Admission
open StrataPython.Admission.PyLateV0
open StrataPython.Admission.PyLateV0.RuleDriven

/-- PyLate v0's builtin rules, by their keys, e.g. `list.append` or `len`. -/
private def pyLateRules : List (String × Admission.CallSignature) :=
  builtinRuleSet.rules.map fun r => (r.key.render, ofPyLate r.callable.signature)

-- Each method, function and class from `builtinRuleSet` has its rule there, from which the list
-- takes its signature (`pyLateSignature?`).
#guard methodEntries.all fun m =>
  m.source != .builtinRuleSet || (pyLateSignature? (pyLateKey m.owner m.name)).isSome
#guard (admittedFunctions ++ admittedCallableClasses).all fun c =>
  c.source != .builtinRuleSet || (pyLateSignature? c.name).isSome
-- The list holds every method rule of `builtinRuleSet`.
#guard pyLateRules.all fun (k, _) =>
  !k.contains '.' || admittedMethods.any fun m => pyLateKey m.owner m.name == k

-- Each exception class's constructor has the signature of `builtinExceptionRule`.
#guard admittedCallableClasses.all fun c =>
  c.source != .builtinExceptionRule ||
    (c.signatures == [ofPyLate (Calls.builtinExceptionRule c.name).signature] &&
      builtinExcs.contains c.name)

-- Each property from `builtinProperty` is one that PyLate v0 reads, on its owner's tag.
#guard admittedDataAttrs.all fun a =>
  a.source != .builtinProperty ||
    ((builtinTypeTag? a.owner).bind (builtinProperty · a.name)).isSome
/-- The key in `cpythonInventory` of the exception class that PyLate v0 calls `e`: PyLate v0 names
`dataclasses.FrozenInstanceError` without its module. -/
private def excKey (e : String) : String :=
  if e == "FrozenInstanceError" then "dataclasses.FrozenInstanceError" else e

-- Each exception attribute is one that `exceptionAttrsOf` lists for a class that CPython's MRO
-- gives it at the entry's owner, and each name that `exceptionAttrsOf` lists has its entry, but
-- those of `membersWithoutBody`.
#guard (admittedDataAttrs.map (fun a => (a.owner, a.name, a.source)) ++
    admittedMethods.map (fun m => (m.owner, m.name, m.source))).all fun (o, n, src) =>
  src != .exceptionAttrsOf ||
    builtinExcs.any fun e => (exceptionAttrsOf e).contains n && inventoryOwner? (excKey e) n == some o
#guard builtinExcs.all fun e => (exceptionAttrsOf e).all fun n =>
  match inventoryOwner? (excKey e) n with
  | some o => isListedMember o n || membersWithoutBody.contains (o, n)
  | none => false

-- The classes that are admitted only as types are PyLate v0's reserved names, a builtin of a
-- restriction's row, or an exception class of PyLate v0.
#guard typeOnlyClasses.all fun (n, src) => match src with
  | .reservedNames => reservedNames.contains n
  | .restriction row => restrictionBuiltins.contains (n, row)
  | .builtinExceptionRule => builtinExcs.contains n
  | _ => false
-- `typing`'s members are those of `typingWhitelist` that CPython 3.12 has.
#guard ((stdlibMembers.lookup "typing").getD []).all fun (n, src) =>
  src == .typingWhitelist && typingWhitelist.contains n
#guard typingWhitelist.all fun n =>
  n == "ReadOnly" || ((stdlibMembers.lookup "typing").getD []).any (·.1 == n)
-- The modules that the pass admits without a model are `typing` and `dataclasses`.
#guard admittedModules == [
  ("typing", ["TypedDict", "Optional", "List", "Dict", "Set", "Tuple", "Union", "Literal",
    "Annotated", "Required", "NotRequired", "Any", "Never", "NoReturn"]),
  ("dataclasses", ["dataclass", "FrozenInstanceError"])]

-- The list's functions and classes are PyLate v0's builtins and those of the restrictions' rows,
-- except those that a by-design rule rejects and those that the Python semantics has no body for
-- yet, each once.
#guard admittedBuiltins.all fun b =>
  (pyLateBuiltins.contains b || restrictionBuiltins.any (·.1 == b)) && (builtinDenied b).isNone
#guard (pyLateBuiltins ++ restrictionBuiltins.map (·.1)).all fun b =>
  (builtinDenied b).isSome || admittedBuiltins.contains b || builtinsWithoutBody.contains b
-- The builtins and the members that the semantics has no body for are rejected as not yet, and the
-- list holds none of them.
#guard builtinsWithoutBody.all notYetBuiltins.contains
#guard membersWithoutBody.all fun (o, n) => !isListedMember o n
#guard admittedBuiltins.eraseDups.length == admittedBuiltins.length

-- Each method's kind is CPython 3.12's (`cpythonMethodKinds`): a class method or a static method
-- there, an instance method otherwise.
#guard admittedMethods.all fun m =>
  let kind := ((cpythonMethodKinds.find? fun (o, n, _) => o == m.owner && n == m.name).map
    (·.2.2)).getD "instance"
  kind == match m.kind with
    | .inst => "instance"
    | .classMethod => "classmethod"
    | .staticMethod => "staticmethod"
-- No key is both a method and a data attribute.
#guard admittedDataAttrs.all fun a => !listedMethods.contains (a.owner, a.name)
-- The callables of `sys` and `json` are members that the pass admits.
#guard stdlibCallables.all fun e =>
  e.source == .model e.module && ((stdlibMembers.lookup e.module).getD []).any (·.1 == e.name)

-- Each entry's owner is a class that CPython 3.12 gives the name to, and each entry's results
-- are types of `baseTypeSet`.
#guard admittedMethods.all fun m =>
  m.owner == "property" || cpythonInventory.any fun (t, _) => inventoryOwner? t m.name == some m.owner
#guard admittedDataAttrs.all fun a =>
  cpythonInventory.any fun (t, _) => inventoryOwner? t a.name == some a.owner
#guard
  let results := (admittedFunctions ++ admittedCallableClasses).flatMap (·.results) ++
    admittedMethods.flatMap (·.results) ++ admittedDataAttrs.flatMap (·.results) ++
    stdlibCallables.flatMap (·.results)
  results.all baseTypeSet.contains

/-! ## Signatures -/

-- `len(xs)` binds `len`, and `len()` and `len(xs, ys)` don't.
#guard (sig [po "object"]).binds 1 false []
#guard !(sig [po "object"]).binds 0 false []
#guard !(sig [po "object"]).binds 2 false []
-- A positional-only parameter can't be passed by keyword, unless `**kwargs` takes the keyword.
#guard !(sig [po "object"]).binds 0 false [some "object"]
#guard !(sig [po "a"] (varKw := true)).binds 0 false [some "a"]
#guard (sig [po "a"] (varKw := true)).binds 1 false [some "a"]
-- `sorted(xs, key=f, reverse=True)` binds; `sorted(xs, f)` doesn't.
#guard (sig [po "iterable", koOpt "key", koOpt "reverse"]).binds 1 false [some "key", some "reverse"]
#guard !(sig [po "iterable", koOpt "key", koOpt "reverse"]).binds 2 false []
-- A keyword that the signature lacks needs `**kwargs`, and a keyword that a positional argument
-- fills is a duplicate.
#guard !(sig [pkOpt "start"]).binds 0 false [some "stop"]
#guard (sig [pkOpt "start"] (varKw := true)).binds 0 false [some "stop"]
#guard !(sig [pk "iterable", pkOpt "start"]).binds 1 false [some "iterable"]
#guard (sig [pk "iterable", pkOpt "start"]).binds 0 false [some "iterable", some "start"]
-- `**` may hold any name, and a starred argument any number of values.
#guard !(sig [] (varPos := true) (varKw := true)).binds 0 false [none]
#guard (sig [koOpt "sep"] (varPos := true)).binds 0 true [some "sep"]
#guard !(sig [po "a", poOpt "b"]).binds 1 true []
#guard !(sig [po "a"] (varPos := true)).binds 0 true []
#guard (sig [po "a", poOpt "b"] (varPos := true)).binds 1 true []
-- A name that two keywords give is a TypeError, e.g. `sorted(xs, key=f, **{"key": g})`.
#guard !(sig [po "iterable", koOpt "key", koOpt "reverse"]).binds 1 false [some "key", some "key"]
#guard !(sig [] (varKw := true)).binds 0 false [some "a", some "a"]

end StrataPython.Admission.BuiltinsTest
