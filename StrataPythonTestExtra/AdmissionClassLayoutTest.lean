/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPythonTest.Util.Python

/-! # The class-creation rule against CPython 3.12

The rule `class-creation` models how CPython 3.12 combines the bases of a class
(`Admission.classWorld`): their duplicates, their C3 MRO and their instance layouts. This test takes
the classes whose layouts the rule models: the builtin exceptions of `Admission.builtinExceptions`,
`FrozenInstanceError`, `object`, the builtin collections of `Admission.builtinCollections`, a
program class without `__slots__`, one with `__slots__ = ("x",)`, and a subclass with
`__slots__ = ("x",)` of each builtin exception and of each builtin collection that takes one. It
also takes the typing aliases `List[int]`, `Dict[str, int]`, `Set[int]` and `Tuple[int, ...]`, which
stand for their origins and `Generic`, a program class `L(List[int])`, builtin types whose layouts
the rule doesn't model, among them `bool` and `range`, which may not be bases, and a program class
`I(int)`. For every class `X` of two of them as bases, and of three among a smaller set, once with
an empty body and once with `__slots__ = ("y",)`, CPython 3.12 creates `X` exactly when `classWorld`
gives it a world from the classes that `mroEntries` gives, if the rule models the layouts of all of
them. Otherwise `computed-base` rejects `X` (`BaseRef.unmodelledClasses`), and the test checks only
that CPython 3.12 fails when `classWorld` fails, and that `classWorld` fails when CPython 3.12 finds
a duplicate base or no consistent MRO.
-/

namespace StrataPython.AdmissionClassLayoutTest

open StrataPython (withPython)
open StrataPython.Admission

/-- The builtin types of the test whose layouts the rule doesn't model. -/
private meta def unmodelled : List String :=
  ["int", "float", "type", "bool", "range"]

/-- The builtin collections of the test whose subclasses take a nonempty `__slots__`. -/
private meta def slotted : List String :=
  builtinCollections.filter fun c => !varsizeCollections.contains s!"builtins.{c}"

/-- The classes of the test, by their names in the rule's worlds, with their worlds as bases. -/
private meta def atoms : List (String × BaseWorld) :=
  let base (b : BaseRef) : BaseWorld := (baseWorlds {} b).headD (.cls objectWorld)
  let world (b : BaseRef) : ClassWorld := match base b with
    | .cls w => w
    | .alias _ => objectWorld
  let ok (r : Except String ClassWorld) : BaseWorld := match r with
    | .ok w => .cls w
    | .error _ => .cls objectWorld
  let list := base (.member "typing" "List")
  (builtinExceptions.map fun e => (s!"builtins.{e}", base (.builtin e))) ++
  [("dataclasses.FrozenInstanceError", base (.member "dataclasses" "FrozenInstanceError")),
   ("builtins.object", .cls objectWorld),
   ("m:P", ok (classWorld "m:P" false [])),
   ("m:A", ok (classWorld "m:A" true []))] ++
  builtinExceptions.map (fun e => (s!"m:S_{e}", ok (classWorld s!"m:S_{e}" true [world (.builtin e)]))) ++
  builtinCollections.map (fun n => (s!"builtins.{n}", base (.builtin n))) ++
  slotted.map (fun c => (s!"m:S_{c}", ok (classWorld s!"m:S_{c}" true [world (.builtin c)]))) ++
  unmodelled.map (fun n => (s!"builtins.{n}", base (.builtin n))) ++
  [("m:I", ok (classWorld "m:I" false [world (.builtin "int")]))] ++
  typingAliasOrigins.map (fun (a, _) => (s!"typing.{a}", base (.member "typing" a))) ++
  [("m:L", ok (classWorld "m:L" false (mroEntries [list] [list])))]

/-- The classes of the test of three bases. -/
private meta def small : List String :=
  ["builtins.object", "builtins.BaseException", "builtins.Exception", "builtins.KeyError",
   "builtins.LookupError", "builtins.OSError", "builtins.FileNotFoundError",
   "builtins.StopIteration", "builtins.SystemExit", "m:P", "m:A", "m:S_StopIteration",
   "m:S_KeyError", "builtins.int", "builtins.list", "m:I", "typing.List", "typing.Dict", "m:L",
   "builtins.dict", "builtins.str", "m:S_list", "m:S_set"]

/-- The Python program that prints, for each class of bases that it reads from its input, one
per line, whether CPython creates it: `ok`, `mro` if it finds a duplicate base or no consistent
MRO, and `layout` for any other TypeError. A line that starts with `+` asks for a class with
`__slots__ = ("y",)`. -/
private meta def script : String := "
import builtins, dataclasses, sys, types, typing
pool = {}
for e in sys.argv[1].split(','):
    pool['builtins.' + e] = getattr(builtins, e)
    pool['m:S_' + e] = type('S_' + e, (getattr(builtins, e),), {'__slots__': ('x',)})
for n in sys.argv[2].split(','):
    pool['builtins.' + n] = getattr(builtins, n)
for n in sys.argv[3].split(','):
    pool['m:S_' + n] = type('S_' + n, (getattr(builtins, n),), {'__slots__': ('x',)})
pool['dataclasses.FrozenInstanceError'] = dataclasses.FrozenInstanceError
pool['builtins.object'] = object
pool['m:P'] = type('P', (), {})
pool['m:A'] = type('A', (), {'__slots__': ('x',)})
pool['m:I'] = type('I', (int,), {})
pool['typing.List'] = typing.List[int]
pool['typing.Dict'] = typing.Dict[str, int]
pool['typing.Set'] = typing.Set[int]
pool['typing.Tuple'] = typing.Tuple[int, ...]
pool['m:L'] = types.new_class('L', (typing.List[int],))
for line in sys.stdin.read().split():
    ns = {'__slots__': ('y',)} if line.startswith('+') else {}
    try:
        types.new_class('X', tuple(pool[n] for n in line.lstrip('+').split('|')), exec_body=lambda d: d.update(ns))
        print('ok')
    except TypeError as e:
        m = str(e)
        print('mro' if m.startswith('duplicate base class') or 'consistent method resolution' in m else 'layout')
"

#eval withPython fun pythonCmd => do
  let names := atoms.map (·.1)
  let pairs := names.flatMap fun a => names.map fun b => [a, b]
  let triples := small.flatMap fun a => small.flatMap fun b => small.map fun c => [a, b, c]
  let cases := (pairs ++ triples).flatMap fun bs => [(bs, false), (bs, true)]
  let child ← IO.Process.spawn {
    cmd := pythonCmd.toString, args := #["-c", script, ",".intercalate builtinExceptions,
      ",".intercalate (unmodelled ++ builtinCollections), ",".intercalate slotted]
    stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr ("\n".intercalate (cases.map fun (bs, slots) => (if slots then "+" else "") ++ "|".intercalate bs))
  stdin.flush
  let stdout ← IO.asTask child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let out ← IO.ofExcept stdout.get
  if code != 0 then throw <| IO.userError s!"AdmissionClassLayoutTest: Python failed: {stderr}"
  let verdicts := (out.trimAscii.toString.splitOn "\n").map (·.trimAscii.toString)
  if verdicts.length != cases.length then
    throw <| IO.userError s!"AdmissionClassLayoutTest: {verdicts.length} verdicts for {cases.length} classes"
  let worldOf (n : String) : BaseWorld := ((atoms.find? (·.1 == n)).map (·.2)).getD (.cls objectWorld)
  let differ := (cases.zip verdicts).filter fun ((bases, slots), v) =>
    let worlds := mroEntries (bases.map worldOf) (bases.map worldOf)
    let fails := (classWorld "m:X" slots worlds) matches .error _
    if worlds.all (·.solidMro.isSome) then fails != (v != "ok")
    else (fails && v == "ok") || (!fails && v == "mro")
  if !differ.isEmpty then
    for ((bases, slots), v) in differ.take 10 do
      IO.println s!"class X({", ".intercalate bases}){if slots then " with __slots__" else ""}: CPython {v}, the rule disagrees"
    throw <| IO.userError s!"AdmissionClassLayoutTest: {differ.length} of {cases.length} classes differ"
  let fails := (verdicts.filter (· != "ok")).length
  IO.println s!"AdmissionClassLayoutTest: {cases.length}/{cases.length} classes agree with CPython 3.12, which fails to create {fails} of them"

end StrataPython.AdmissionClassLayoutTest
