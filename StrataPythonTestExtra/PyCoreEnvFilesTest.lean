/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Dyn.PyCoreEnv.Typed
meta import StrataDyn.DDM
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF
meta import StrataPythonTest.Dyn.TestUtil

/-! # The typed Python environment's files

In `StrataPythonTest/Dyn/pycore_env/`: the README's table of the operations is the rows' ledger
(`PyCoreEnv.Rows.ledger`); `poisoned.pycore.dyn`, with one site per way of not being typed in
each function and ghost, is refused at each of them; and `typed.pycore.dyn` holds a twin of each
of those, of the same name, with that site made typed, and a ghost and a frame that apply an
operation of `Py`'s without a row, and is accepted.  With helpers designated in
`typed.pycore.dyn`, the check returns the module with those helpers, or refuses each helper that
may not be one, beside an accepted set (`helperCases`).
Both modules read and print back as written.  Here rather than in `StrataPythonTest/`, so that a
change to a file alone runs the test again. -/

namespace StrataPython.PyCoreEnvFilesTest

open Strata.Dyn
open StrataPython.Dyn
open StrataPython.Dyn.PyCoreEnv
open StrataPython.Dyn.TestUtil (firstDiff)

private meta def dir : System.FilePath := "StrataPythonTest" / "Dyn" / "pycore_env"

/-- The sites `poisoned.pycore.dyn` is refused at, by function or ghost, label and position: a
ghost's invariant and a function's body that speak of the state a call returns in, as does an
extern function's precondition, a body that applies a dispatching operation, one that calls a
value, a precondition that applies one, another that applies the generic quantifier, a body that
applies the string-literal test or the list quantifier, which only a contract may, a
postcondition that speaks of the heap a function starts from, a class test of a class named by a
parameter, an exception of a class that is not one, a match of a class that is not one, a
class test of a builtin class that `pyc.typeIs` does not name, one of a builtin class by a
dotted name in `builtins`, which only its `__name__` names, or of a name in the marker module
`pyhard`, where its twin names a model's class, a dispatching operation in a
comprehension's element and an operation without a row in a precondition's quantifier, a
predicate of the returning state in a postcondition's `old`, which runs in the state at the
call, a premise about the initial heap whose class a parameter names, or of a name that is none,
or of a builtin class by a dotted name, as the class or in its order, where the twins name it by
its `__name__`,
a `py.popExcept` of a parameter rather than of what `py.pushExcInfo` returned, as its twin
does, a `py.pushExcInfo` and a `py.completionRaise` of a boxed `int`, where their twins take
the exception a catch block received, a push of a catch block's parameter that a jump passes
a value that is no exception, where its twin's jump passes `pyc.newError`'s, a `py.pushPending`
of a completion no completion operation made, where its twin takes what completion operations
made, a `base.error` of a boxed `int`, where its twin's is `pyc.newError`'s, a push of the error
of an outcome that a call and a parameter of the function reach, where in its twin a call and a
`base.error` do, a return of an outcome parameter, where its twin returns a call's, a push of
what the ok successor of a call's case passes, where its twin pushes what its error successor
passes, a push of what `py.Completion.case` passes for a completion no completion operation made,
or of a return completion's value, where the twins push a raise completion's exception, an
extern function's postcondition whose `old` returns an outcome parameter of the function, where
its twin's returns `base.ok`'s, a case of an outcome of outcomes that returns its ok
successor's value directly, where its twin's successors return outcomes they make, and a push of
a boxed `int` before a push and a pop of an exception, a push of a parameter, a push of what a
cell holds after an `int` overwrote the exception in it, and a `base.error` of a parameter, where
the twins push and raise `pyc.newError`'s, a string literal that Core's strings hold no value
of, where its twin's is one they do, and a code constant stored in a cell, where its twin's is only
called.  Beside them, a list comprehension whose element is
appended twice, and a dict comprehension whose later `for` clause stores twice, break their
shape (`poisonedShapes`), where their twins append and store once.  The typed
module also returns two values that are no
outcomes, from a precondition that returns its function's `base.Bool` parameter and from a
`base.Bool` function whose case returns its ok successor's value directly. -/
private meta def poisonedSites : List (String × String × Nat × Refusal) :=
  [("last", "inv.0", 0, .notAdmitted isFresh.name .ensures),
   ("gcd", "body.0", 0, .noRow Py.mod.name),
   ("indirect", "entry.0", 0, .indirectCall),
   ("fresh", "entry.0", 0, .notAdmitted isFresh.name .ensures),
   ("model", "pre0.entry", 0, .notAdmitted isFresh.name .ensures),
   ("addPre", "pre0.entry", 0, .noRow Py.add.name),
   ("allPre", "pre0.entry", 0, .noRow Py.allIn.name),
   ("oneOf", "entry.0", 1, .notAdmitted Py.strIsOneOf.name .contracts),
   ("quantify", "entry.0", 0, .notAdmitted listAll.name .contracts),
   ("later", "post0.entry", 1, .notAdmitted isInitialClass.name .requires),
   ("classOf", "entry.0", 0, .classNotLiteral typeIs.name),
   ("listError", "entry.0", 2, .unsupportedClass newError.name "list"),
   ("catchInt", "entry.0", 1, .unsupportedClass excMatch.name "int"),
   ("floatOf", "entry.0", 1, .unsupportedClass typeIs.name "float"),
   ("builtinsOf", "entry.0", 1, .unsupportedClass typeIs.name "builtins.int"),
   ("markerOf", "entry.0", 1, .unsupportedClass typeIs.name "pyhard.OLD"),
   ("nestedBody", "elt.0", 0, .noRow Py.add.name),
   ("oldPost", "post0.old", 0, .notAdmitted isFresh.name .ensures),
   ("nestedPre", "pre0.element", 0, .noRow Py.isDefined.name),
   ("initialOf", "pre0.entry", 0, .classNotLiteral isInitialClass.name),
   ("initialBlank", "pre0.entry", 2, .unsupportedClass isInitialClass.name ""),
   ("initialBuiltins", "pre0.entry", 1, .unsupportedClass isInitialClass.name "builtins.int"),
   ("initialMroBuiltins", "pre0.entry", 2, .unsupportedClass isInitialClass.name "builtins.object"),
   ("junkPop", "entry.0", 0, .popNotPushed),
   ("boxedPush", "entry.0", 1, .notCaught Py.pushExcInfo.name),
   ("boxedRaise", "entry.0", 1, .notCaught Py.Completion.completionRaise.name),
   ("mixedCatch", "catch.0", 0, .notCaught Py.pushExcInfo.name),
   ("pendingParam", "entry.0", 0, .pendingNotMade),
   ("boxedError", "entry.0", 1, .notCaught Base.Except.error.name),
   ("outcomeParam", "catch.0", 0, .notCaught Py.pushExcInfo.name),
   ("returnParam", "entry.0", 0, .returnNotMade),
   ("okPush", "done.0", 0, .notCaught Py.pushExcInfo.name),
   ("raiseParam", "raised.0", 0, .notCaught Py.pushExcInfo.name),
   ("returnPush", "ret.0", 0, .notCaught Py.pushExcInfo.name),
   ("formalReturn", "post0.old", 0, .returnNotMade),
   ("payloadReturn", "entry.0", 0, .returnNotMade),
   ("savedPush", "entry.0", 2, .notCaught Py.pushExcInfo.name),
   ("formalPush", "entry.0", 0, .notCaught Py.pushExcInfo.name),
   ("reloadPush", "entry.0", 8, .notCaught Py.pushExcInfo.name),
   ("formalError", "entry.0", 0, .notCaught Base.Except.error.name),
   ("wideString", "entry.0", 0, .unheldString),
   ("heldCode", "entry.0", 1, .codeNotCallee),
   -- No row: a typed body raises through no `py.requireDefined`, whatever class it names.
   ("unboundLocal", "entry.0", 3, .noRow Py.requireDefined.name),
   ("dictUnbound", "entry.0", 3, .noRow Py.requireDefined.name)]

/-- The functions of `poisoned.pycore.dyn` whose comprehensions break their shape, after the
functions with refused sites, with the first rule the check names. -/
private meta def poisonedShapes : List (String × String) :=
  [("appends", "in poisoned.appends: the region each.0 of pyc.listComp applies 2 continuations, \
    not one (S3)"),
   ("storeFor", "in poisoned.storeFor: the region each.1 of pyc.compFor applies 2 continuations, \
    not one (S3)")]

/-- The helpers of `typed.pycore.dyn` each set designates, and what is refused, if anything.
Accepted: none; a function a non-helper calls; a chain of two helpers from a non-helper, and its
second alone; a function without a frame.  Refused: a function reached only from a helper and
one reached by none; an extern function without a contract, one with a body and a contract, one
with an empty frame, each called from a non-helper, beside the accepted one with a body and
neither; a helper that calls itself; two
helpers that call each other, beside one of them alone, which a non-helper calls; and a name of
no function. -/
private meta def helperCases : List (List String × List (String × HelperRefusal)) :=
  [([], []),
   (["callee"], []),
   (["hop1", "hop2"], []),
   (["hop2"], []),
   (["unframed"], []),
   (["pong"], []),
   (["callee", "indirect"], [("callee", .unreached), ("indirect", .unreached)]),
   (["bare"], [("bare", .extern)]),
   (["oneOf"], [("oneOf", .contract)]),
   (["framed"], [("framed", .contract)]),
   (["loop"], [("loop", .recursive)]),
   (["ping", "pong"], [("ping", .recursive), ("pong", .recursive)]),
   (["nothing"], [("nothing", .notFunction)])]

/-- The module `name`, if its file reads and prints back as written. -/
private meta def readModule (name : String) : IO (Except String (Module PyCoreEnv.env Info)) := do
  let path := dir / s!"{name}.pycore.dyn"
  let text ← IO.FS.readFile path
  match ← Module.read PyCoreEnv.env text path.toString with
  | .error e => return .error s!"{path}: does not read:\n{e}"
  | .ok m =>
    if let some d := firstDiff (m.format {} ++ "\n") text then
      return .error s!"{path}: prints back differently at {d}"
    return .ok m

/-- The function `s` of the module `name`. -/
private meta def named (name s : String) : Name := .str (.str .base name) s

/-- The names `ns`, in their order. -/
private meta def sorted (ns : List Name) : List Name := ns.mergeSort fun a b => (compare a b).isLE

/-- What `Checked.check` refuses, sorted: each site by function, label, position and why, each
function whose comprehensions break their shape by name and message, and each helper by name
and why. -/
private abbrev Refusals :=
  List (String × String × Nat × Refusal) × List (String × String) × List (String × HelperRefusal)

/-- What `Checked.check` makes of `m` with the helpers `helpers` of the module `name`: the
helpers of the checked module it returns, by their full names, or what it refuses. -/
private meta def check (name : String) (m : Module PyCoreEnv.env Info) (helpers : List String) :
    Except Refusals (List Name) :=
  let short (n : Name) := match n with | .str _ s => s | n => Build.nameText n
  match Checked.check m (.ofList (helpers.map (named name))) with
  | .ok c => .ok (sorted c.helpers.toList)
  | .error rs => .error
    (rs.filterMap fun | .site s => some (short s.func, Build.nameText s.point.label.name,
        s.point.count, s.why) | _ => none,
     rs.filterMap fun | .shape f msg => some (short f, msg) | _ => none,
     rs.filterMap fun | .helper n why => some (short n, why) | _ => none)

#eval show IO Unit from do
  let mut failures : Array String := #[]
  let readme ← IO.FS.readFile (dir / "README.md")
  unless (readme.splitOn PyCoreEnv.Rows.ledger).length > 1 do
    failures := failures.push "pycore_env/README.md: its table of the operations is not PyCoreEnv.Rows.ledger"
  match ← readModule "poisoned", ← readModule "typed" with
  | .error e, _ | _, .error e => failures := failures.push e
  | .ok poisoned, .ok typed =>
    match check "poisoned" poisoned [] with
    | .error (sites, shapes, []) =>
      unless sites == poisonedSites do
        failures := failures.push s!"poisoned.pycore.dyn: refused at {repr sites}"
      unless shapes == poisonedShapes do
        failures := failures.push s!"poisoned.pycore.dyn: shapes refused {repr shapes}"
    | .error (_, _, helpers) => failures := failures.push s!"poisoned.pycore.dyn: helpers refused {repr helpers}"
    | .ok _ => failures := failures.push "poisoned.pycore.dyn: accepted"
    -- Each function and ghost of the poisoned module has one refused site or shape, and a typed
    -- twin.
    let names (m : Module PyCoreEnv.env Info) : List String :=
      (m.raw.ghosts.toList.map (·.name) ++ m.raw.funcs.toList.map (·.name)).map fun
        | .str _ s => s
        | n => Build.nameText n
    unless names poisoned == poisonedSites.map (·.1) ++ poisonedShapes.map (·.1) do
      failures := failures.push s!"poisoned.pycore.dyn: not one site per function: {names poisoned}"
    for n in names poisoned do
      unless (names typed).contains n do failures := failures.push s!"typed.pycore.dyn: no twin of {n}"
    for (helpers, want) in helperCases do
      match check "typed" typed helpers, want with
      | .ok got, [] =>
        unless got == sorted (helpers.map (named "typed")) do
          failures := failures.push s!"typed.pycore.dyn with helpers {helpers}: checked with helpers {got.map (·.escaped)}"
      | .error ([], [], got), _ :: _ =>
        unless got == want do
          failures := failures.push s!"typed.pycore.dyn with helpers {helpers}: helpers refused {repr got}"
      | .ok _, _ => failures := failures.push s!"typed.pycore.dyn with helpers {helpers}: accepted"
      | .error (sites, shapes, got), _ =>
        failures := failures.push s!"typed.pycore.dyn with helpers {helpers}: sites refused {repr sites}, shapes {repr shapes}, helpers {repr got}"
  IO.println s!"PyCoreEnvFilesTest: {if failures.isEmpty then "pass" else "FAIL"}"
  unless failures.isEmpty do
    for f in failures do IO.println f
    throw <| IO.userError s!"PyCoreEnvFilesTest: {failures.size} failure(s)"

-- A join that one edge passes the seed and another a parameter holds no seed's value, however
-- often the seed is given (`flowValues`).
#eval show IO Unit from do
  let text := "module p {\n" ++
    "  func @p.f(%a.0 : py.Value, %b.0 : py.Value, %c.0 : base.Bool) -> py.Value {\n" ++
    "    entry.0(%a.0 : py.Value, %b.0 : py.Value, %c.0 : base.Bool):\n" ++
    "      branch(%c.0) ^join.0(%a.0) ^join.0(%b.0)\n    join.0(%j.0 : py.Value):\n      ret(%j.0)\n  }\n}"
  let m ← match ← Module.read PyCoreEnv.env text "p" with
    | .ok m => pure m
    | .error e => throw <| IO.userError s!"the join's module does not read:\n{e}"
  let some f := m.raw.funcs[0]? | throw <| IO.userError "the join's module has no function"
  let (some a, some j) := (f.params[0]?, (f.blocks[1]?.bind (·.params[0]?)))
    | throw <| IO.userError "the join's function has no seed or no join"
  for made in [[a.id], [a.id, a.id]] do
    if (flowValues (funcBlocks f) made fun _ => false).contains j.id then
      throw <| IO.userError
        s!"flowValues: the join holds the seed's value, seeded {made.length} time(s)"

end StrataPython.PyCoreEnvFilesTest
