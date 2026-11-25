/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.Env
meta import StrataDyn.Attr
meta import StrataDyn.IR
meta import StrataDyn.Env
meta import StrataDyn.Env.Raw
meta import StrataDyn.Env.WF
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # Tests of the facts that the admission pass hands to the translator

For each test in `StrataPythonTest/Admission/facts_tests/`, a `.py` file or a directory whose
`.py` files are the modules of one program, the admission pass checks the program, and the
translator translates each module with the module's facts. The test passes when the program is
admitted, when the attributes that the facts put on the module's functions and instructions
equal `NAME.expected.facts`, and when CPython 3.12 agrees with every hint: each value that an
expression with `py.hint.tags` produces has one of its tags, and each `py.hint.mro` is the class's
`__mro__` (`StrataPythonTest/Admission/facts_check.py`). Every test must have a golden; set
`ADMISSION_UPDATE=1` to rewrite them.
-/

namespace StrataPython.AdmissionFactsTest

open Strata.Dyn
open StrataPython.Dyn
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython firstDiff)

private meta def root : System.FilePath := "StrataPythonTest" / "Admission"

private meta def testDir : System.FilePath := root / "facts_tests"

private meta def goldenSuffix : String := ".expected.facts"

private meta def parse (pythonCmd tmpDir pyFile : System.FilePath) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) := do
  let ionPath ← compilePython pythonCmd pyFile tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .ok stmts => pure stmts
  | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"

private meta def nameText : Name → String
  | .base => "_"
  | .str .base s => s
  | .num .base i => toString i
  | .str p s => s!"{nameText p}.{s}"
  | .num p i => s!"{nameText p}.{i}"

private meta partial def valueText : AttrValue → String
  | .const (.str s) => s!"\"{s}\""
  | .const (.int i) => toString i
  | .const (.bool b) => toString b
  | .const _ => "?"
  | .list vs => "[" ++ ", ".intercalate (vs.toList.map valueText) ++ "]"
  | .record fs => "{" ++ ", ".intercalate (fs.toList.map fun (k, v) =>
      s!"{nameText k} = {valueText v}") ++ "}"

/-- The attributes whose keys start with `py.hint`, or are `py.admission`: those that facts give. -/
private meta def factAttrs (as : Array Attr) : Array Attr :=
  as.filter fun (k, _) =>
    let t := nameText k
    t == "py.admission" || t.startsWith "py.hint"

private meta def snippet (source : String) (r : StrataDDM.SourceRange) : String :=
  (String.Pos.Raw.extract source r.start r.stop).replace "\n" " "

private meta partial def instrLines (source : String) (fn : String)
    (instrs : Array (Instruction Py.env Info)) : Array String :=
  instrs.flatMap fun i =>
    let (info, op, regions) := match i with
      | .const info _ _ => (info, "const", #[])
      | .apply info _ r _ _ _ regions => (info, nameText r.name, regions)
    let own := (factAttrs info.attrs).map fun (k, v) =>
      s!"  {fn}: `{snippet source info.range}` {op}: {nameText k} = {valueText v}"
    own ++ regions.flatMap fun rg => rg.blocks.flatMap fun b => instrLines source fn b.instrs

/-- The facts that `m`'s translation carries, one per line. -/
private meta def factLines (source : String) (m : Module Py.env Info) : Array String :=
  m.raw.funcs.flatMap fun fn =>
    let name := nameText fn.name
    let own := (factAttrs fn.info.attrs).map fun (k, v) => s!"  {name}: {nameText k} = {valueText v}"
    own ++ fn.blocks.flatMap fun b => instrLines source name b.instrs

/-- The facts table of one module as `facts_check.py` reads it. -/
private meta def checkJson (facts : StrataPython.Dyn.Facts) : String :=
  let tags := facts.exprs.toList.filterMap fun ((start, stop, _), attrs) =>
    attrs.findSome? fun (k, v) => match nameText k, v with
      | "py.hint.tags", .list ts =>
        some s!"[{start}, {stop}, [{", ".intercalate (ts.toList.map valueText)}]]"
      | _, _ => none
  let mros := facts.classes.toList.filterMap fun (_, attrs) =>
    attrs.findSome? fun (k, v) => match nameText k, v with
      | "py.hint.mro", .list (ns : Array AttrValue) =>
        ns[0]?.map fun n => s!"[{valueText n}, [{", ".intercalate (ns.toList.map valueText)}]]"
      | _, _ => none
  s!"\{\"tags\": [{", ".intercalate tags}], \"mro\": [{", ".intercalate mros}]}"

/-- Run one test: `none` if it passes, the failure otherwise. -/
private meta def runCase (pythonCmd tmpDir : System.FilePath) (update : Bool)
    (entry : System.FilePath) : IO (Option String) := do
  let name := (entry.fileStem.getD entry.toString)
  let isDir ← entry.isDir
  let files ← if isDir then
      pure ((← entry.walkDir).filter (·.extension == some "py") |>.qsort (·.toString < ·.toString))
    else pure #[entry]
  let mut modules : Array StrataPython.Admission.Module := #[]
  for (f, i) in files.zipIdx do
    let fileTmp := tmpDir / name / toString i
    IO.FS.createDirAll fileTmp
    let modName := if isDir then (f.fileStem.getD "") else name
    modules := modules.push
      { name := modName, stmts := ← parse pythonCmd fileTmp f, source := ← IO.FS.readFile f }
  let verdict := StrataPython.Admission.check modules
  unless verdict.admitted do
    return some s!"{name}: rejected: {", ".intercalate (verdict.rejections.toList.map (·.rule.id))}"
  -- The admission pass runs PyLate v0 without keeping its point states; a run that keeps them
  -- must give the same facts.
  let kept := StrataPython.Admission.check modules (keepStates := true)
  let mut lines : Array String := #[]
  for (m, f) in modules.zip files do
    let facts := ((verdict.facts.find? (·.1 == m.name)).map (·.2)).getD {}
    let result := StrataPython.Dyn.PyTranslate.translate m.name m.stmts facts
    let keptFacts := ((kept.facts.find? (·.1 == m.name)).map (·.2)).getD {}
    let keptResult := StrataPython.Dyn.PyTranslate.translate m.name m.stmts keptFacts
    if factLines m.source keptResult.module != factLines m.source result.module ||
        checkJson keptFacts != checkJson facts then
      return some s!"{name}: the facts of {m.name} differ when PyLate v0 keeps its states"
    lines := (lines.push s!"module {m.name}") ++ factLines m.source result.module
    -- CPython checks the facts table itself, whether or not an instruction got each fact.
    let jsonFile := tmpDir / name / s!"{m.name}.facts.json"
    IO.FS.writeFile jsonFile (checkJson facts)
    let args := #[(root / "facts_check.py").toString, f.toString, jsonFile.toString]
    let out ← IO.Process.output { cmd := pythonCmd.toString, args }
    if out.exitCode != 0 then
      return some s!"{name}: CPython disagrees with a fact of {m.name}: {out.stdout}{out.stderr}"
  let dump := "\n".intercalate lines.toList ++ "\n"
  let golden := testDir / s!"{name}{goldenSuffix}"
  if update then
    IO.FS.writeFile golden dump
  else if !(← golden.pathExists) then
    return some s!"{name}: missing {golden}"
  else if let some d := firstDiff dump (← IO.FS.readFile golden) then
    return some s!"{name}: differs from {golden} at {d}"
  return none

/- A fact at every call, comparison, `and`/`or` and conditional expression of
`facts_placement.py` lands only where the expression's value is an instruction's result: on the
call and the plain comparison, and not on the chained comparison, `and` or `x if c else y`,
whose values are block parameters. A fact under an expression's range but another `ast` class
lands nowhere. -/
#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let file := root / "facts_placement.py"
  let source ← IO.FS.readFile file
  let stmts ← parse pythonCmd tmpDir file
  let tag : Array Attr := #[(Facts.key ["hint", "tags"], .list #[.const (.str "test")])]
  -- Each expression also gets a tag under its range and another class, which no expression of
  -- that range takes.
  let exprs := (StrataPython.AstWalk.nodes stmts).foldl (init := {}) fun
    (acc : Std.HashMap (Nat × Nat × String) (Array Attr)) n => match n with
    | .expr e =>
      let r := (e.ann.start.byteIdx, e.ann.stop.byteIdx)
      let acc := acc.insert (r.1, r.2, if Shape.exprKind e == "Lambda" then "Name" else "Lambda") tag
      if ["Call", "Compare", "BoolOp", "IfExp"].contains (Shape.exprKind e) then
        acc.insert (r.1, r.2, Shape.exprKind e) tag
      else acc
    | .stmt _ => acc
  let result := PyTranslate.translate "facts_placement" stmts { exprs }
  let placed := (factLines source result.module).toList.filterMap fun l =>
    match l.splitOn "`" with
    | _ :: text :: _ => some text
    | _ => none
  let expected := ["len([b])", "b < 3"]
  unless placed == expected do
    throw <| IO.userError s!"facts_placement: facts placed on {placed}, expected {expected}"

/- `facts_regions.py` has five loop invariants, with `OLD`, quantifiers over a list and a dict
view, `isinstance` and `len`. A fact at every expression inside their lambdas lands on no value:
their regions compute those expressions at the loop's head and in the state at the function's
entry. Facts at the other expressions land on the values that `expected` lists. The translation
must give no diagnostic, so that every invariant is lowered. -/
#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let file := root / "facts_regions.py"
  let source ← IO.FS.readFile file
  let stmts ← parse pythonCmd tmpDir file
  let nodes := StrataPython.AstWalk.nodes stmts
  let lambdas := nodes.filterMap fun
    | .expr e@(.Lambda ..) => some e.ann
    | _ => none
  let inLambda (r : StrataDDM.SourceRange) : Bool :=
    lambdas.any fun l => l.start.byteIdx ≤ r.start.byteIdx && r.stop.byteIdx ≤ l.stop.byteIdx
  let tag (where_ : String) : Array Attr :=
    #[(Facts.key ["hint", "tags"], .list #[.const (.str where_)])]
  let exprs := nodes.foldl (init := {}) fun
    (acc : Std.HashMap (Nat × Nat × String) (Array Attr)) n => match n with
    | .expr e => acc.insert (e.ann.start.byteIdx, e.ann.stop.byteIdx, Shape.exprKind e)
        (tag (if inLambda e.ann then "inside" else "outside"))
    | .stmt _ => acc
  let result := PyTranslate.translate "facts_regions" stmts { exprs }
  unless result.ok do
    throw <| IO.userError s!"facts_regions: {result.diagnostics.map (·.message)}"
  let placed := (factLines source result.module).toList.filterMap fun l =>
    match l.splitOn "`" with
    | _ :: text :: _ => some (text, decide ((l.splitOn "inside").length > 1))
    | _ => none
  let expected := ["int", "list", "dict", "int", "0", "i", "n", "i", "1", "i + 1", "i", "2", "i * 2"]
  let inside := (placed.filter (·.2)).map (·.1)
  unless inside.isEmpty && placed.map (·.1) == expected do
    throw <| IO.userError s!"facts_regions: facts placed on {placed}, expected {expected}"

/- `f` isn't a root function, so PyLate v0 analyses it only at the module's two calls. In the
first, `d["a"]` and `d["b"]` are the same `A`, so the write `a.x = 1` makes `b.x` an int. In the
second, they are two `A`s, so the write doesn't change `b.x`, which stays the str `"s"`. So `b.x`
may be an int or a str, as in CPython, where `r1` is an int and `r2` a str. -/
#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let file := root / "facts_alias.py"
  let source ← IO.FS.readFile file
  let stmts ← parse pythonCmd tmpDir file
  let verdict := StrataPython.Admission.check #[{ name := "facts_alias", stmts, source }]
  let facts := ((verdict.facts.find? (·.1 == "facts_alias")).map (·.2)).getD {}
  let tagged := (facts.exprs.toList.map fun ((start, stop, _), attrs) =>
    let text := String.Pos.Raw.extract source ⟨start⟩ ⟨stop⟩
    (text, (attrs.map fun (_, v) => valueText v).toList)).mergeSort (·.1 ≤ ·.1)
  let expected := [("b.x", ["[\"int\", \"str\"]"]), ("d[\"a\"]", ["[\"obj:A\"]"]),
    ("d[\"b\"]", ["[\"obj:A\"]"]), ("f({\"a\": A(\"s\"), \"b\": A(\"s\")})", ["[\"str\"]"]),
    ("f({\"a\": a0, \"b\": a0})", ["[\"int\"]"])]
  unless tagged == expected do
    throw <| IO.userError s!"facts_alias: facts {tagged}, expected {expected}"

/-- A function of `n` statements `x = x + i`, which lower to one block. -/
private meta def straightLine (n : Nat) : String :=
  "def g(x: int) -> int:\n" ++ String.join ((List.range n).map fun i => s!"    x = x + {i}\n") ++
    "    return x\n"

/-- The keys of the `3 * n` expressions of `straightLine n`'s statements: each `x + i`, its `x` and
its `i`. -/
private meta def straightLineKeys (stmts : Array (StrataPython.stmt StrataDDM.SourceRange)) :
    Array (Nat × Nat × String) :=
  let key (e : StrataPython.expr StrataDDM.SourceRange) :=
    (e.ann.start.byteIdx, e.ann.stop.byteIdx, Shape.exprKind e)
  stmts.flatMap fun
    | .FunctionDef _ _ _ body .. => body.val.flatMap fun
      | .Assign _ _ v@(.BinOp _ l _ r) _ => #[key v, key l, key r]
      | _ => #[]
    | _ => #[]

/-- One translation of `straightLine`'s statements with `facts`: its time in milliseconds, and its
result. -/
private meta def timedTranslate (stmts : Array (StrataPython.stmt StrataDDM.SourceRange))
    (facts : Facts) : IO (Nat × PyTranslate.Result) := do
  let start ← IO.monoMsNow
  let result := PyTranslate.translate "straight_line" (if start == 0 then #[] else stmts) facts
  -- Print whether it succeeded before the clock is read again, so that it is computed in between.
  IO.print (if result.ok then "." else "x")
  return ((← IO.monoMsNow) - start, result)

/- Facts must not make the translation of a block quadratic in its size. `straightLine 8000` is
translated with a fact at each of the `3 * n` expressions of its statements, and each of their
values must get its fact. If lowering an expression held a second reference to the builder's
state, the first emit inside it would copy the open block and the tables of the function's values,
and the translation with facts would take about 2.5 times as long as the one without at this size.
As in `AdmissionSpeedTest`, the time is checked only with `ADMISSION_SPEED_TIME=1`. Then the
translations with and without facts run in turns, three times each, and the shortest with facts
may take at most one and a half times the shortest without, plus 100 ms. -/
#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let n := 8000
  let source := straightLine n
  let file := tmpDir / "straight_line.py"
  IO.FS.writeFile file source
  let stmts ← parse pythonCmd tmpDir file
  let tag : Array Attr := #[(Facts.key ["hint", "tags"], .list #[.const (.str "test")])]
  let keys := straightLineKeys stmts
  let facts : Facts := { exprs := keys.foldl (init := {}) fun acc k => acc.insert k tag }
  let (_, result) ← timedTranslate stmts facts
  let placed := (factLines source result.module).size
  unless result.ok && keys.size == 3 * n && placed == 3 * n do
    throw <| IO.userError (s!"straight_line: {placed} facts placed of {keys.size}, expected " ++
      s!"{3 * n}; diagnostics {result.diagnostics.map (·.message)}")
  if (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1" then
    let mut plain := 0
    let mut withFacts := 0
    for i in [0:3] do
      let (a, _) ← timedTranslate stmts {}
      let (b, _) ← timedTranslate stmts facts
      plain := if i == 0 then a else min plain a
      withFacts := if i == 0 then b else min withFacts b
    IO.println s!"\nstraight_line: {plain} ms without facts, {withFacts} ms with them"
    if 2 * withFacts > 3 * plain + 200 then
      throw <| IO.userError (s!"straight_line: {withFacts} ms with facts, more than one and a " ++
        s!"half times {plain} ms without them")

#eval withPython fun pythonCmd => do
  let update := (← IO.getEnv "ADMISSION_UPDATE").isSome
  let mut entries : Array System.FilePath := #[]
  let mut failures : Array String := #[]
  for f in ← testDir.readDir do
    if f.path.extension == some "py" || (← f.path.isDir) then entries := entries.push f.path
    else if f.fileName.endsWith goldenSuffix then
      let stem := (f.fileName.dropEnd goldenSuffix.length).toString
      unless (← (testDir / s!"{stem}.py").pathExists) || (← (testDir / stem).isDir) do
        failures := failures.push s!"{f.path}: golden for no test"
  entries := entries.qsort (·.toString < ·.toString)
  let results ← IO.FS.withTempDir fun tmpDir =>
    entries.mapM fun e => do
      try runCase pythonCmd tmpDir update e
      catch err => pure (some s!"{e}: {err}")
  failures := failures ++ results.filterMap id
  IO.println s!"AdmissionFactsTest: {entries.size - (results.filterMap id).size}/{entries.size} pass"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"AdmissionFactsTest: {failures.size} failure(s)"

end StrataPython.AdmissionFactsTest
