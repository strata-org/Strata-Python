/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Dyn.Verify.RuleUProps
meta import StrataPython.Dyn.Verify.Lowering
meta import StrataPython.Dyn.Verify.Input
meta import StrataPython.Dyn.PySpec.Load
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataDynTest.ScaleTiming

/-! # Rule U's walk, on trees that CPython parses

- For each fact of `ScriptFacts`, scripts that change only that fact (or the facts that the same
  construct changes too) from a script that every entry clears, and keep the entries that read it
  blocked: attribute writes by every kind of target and by `setattr`, `vars`, `__dict__` and
  `getattr`; key changes by subscripts, `del`, augmented assignment, changing methods and bound
  methods (`pop = d.pop`); method calls with other arguments; starred targets; classes; set
  displays and the builders `set`, `frozenset`, `dict` and `dict.fromkeys`; `except ... as`; and
  callees that the script binds, by every kind of binding (an assignment, a parameter, a lambda, a
  nested def or import, `global`, a walrus, a `for`, a comprehension, `match`, `except ... as`), or
  that are no name, and `import *`.
- Cases at the edge of each entry, e.g. a method bound to a name and called in a loop, or a NaN
  that reaches a set by a builder: each keeps its entry blocked, or clears it only
  where the entry rests on the lowering, a premise or admission; admission rejects the cases that
  bind `getattr` or `setattr` by its rule `rebinding`. A callable stored into a dict or added to a
  list by `+=` keeps `model-callbacks` blocked.
- The demo's two comprehension scripts give facts that clear every entry, with test values for the
  lowering's statement and the comprehension-effects check's count; with this build's values,
  `nan-key`, `comprehension-effects` and `model-special-methods` stay blocked.
- The facts of models that PySpec reads: the AWS scripts' models, a plain class, and task model
  functions that return another type than None; PySpec refuses a TypedDict in the class form.
- The walk is linear in the tree: `n` and `4n` statements. -/

namespace StrataPython.VerifyRuleUExtraTest

open StrataDDM
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)
open Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify StrataPython.Dyn.Verify.RuleU
  Strata.Dyn.ScaleTiming

/-- Fails with `what` unless `got` equals `want`. -/
private meta def expect {α : Type} [BEq α] [Repr α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw <| .userError s!"{what}: got {reprStr got}, want {reprStr want}"

/-- The tree of `text`, as CPython parses it. -/
private meta def parse (python dir : System.FilePath) (name text : String) :
    IO (Array (StrataPython.stmt SourceRange)) := do
  let py := dir / s!"{name}.py"
  IO.FS.writeFile py text
  let ion ← compilePython python py dir
  match readTree ion.toString (← IO.FS.readBinFile ion) with
  | .ok s => return s
  | .error e => throw <| .userError e

/-- A script of the shape that the rule set for scripts that call AWS admits, with the module-level
statements `header` after the imports, the helper defs `defs`, and `body` in `main` before the
report. -/
private meta def script (body : String := "") (defs : String := "") (header : String := "") : String :=
  "from _pyhard_aws import _pyhard_call_ec2_DescribeRegions\nfrom demo_task import report\n" ++
  header ++ "\n" ++ defs ++
  "def main():\n    resp = _pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})\n" ++
  "    regions = [r for r in resp.get(\"Regions\", [])]\n" ++ body ++ "    report({}, {}, {})\n\nmain()\n"

/-- The names of the facts of `f` that differ from `g`'s. -/
private meta def diff (f g : ScriptFacts) : List String :=
  [("attrWrites", f.attrWrites != g.attrWrites), ("keyChanges", f.keyChanges != g.keyChanges),
   ("methodArgs", f.methodArgs != g.methodArgs), ("callees", f.callees != g.callees),
   ("starredTargets", f.starredTargets != g.starredTargets), ("classDefs", f.classDefs != g.classDefs),
   ("setBuilders", f.setBuilders != g.setBuilders), ("exceptNames", f.exceptNames != g.exceptNames),
   ("comprehensions", f.comprehensions != g.comprehensions)].filterMap fun (n, d) => if d then some n else none

/-- The evidence of a run whose walk gives `f`, with every other value one that clears: test values
for the lowering's statement and the comprehension-effects check's count. -/
private meta def evidenceOf (f : ScriptFacts) : Evidence :=
  { aws := some #[], walk := f, models := { noClass := true, taskReturnsNone := true },
    premises := [("model-frames", "model-frames"), ("answer-values", "model-values")],
    lowering := true, compEffects := some f.comprehensions }

/-- The ids of the rules that no entry clears on `ev`, in the entries' order. -/
private meta def blocked (ev : Evidence) : List String :=
  entries.filterMap fun e => if (e.clears ev).isNone then some e.rule.id else none

/-- The rules that an attribute write keeps blocked. -/
private meta def attrRules : List String :=
  ["first-write-after-init", "class-member-write", "instance-kind-change", "model-callbacks"]

/-- The rules that a key change keeps blocked. -/
private meta def keyRules : List String :=
  ["mutation-during-iteration", "typed-dict-shape", "nan-key", "model-callbacks"]

/-- The rules that a method call of another form keeps blocked. -/
private meta def callRules : List String := ["comprehension-effects", "model-callbacks"]

/-- The cases that differ from `script` by one construct, each with its name, its script, the facts
in which it differs from the clean script, and rules that its facts keep blocked. -/
private meta def cases : List (String × String × List String × List String) := [
  -- Attribute writes, by every kind of target, and by the reflective builtins.
  ("attribute store", script "    resp.x = 1\n", ["attrWrites", "keyChanges"], attrRules),
  ("augmented attribute store", script "    resp.x += 1\n", ["attrWrites", "keyChanges"], attrRules),
  ("annotated attribute store", script "    resp.x: int = 1\n", ["attrWrites", "keyChanges"], attrRules),
  ("for target", script "    for resp.x in regions:\n        pass\n", ["attrWrites", "keyChanges"], attrRules),
  ("with target", script "    with resp as resp.x:\n        pass\n", ["attrWrites", "keyChanges"], attrRules),
  ("comprehension target", script "    xs = [0 for resp.x in regions]\n",
    ["attrWrites", "keyChanges", "comprehensions"], attrRules),
  ("del o.x", script "    del resp.x\n", ["attrWrites", "keyChanges"], attrRules),
  ("setattr", script "    setattr(resp, \"x\", 1)\n", ["attrWrites"], attrRules),
  ("delattr", script "    delattr(resp, \"x\")\n", ["attrWrites"], attrRules),
  ("hasattr", script "    hasattr(resp, \"x\")\n", ["attrWrites"], attrRules),
  ("getattr", script "    getattr(resp, \"x\")\n", ["attrWrites", "keyChanges"], attrRules ++ keyRules),
  ("a load of vars", script "    v = vars\n", ["attrWrites"], attrRules),
  ("o.__dict__", script "    v = resp.__dict__\n", ["attrWrites", "keyChanges"], attrRules),
  ("o.__class__", script "    v = resp.__class__\n", ["attrWrites", "keyChanges"], attrRules),
  ("getattr of __setattr__", script "    getattr(resp, \"__setattr__\")(\"x\", 1)\n",
    ["attrWrites", "keyChanges", "callees"], attrRules),
  -- Key changes.
  ("getattr(d, \"pop\")(k)", script "    getattr(resp, \"pop\")(\"Regions\")\n",
    ["attrWrites", "keyChanges", "callees"], keyRules),
  ("pop = d.pop", script "    pop = resp.pop\n", ["keyChanges"], keyRules),
  ("an attribute read", script "    keys = resp.keys\n", ["keyChanges"], keyRules),
  ("a subscript store", script "    resp[\"k\"] = 1\n", ["keyChanges"], keyRules),
  ("del d[\"k\"]", script "    del resp[\"k\"]\n", ["keyChanges"], keyRules),
  ("an augmented assignment", script "    n = 0\n    n += 1\n", ["keyChanges"], keyRules),
  ("del of a name", script "    n = 0\n    del n\n", ["keyChanges"], keyRules),
  ("d.pop(\"k\")", script "    resp.pop(\"k\")\n", ["keyChanges", "methodArgs", "callees"], keyRules ++ callRules),
  ("d.update(e)", script "    resp.update(resp)\n", ["keyChanges", "methodArgs", "callees"], keyRules ++ callRules),
  ("d.update([(v, True)])", script "    e = {}\n    e.update([(resp, True)])\n",
    ["keyChanges", "methodArgs", "callees"], keyRules ++ callRules),
  ("setdefault", script "    e = {}\n    e.setdefault(resp, True)\n",
    ["keyChanges", "methodArgs", "callees"], keyRules ++ callRules),
  -- Calls of `get` with other arguments.
  ("a variable argument", script "    resp.get(regions)\n", ["methodArgs", "callees"], callRules),
  ("a keyword argument", script "    resp.get(\"k\", default=1)\n", ["methodArgs", "callees"], callRules),
  ("a starred argument", script "    resp.get(*regions)\n", ["methodArgs", "callees"], callRules),
  ("three arguments", script "    resp.get(\"k\", 1, 2)\n", ["methodArgs", "callees"], callRules),
  ("a variable default", script "    resp.get(\"k\", regions)\n", ["methodArgs", "callees"], callRules),
  ("a non-empty default", script "    resp.get(\"k\", [1])\n", ["methodArgs", "callees"], callRules),
  -- Starred targets, classes and set builders.
  ("a, *b = xs", script "    a, *b = regions\n", ["starredTargets"], ["starred-source"]),
  ("a class", script "    class C:\n        pass\n", ["classDefs"], ["getitem-iteration", "class-member-write"]),
  ("a set display", script "    s = {1}\n", ["setBuilders"], ["nan-key"]),
  ("a set comprehension", script "    s = {r for r in regions}\n", ["setBuilders", "comprehensions"], ["nan-key"]),
  ("set([...])", script "    s = set([1])\n", ["setBuilders"], ["nan-key"]),
  ("frozenset(...)", script "    s = frozenset([1])\n", ["setBuilders"], ["nan-key"]),
  ("dict(...)", script "    e = dict([(1, True)])\n", ["setBuilders"], ["nan-key"]),
  ("dict.fromkeys(...)", script "    e = dict.fromkeys([1], True)\n",
    ["keyChanges", "methodArgs", "callees", "setBuilders"], ["nan-key"]),
  ("except E as e", script "    try:\n        pass\n    except Exception as e:\n        pass\n",
    ["exceptNames"], ["model-special-methods"]),
  -- Callees that the script binds, or that are no name.
  ("len = f; len(x)", script "    len = report\n    len(regions)\n", ["callees"], ["model-callbacks"]),
  ("a parameter named report", script "    show(report)\n" (defs := "def show(report):\n    report({}, {}, {})\n\n"),
    ["callees"], ["model-callbacks"]),
  ("a lambda parameter", script "    f = lambda report: report(1)\n", ["callees"], ["model-callbacks"]),
  ("a nested def", script "    def len(x):\n        return 0\n    len(regions)\n", ["callees"], ["model-callbacks"]),
  ("a nested import", script "    from demo_task import report as len\n    len(regions)\n",
    ["callees"], ["model-callbacks"]),
  ("global", script "    global report\n", ["callees"], ["model-callbacks"]),
  ("a walrus", script "    if (len := report):\n        pass\n    len(regions)\n", ["callees"], ["model-callbacks"]),
  ("a for target", script "    for len in regions:\n        pass\n    len(regions)\n", ["callees"], ["model-callbacks"]),
  ("a comprehension target", script "    xs = [len(r) for len in regions]\n",
    ["callees", "comprehensions"], ["model-callbacks"]),
  ("a match capture", script "    match resp:\n        case len:\n            pass\n    len(regions)\n",
    ["callees"], ["model-callbacks"]),
  ("except ... as a callee", script "    try:\n        pass\n    except Exception as len:\n        len(1)\n",
    ["callees", "exceptNames"], ["model-callbacks", "model-special-methods"]),
  ("a callee that is a call", script "    resp.get(\"k\")()\n", ["callees"], ["model-callbacks"]),
  ("a callee that is a lambda", script "    (lambda: 1)()\n", ["callees"], ["model-callbacks"]),
  ("import *", script (header := "from demo_task import *\n"), ["callees"], ["model-callbacks"]),
  -- Constructs that change no fact: a subscript read, a dict display, a generator expression.
  ("a subscript read", script "    x = resp[\"Regions\"]\n", [], []),
  ("a dict display", script "    e = {1: True}\n", [], []),
  ("a generator expression", script "    n = sum(1 for r in regions)\n", [], [])]

/-- Cases at the edge of each entry, each with its script, the rules that its
facts keep blocked and the rules that they clear: those that rest on the lowering's checks
(`nan-key` on a float), the premise "model-frames" (a model call in a loop over a dict) or
admission's rule against rebinding `getattr` and `setattr` (`computed-attribute-name`), which
`rebindingCases` pins. -/
private meta def reviewCases : List (String × String × List String × List String) := [
  ("bound pop in a loop", script "    d = {\"a\": True}\n    pop = d.pop\n    for k in d:\n        pop(k)\n",
    ["mutation-during-iteration", "typed-dict-shape"], []),
  ("getattr pop in a loop", script "    d = {\"a\": True}\n    for k in d:\n        getattr(d, \"pop\")(k)\n",
    ["mutation-during-iteration", "typed-dict-shape"], []),
  ("bound update of an answer", script "    upd = resp.update\n    upd({\"Regions\": 5})\n",
    ["typed-dict-shape"], []),
  ("bound discard in a loop", script "    s = set([\"a\"])\n    discard = s.discard\n    for x in s:\n        discard(x)\n",
    ["mutation-during-iteration", "typed-dict-shape", "nan-key"], []),
  ("NaN through the builders", script ("    x = 1e999 - 1e999\n    s = set([x])\n    d = dict([(x, True)])\n" ++
      "    t = dict.fromkeys([x], True)\n    f = frozenset([x])\n"), ["nan-key"], []),
  ("NaN in a dict display", script "    x = 1e999 - 1e999\n    d = {x: True}\n", [], ["nan-key"]),
  ("except as report", script "    try:\n        pass\n    except Exception as report:\n        report(1)\n",
    ["model-special-methods", "model-callbacks"], []),
  ("lambda parameter getattr", script "    f = lambda getattr: getattr(resp, \"keys\")\n",
    ["first-write-after-init", "model-callbacks"], ["computed-attribute-name"]),
  ("nested def parameter setattr", script "    def h(setattr):\n        setattr(main, \"x\", 1)\n",
    ["first-write-after-init", "model-callbacks"], ["computed-attribute-name"]),
  ("helper parameter getattr", script "    h(report, resp)\n" (defs := "def h(getattr, o):\n    return getattr(o, \"x\")\n\n"),
    ["model-callbacks"], ["computed-attribute-name"]),
  ("model call in a loop", script "    d = {\"a\": True}\n    for k in d:\n        report(d, {}, {})\n",
    [], ["mutation-during-iteration"]),
  ("bound append of an answer's list", script "    rs = resp.get(\"Regions\", [])\n    add = rs.append\n    add(5)\n",
    ["typed-dict-shape"], []),
  ("bound setdefault in a comprehension", script "    d = {\"a\": True}\n    put = d.setdefault\n    xs = [k for k in [\"b\", \"c\"] if put(k, True)]\n",
    ["typed-dict-shape", "mutation-during-iteration", "comprehension-effects"], []),
  ("NaN through update and setdefault", script ("    v = resp.get(\"Extra\")\n    d = {}\n    d.update([(v, True)])\n" ++
      "    e = {}\n    e.setdefault(v, True)\n"), ["nan-key"], []),
  ("NaN through update", script "    v = resp.get(\"Extra\")\n    d = {}\n    d.update([(v, True), (v, False)])\n",
    ["nan-key"], []),
  -- A callable written where a model may reach it, by an item store or an augmented assignment.
  ("a callable stored into an answer's dict", script "    for r in resp.get(\"Regions\", []):\n        r[\"Cb\"] = lambda: 0\n",
    ["model-callbacks"], []),
  ("a callable stored into a dict that report gets", script "    d = {\"a\": True}\n    d[\"a\"] = lambda: 0\n    report(d, {}, {})\n",
    ["model-callbacks"], []),
  ("a callable added to an answer's list", script "    rs = resp.get(\"Regions\", [])\n    rs += [lambda: 0]\n",
    ["model-callbacks"], [])]

/-- The review cases that clear `computed-attribute-name` although they bind `getattr` or
`setattr`: admission rejects each by its rule `rebinding`. -/
private meta def rebindingCases : List String :=
  ["lambda parameter getattr", "nested def parameter setattr", "helper parameter getattr"]

#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let clean := scriptFacts (← parse python dir "clean" (script))
  expect "clean" clean { ScriptFacts.empty with comprehensions := 1 }
  expect "clean clears" (blocked (evidenceOf clean)) []
  for (name, text, facts, keeps) in cases do
    let f := scriptFacts (← parse python dir "case" text)
    expect name (diff f clean) facts
    let b := blocked (evidenceOf f)
    for r in keeps do
      unless b.contains r do throw <| .userError s!"{name}: {r} is cleared"
  for (name, text, keeps, clears) in reviewCases do
    let b := blocked (evidenceOf (scriptFacts (← parse python dir "review" text)))
    for r in keeps do
      unless b.contains r do throw <| .userError s!"{name}: {r} is cleared"
    for r in clears do
      if b.contains r then throw <| .userError s!"{name}: {r} is blocked"
  -- Comprehensions at any depth, of the three kinds; not generator expressions.
  let f := scriptFacts (← parse python dir "comps"
    (script "    xs = [[r for r in regions] for q in regions]\n    e = {r: True for r in regions}\n    g = list(r for r in regions)\n"))
  expect "comprehensions" f.comprehensions 4

-- The demo's two comprehension scripts, as CPython parses them: with test values for the lowering's
-- statement and the comprehension-effects check's count, every entry clears; with this build's
-- values, the three entries that need them don't.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  for (name, comps) in [("first_draft_comp", 5), ("repair_comp", 7)] do
    let text ← IO.FS.readFile (("StrataPythonTestExtra" : System.FilePath) / "verify_rule_u" / s!"{name}.py")
    let f := scriptFacts (← parse python dir name text)
    expect name f { ScriptFacts.empty with comprehensions := comps }
    expect s!"{name} clears" (blocked (evidenceOf f)) []
    expect s!"{name} in this build" (blocked { evidenceOf f with lowering := noLowering.checksTags, compEffects := none })
      ["nan-key", "comprehension-effects", "model-special-methods"]

/-- The model inputs that PySpec reads from `files`, a list of module names and sources, written
into the folder `name` of `dir`. -/
private meta def loadInputs (python dir : System.FilePath) (name : String) (files : List (String × String)) :
    IO (Array PySpec.ModelInput) := do
  let d := dir / name
  IO.FS.createDirAll d
  for (m, text) in files do IO.FS.writeFile (d / s!"{m}.py") text
  let mut inputs : Array PySpec.ModelInput := #[]
  for (m, _) in files do
    let (set, warnings) ← PySpec.loadModels python.toString d (d / s!"{m}.py") m
    unless warnings.isEmpty do throw <| .userError s!"PySpec warns about {m}: {warnings}"
    inputs := inputs ++ set
  return inputs

/-- The facts of the models that PySpec reads from `files` (`loadInputs`), with `demo_task` the
task model. -/
private meta def modelsOf (python dir : System.FilePath) (name : String) (files : List (String × String)) :
    IO ModelFacts :=
  return modelFacts ["demo_task"] (← loadInputs python dir name files)

/-- The models of the AWS scripts' tests, as name and source. -/
private meta def awsScriptModels : IO (List (String × String)) := do
  let folder : System.FilePath := "StrataPythonTest/Admission/aws_scripts_models"
  return [("demo_task", ← IO.FS.readFile (folder / "demo_task.py")),
          ("_pyhard_aws", ← IO.FS.readFile (folder / "_pyhard_aws.py"))]

-- The models of the AWS scripts: TypedDicts in the functional form, and a task model whose
-- functions return None.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let models ← awsScriptModels
  let task := ((models.find? (·.1 == "demo_task")).map (·.2)).getD ""
  expect "aws scripts' models" (← modelsOf python dir "aws" models)
    { noClass := true, taskReturnsNone := true }
  -- PySpec doesn't read a TypedDict in the class form, so a class signature is never a TypedDict.
  match ← (modelsOf python dir "typeddict" [("_pyhard_aws",
      "from typing import TypedDict\n\nclass R(TypedDict):\n    a: int\n\ndef f() -> R:\n    ...\n")]).toBaseIO with
  | .ok f => throw <| .userError s!"class TypedDict: PySpec reads it, with {reprStr f}"
  | .error e => expect "class TypedDict" (decide (((toString e).splitOn "Unknown base class 'TypedDict'").length > 1)) true
  expect "plain class" (← modelsOf python dir "class" [("_pyhard_aws",
      "class C:\n    def m(self) -> None:\n        ...\n\ndef f() -> C:\n    ...\n")])
    { noClass := false, taskReturnsNone := true }
  -- A task model function that returns another type than None; a generated module's may.
  expect "task returns int" (← modelsOf python dir "int" [("demo_task", task ++ "\ndef count() -> int:\n    ...\n")])
    { noClass := true, taskReturnsNone := false }
  expect "task returns Optional" (← modelsOf python dir "optional" [("demo_task",
      "from typing import Optional\n\ndef report() -> Optional[int]:\n    ...\n")])
    { noClass := true, taskReturnsNone := false }

-- The review cases that bind `getattr` or `setattr`: admission, with the AWS scripts' models,
-- rejects each by its rule `rebinding`, on which the entry for computed-attribute-name rests.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let inputs ← loadInputs python dir "models" (← awsScriptModels)
  let specs : Array Admission.Model.ModelInput :=
    inputs.map fun m => { module := m.module, version := m.version, sigs := m.sigs }
  for name in rebindingCases do
    let some (_, text, _, _) := reviewCases.find? (·.1 == name)
      | throw <| .userError s!"no review case {name}"
    let stmts ← parse python dir "rebinding" text
    let v := Admission.check #[{ name := scriptModule, stmts, source := text }] specs
    expect s!"{name}: rebinding" (v.rejections.any (·.rule.id == "rebinding")) true

-- The walk is linear in the tree: `n` and `4n` statements, each with a binding and a call, as
-- CPython parses them.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let inputs (n : Nat) : IO (Array (StrataPython.stmt SourceRange)) :=
    parse python dir s!"scale{n}" (script (String.join ((List.range n).map fun i =>
      s!"    x{i} = resp.get(\"k{i}\", 0)\n    y{i} = len([x{i}])\n")))
  let small ← inputs 1000
  let large ← inputs 4000
  scalesLinearly "rule U's walk" 1000 (fun _ => (small, large)) fun t =>
    scriptFacts t == { ScriptFacts.empty with comprehensions := 1 }

end StrataPython.VerifyRuleUExtraTest
