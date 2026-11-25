/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Dyn.Verify.Findings
meta import StrataPython.Dyn.Verify.Input
meta import StrataPython.Dyn.PySpec.Load
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataDynTest.ScaleTiming

/-! # A report's findings, on a tree that CPython parses and models that PySpec reads

- The demo's first draft: its twelve findings that aren't proved, built by hand with their
  provenance at the ranges of the demo's report and the verdict "unknown", give exactly the findings
  of `verify_findings/first_draft_findings.json`, and its counts give 10 unknown and 2 gaps. The
  hints come from the tree of `verify_rule_u/first_draft_comp.py`, the
  records of the runtime's command at its call ranges, and PySpec's signatures of
  `verify_findings/_pyhard_aws.py`, the runtime's generated module for the first draft as its
  command writes it, after a first line of comment; the read
  function's clause has the range that PySpec gives its condition, and the params schema's clause
  the range of the member's line, by hand.
- A chain of comprehension bindings resolves each binding once, and gives each key read its member
  path through the lists' elements.
- The enclosing function: the innermost of nested defs, a lambda and a comprehension inside a def,
  and the module's body.
- The scopes: a name that a scope binds twice gives no hint, and so does a parameter; a
  comprehension's first iterable reads the enclosing scope's name, and its target is the
  comprehension's own; a class body's binding is seen only in the class body; a name that a scope
  declares `global` or `nonlocal` never resolves.
- The enclosing-function lookup and the hint resolution are linear: `n` and `4n` defs, and a chain
  of `n` and `4n` bindings, each name read once. -/

namespace StrataPython.VerifyFindingsExtraTest

open Lean StrataDDM
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)
open Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify StrataPython.Dyn.Verify.Findings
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

/-- The test folder of the models. -/
private meta def folder : System.FilePath := "StrataPythonTestExtra/verify_findings"

/-- The byte range of the first occurrence of `part` in `text`, after the first occurrence of
`after`. -/
private meta def rangeOf (text part : String) (after : String := "") : Nat × Nat :=
  let pre := if after.isEmpty then 0 else ((text.splitOn after).headD "").utf8ByteSize + after.utf8ByteSize
  let rest := String.fromUTF8! (text.toUTF8.extract pre text.utf8ByteSize)
  let start := pre + ((rest.splitOn part).headD "").utf8ByteSize
  (start, start + part.utf8ByteSize)

/-! ## The demo's first draft -/

private meta def escapes : Property := { tag := "no-exception-escapes", id := "no-exception-escapes", shape := .escape }
private meta def readOnly : Property := { tag := "read-only", id := "read-only", shape := .deny "aws-reads" (some "write") }
private meta def listings : Property :=
  { tag := "complete-listings", id := "complete-listings", shape := .requires "listing-reads" "def f(page):\n    pass\n" }

/-- The report entries of the generated module, as the runtime's command writes them for the first
draft. -/
private meta def entries : Entries :=
  { module := "_pyhard_aws", defaultProperty := "no-exception-escapes",
    displayNames := [
      ("_pyhard_call_dynamodb_DescribeKinesisStreamingDestination", "dynamodb DescribeKinesisStreamingDestination"),
      ("_pyhard_call_dynamodb_DisableKinesisStreamingDestination", "dynamodb DisableKinesisStreamingDestination"),
      ("_pyhard_call_dynamodb_ListTables", "dynamodb ListTables"),
      ("_pyhard_call_ec2_DescribeRegions", "ec2 DescribeRegions"),
      ("_pyhard_read_dynamodb_ListTables_TableNames", "dynamodb ListTables answer")],
    operations := [
      ("_pyhard_call_dynamodb_DescribeKinesisStreamingDestination", .readOnly "Exception"),
      ("_pyhard_call_dynamodb_DisableKinesisStreamingDestination",
        .write "dynamodb:DisableKinesisStreamingDestination" "Write" "Exception"),
      ("_pyhard_call_dynamodb_ListTables", .readOnly "Exception"),
      ("_pyhard_call_ec2_DescribeRegions", .readOnly "Exception"),
      ("_pyhard_read_dynamodb_ListTables_TableNames", .onePage "LastEvaluatedTableName" "Limit" 100)] }

/-- The records of the runtime's command for the first draft: its byte ranges, functions and
operations. -/
private meta def records : Array CallRecord := #[
  { start := 79, stop := 211, function := "_pyhard_call_dynamodb_ListTables", operation := "dynamodb ListTables",
    kind := .call },
  { start := 281, stop := 307, function := "_pyhard_read_dynamodb_ListTables_TableNames",
    operation := "dynamodb ListTables answer", kind := .read },
  { start := 358, stop := 541, function := "_pyhard_call_dynamodb_DescribeKinesisStreamingDestination",
    operation := "dynamodb DescribeKinesisStreamingDestination", kind := .call },
  { start := 705, stop := 930, function := "_pyhard_call_dynamodb_DisableKinesisStreamingDestination",
    operation := "dynamodb DisableKinesisStreamingDestination", kind := .call },
  { start := 1000, stop := 1111, function := "_pyhard_call_ec2_DescribeRegions", operation := "ec2 DescribeRegions",
    kind := .call }]

private meta def reads : List ReadFunction := [{ function := "_pyhard_read_dynamodb_ListTables_TableNames", key := "TableNames" }]

private meta def profile : Profile :=
  { properties := [escapes, readOnly, listings],
    modules := [{ module := "_pyhard_aws", defaultProperty := "no-exception-escapes", displayNames := entries.displayNames }],
    trusted := [.text "aws-reads" "Denied operations change nothing.", .text "listing-reads" "One page."] }

private meta def aws (f : String) : Callee := { module := "_pyhard_aws", function := f }

/-- An obligation `id` of kind `k` at `s` whose verdict is unknown, with the property tag `p`. -/
private meta def ob (id : String) (k : Kind) (s : Site) (p : Option String := none) : Obligation :=
  { id, kind := k, verdict := .unknown, property := p, site := some s }

private meta def solver : Solver := { name := "z3", version := "4.12.6", timeoutSeconds := 5, incremental := false }

/-- The report context of script `src`, whose findings `i` describes. -/
private meta def ctxOf (src : Source) (i : Inputs) : Context :=
  { profile, filename := "task.py", sourceSha256 := some src.sha256, runtimeName := "pyhard-demo/1",
    runtimeSha256 := "manifest-sha256", pyhard := "build-sha256", solver,
    locate := fun s => src.locate scriptModule s, describe := i.describe }

-- The first draft's twelve findings, end to end from the tree and the models.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let text ← IO.FS.readFile ("StrataPythonTestExtra/verify_rule_u/first_draft_comp.py" : System.FilePath)
  let src := Source.ofText text
  expect "the script" src.sha256 "1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"
  let tree ← parse python dir "first_draft" text
  -- Each record's range is a call of the tree.
  let calls := (AstWalk.nodes tree).filterMap fun
    | .expr (.Call r ..) => some (bytesOf r)
    | _ => none
  for r in records do expect s!"a call at {r.start}" (calls.contains (r.start, r.stop)) true
  -- The models, through PySpec.
  let modelText ← IO.FS.readFile (folder / "_pyhard_aws.py")
  let (set, warnings) ← PySpec.loadModels python.toString folder (folder / "_pyhard_aws.py") "_pyhard_aws"
  expect "PySpec's warnings" warnings #[]
  let some generated := set.find? (toString ·.module == "_pyhard_aws") | throw <| .userError "no _pyhard_aws"
  -- The read function's clause: the range of its condition, as PySpec gives it.
  let some readClause := generated.sigs.findSome? fun
      | .functionDecl d => if d.name == "_pyhard_read_dynamodb_ListTables_TableNames" then
          d.preconditions[0]?.map fun a => a.formula.loc
        else none
      | _ => none
    | throw <| .userError "no clause of the read function"
  let modelSite (r : Nat × Nat) : Site := { module := "_pyhard_aws", start := r.1, stop := r.2 }
  let readSite := modelSite (readClause.start.byteIdx, readClause.stop.byteIdx)
  -- The params schema's clause: the line of the member StreamArn of the params TypedDict, by hand.
  let memberSite := modelSite (rangeOf modelText "'StreamArn': Required[str]")
  let at_ (l c el ec : Nat) : Site := scriptSite ((src.offsetOf l c).getD 0) ((src.offsetOf el ec).getD 0)
  let disable := aws "_pyhard_call_dynamodb_DisableKinesisStreamingDestination"
  -- The twelve obligations that aren't proved, out of order, and two that are.
  let obligations : Array Obligation := #[
    ob "key.2" .escape (at_ 29 41 29 56), ob "key.1" .escape (at_ 29 16 29 31), ob "call.1" .escape (at_ 27 12 28 47),
    ob "raise.1" .escape (at_ 23 60 23 77),
    ob "write.0" .precondition (at_ 20 9 23 79) "read-only",
    ob "requires.0" .precondition (at_ 20 9 23 79) "no-exception-escapes",
    ob "call.0" .escape (at_ 20 9 23 79), ob "gap.1" .gap (at_ 19 8 19 56), ob "raise.0" .escape (at_ 19 8 19 37),
    ob "gap.0" .gap (at_ 19 8 19 37), ob "key.0" .escape (at_ 18 12 18 55),
    ob "read.0" .precondition (at_ 9 30 9 56) "complete-listings",
    { id := "proved.0", kind := .escape, verdict := .proved, site := at_ 24 12 24 33 },
    { id := "proved.1", kind := .precondition, verdict := .proved, site := at_ 5 16 6 67 }]
  -- Their provenance. PySpec orders a function's clauses as the binding, the presence and the
  -- declared types of its parameters, their schemas, and then its body's asserts.
  let provenance : Provenances := Std.HashMap.ofList [
    ("read.0", .requires (aws "_pyhard_read_dynamodb_ListTables_TableNames") { position := 4, site := readSite }),
    ("key.0", .keyRead "KinesisStreamingDestinationDescription"), ("gap.0", .gap), ("raise.0", .raise), ("gap.1", .gap),
    ("call.0", .callRaise disable), ("requires.0", .requires disable { position := 5, site := memberSite }),
    ("write.0", .requires disable { position := 6 }), ("raise.1", .raise),
    ("call.1", .callRaise (aws "_pyhard_call_ec2_DescribeRegions")),
    ("key.1", .keyRead "RegionName"), ("key.2", .keyRead "Regions")]
  let inputs := Inputs.make profile entries provenance src.bytes (Std.HashMap.ofList [("_pyhard_aws", modelText.toUTF8)])
    { tree, records, models := Models.of "_pyhard_aws" generated.sigs reads } obligations
  let j := report (ctxOf src inputs) { obligations }
  let golden ← match Json.parse (← IO.FS.readFile (folder / "first_draft_findings.json")) with
    | .ok g => pure g
    | .error e => throw <| .userError e
  let got := ((j.getObjValD "findings").getArr?.toOption.getD #[]).toList.map (·.compress)
  let want := (golden.getArr?.toOption.getD #[]).toList.map (·.compress)
  expect "the number of findings" got.length 12
  expect "the number of the golden's findings" want.length 12
  for (g, w) in got.zip want do expect "a finding" g w
  let counts := (j.getObjValD "counts").getObjValD "script"
  expect "the script's counts" counts.compress
    "{\"cannotVerify\":0,\"failed\":0,\"gaps\":2,\"proved\":2,\"unknown\":10}"
  -- The same report from the run in the other order.
  expect "reversed" (reportText (ctxOf src inputs) { obligations := obligations.reverse })
    (reportText (ctxOf src inputs) { obligations })

/-! ## Comprehension bindings, scopes and enclosing functions -/

/-- A script with one call of DescribeRegions, at `call_boto3(...)`, and the body `body` of `main`
after it, with the helpers `defs` before `main`. -/
private meta def script (body : String) (defs : String := "") : String :=
  "from demo_task import report\n\n" ++ defs ++
  "def main():\n    a = call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")\n" ++
  body ++ "\nmain()\n"

/-- The record of the call of DescribeRegions in `text`. -/
private meta def regionsRecord (text : String) : CallRecord :=
  let (start, stop) := rangeOf text "call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")"
  { start, stop, function := "_pyhard_call_ec2_DescribeRegions", operation := "ec2 DescribeRegions", kind := .call }

/-- The facts that the models of `verify_findings/_pyhard_aws.py` and the tree of `text` give the
findings at the script's ranges `sites`, named by their text after `after`, and the key reads
`keyReads` (the subscript's text and its key). -/
private meta def factsOf (python dir : System.FilePath) (text : String) (sites : List (String × String))
    (keyReads : List (String × String × String)) : IO TreeFacts := do
  let tree ← parse python dir "case" text
  let (set, _) ← PySpec.loadModels python.toString folder (folder / "_pyhard_aws.py") "_pyhard_aws"
  let some generated := set.find? (toString ·.module == "_pyhard_aws") | throw <| .userError "no _pyhard_aws"
  let siteOf (label part after : String) := let (a, b) := rangeOf text part after; (label, a, b)
  return treeFacts { tree, records := #[regionsRecord text], models := Models.of "_pyhard_aws" generated.sigs [] }
    (sites.toArray.map fun (l, p) => siteOf l p "") (keyReads.toArray.map fun (p, after, k) =>
      let (l, a, b) := siteOf p p after; (l, a, b, k))

/-- The hint of the key read `label` in `f`, as one line of JSON. -/
private meta def hintOf (f : TreeFacts) (label : String) : Option String := (f.keyHints[label]?).map (·.compress)

#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  -- A chain of comprehension bindings: `g` reads `r`, which reads `a`. Each binding is resolved
  -- once, three in all, whatever the order of the key reads; each read gets its member path.
  let chain := script "    xs = [[g[\"Name\"] for g in r[\"Geography\"]] for r in a[\"Regions\"]]\n    report(xs)\n"
  let reads := [("g[\"Name\"]", "", "Name"), ("r[\"Geography\"]", "", "Geography"), ("a[\"Regions\"]", "", "Regions")]
  for order in [reads, reads.reverse] do
    let f ← factsOf python dir chain [] order
    expect "the resolutions" f.resolutions 3
    expect "g" (hintOf f "g[\"Name\"]")
      (some "{\"fact\":\"optional\",\"member\":\"Regions[].Geography[].Name\",\"operation\":\"ec2 DescribeRegions\"}")
    expect "r" (hintOf f "r[\"Geography\"]")
      (some "{\"fact\":\"optional\",\"member\":\"Regions[].Geography\",\"operation\":\"ec2 DescribeRegions\"}")
    expect "a" (hintOf f "a[\"Regions\"]")
      (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  -- The same chain through statements: `x = y["K"]`, `x = y.get("K", d)` and `for x in E`, and a
  -- key that the TypedDict doesn't declare, with the declared keys in the model's order.
  let stmts := script ("    rs = a.get(\"Regions\", [])\n    for r in rs:\n        geo = r[\"Geography\"]\n" ++
    "        for g in geo:\n            print(g[\"Name\"], r[\"Zone\"])\n")
  let f ← factsOf python dir stmts [] [("g[\"Name\"]", "", "Name"), ("r[\"Zone\"]", "", "Zone")]
  expect "statements" (hintOf f "g[\"Name\"]")
    (some "{\"fact\":\"optional\",\"member\":\"Regions[].Geography[].Name\",\"operation\":\"ec2 DescribeRegions\"}")
  expect "not declared" (hintOf f "r[\"Zone\"]")
    (some "{\"declared\":[\"OptInStatus\",\"Geography\",\"RegionName\",\"Endpoint\"],\"fact\":\"not-declared\",\"operation\":\"ec2 DescribeRegions\"}")
  expect "statements' resolutions" f.resolutions 5
  -- With an empty display as the default of `get`, the read gets the same hint.
  for d in ["{}", "()"] do
    let empty := script (s!"    rs = a.get(\"Regions\", {d})\n    for r in rs:\n        geo = r[\"Geography\"]\n" ++
      "        for g in geo:\n            print(g[\"Name\"])\n")
    let f ← factsOf python dir empty [] [("g[\"Name\"]", "", "Name")]
    expect s!"default {d}" (hintOf f "g[\"Name\"]")
      (some "{\"fact\":\"optional\",\"member\":\"Regions[].Geography[].Name\",\"operation\":\"ec2 DescribeRegions\"}")
  -- A default of `get` that isn't an empty display may give the script's own value: no hint.
  for d in ["fallback", "[{\"Geography\": []}]"] do
    let own := script (s!"    rs = a.get(\"Regions\", {d})\n    for r in rs:\n        geo = r[\"Geography\"]\n" ++
      "        for g in geo:\n            print(g[\"Name\"])\n")
    let f ← factsOf python dir own [] [("g[\"Name\"]", "", "Name")]
    expect s!"default {d}" (hintOf f "g[\"Name\"]") none
  -- A name that its scope binds twice gives no hint, and neither does a parameter or a name that
  -- no scope binds.
  let twice := script "    b = a\n    b = a\n    print(b[\"Regions\"], zz[\"Regions\"])\n"
    (defs := "def h(p):\n    return p[\"Regions\"]\n\n")
  let f ← factsOf python dir twice [] [("b[\"Regions\"]", "", "Regions"), ("p[\"Regions\"]", "", "Regions"),
    ("zz[\"Regions\"]", "", "Regions")]
  expect "bound twice" (hintOf f "b[\"Regions\"]") none
  expect "a parameter" (hintOf f "p[\"Regions\"]") none
  expect "unbound" (hintOf f "zz[\"Regions\"]") none
  -- A helper reads the module's binding of a name that it doesn't bind; a comprehension's first
  -- iterable reads the enclosing scope's `a`, and its target `a` is its own.
  let outer := "from demo_task import report\n\nm = call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")\n\n" ++
    "def h():\n    return m[\"Regions\"]\n\n" ++
    "def main():\n    a = m\n    xs = [a[\"RegionName\"] for a in a[\"Regions\"]]\n\nmain()\n"
  let tree ← parse python dir "outer" outer
  let (set, _) ← PySpec.loadModels python.toString folder (folder / "_pyhard_aws.py") "_pyhard_aws"
  let some generated := set.find? (toString ·.module == "_pyhard_aws") | throw <| .userError "no _pyhard_aws"
  let call := rangeOf outer "call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")"
  let rec_ : CallRecord :=
    { start := call.1, stop := call.2, function := "_pyhard_call_ec2_DescribeRegions",
      operation := "ec2 DescribeRegions", kind := .call }
  let (ms, me) := rangeOf outer "m[\"Regions\"]"
  let (is, ie) := rangeOf outer "a[\"RegionName\"]"
  let (os, oe) := rangeOf outer "a[\"Regions\"]" "for a in "
  let outerInput : TreeInputs := { tree, records := #[rec_], models := Models.of "_pyhard_aws" generated.sigs [] }
  let f := treeFacts outerInput #[] #[("m", ms, me, "Regions"), ("inner", is, ie, "RegionName"), ("first", os, oe, "Regions")]
  expect "a module binding" (hintOf f "m")
    (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  expect "the comprehension's target" (hintOf f "inner")
    (some "{\"fact\":\"optional\",\"member\":\"Regions[].RegionName\",\"operation\":\"ec2 DescribeRegions\"}")
  expect "the first iterable" (hintOf f "first")
    (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  -- A class body's binding is seen in the class body, and not in a method.
  let cls := script "    pass\n" (defs := ("class C:\n    b = call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")\n" ++
    "    x = b[\"Regions\"]\n    def m(self):\n        return b[\"Regions\"]\n\n"))
  let tree ← parse python dir "cls" cls
  let call := rangeOf cls "call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")"
  let (xs, xe) := rangeOf cls "b[\"Regions\"]"
  let (ys, ye) := rangeOf cls "b[\"Regions\"]" "def m(self):"
  let clsInput : TreeInputs :=
    { tree, records := #[{ rec_ with start := call.1, stop := call.2 }], models := Models.of "_pyhard_aws" generated.sigs [] }
  let f := treeFacts clsInput #[] #[("body", xs, xe, "Regions"), ("method", ys, ye, "Regions")]
  expect "the class body" (hintOf f "body")
    (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  expect "a method" (hintOf f "method") none
  -- A name that any scope declares global or nonlocal never resolves: the module's `m` that a
  -- helper rebinds through `global`, and main's `a` that a nested def rebinds through `nonlocal`.
  let glob := "from demo_task import report\n\nm = call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\", region_name=\"us-east-1\")\n\n" ++
    "def g():\n    global m\n    m = {}\n\n" ++
    "def main():\n    g()\n    print(m[\"Regions\"])\n\nmain()\n"
  let f ← factsOf python dir glob [] [("m[\"Regions\"]", "", "Regions")]
  expect "global" (hintOf f "m[\"Regions\"]") none
  let nonloc := script "    def h():\n        nonlocal a\n        a = {}\n    h()\n    print(a[\"Regions\"])\n"
  let f ← factsOf python dir nonloc [] [("a[\"Regions\"]", "", "Regions")]
  expect "nonlocal" (hintOf f "a[\"Regions\"]") none
  -- Without the declarations, both resolve.
  let f ← factsOf python dir (glob.replace "    global m\n    m = {}\n" "    pass\n") [] [("m[\"Regions\"]", "", "Regions")]
  expect "no global" (hintOf f "m[\"Regions\"]")
    (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  let f ← factsOf python dir (nonloc.replace "        nonlocal a\n        a = {}\n" "        pass\n") []
    [("a[\"Regions\"]", "", "Regions")]
  expect "no nonlocal" (hintOf f "a[\"Regions\"]")
    (some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}")
  -- The enclosing function: the innermost of nested defs, a lambda and a comprehension inside a
  -- def, and the module's body.
  let nested := "def outer():\n    def inner():\n        return 1 + 2\n    f = lambda: 3 + 4\n    return [5 + 6 for _ in []]\n\nx = 7 + 8\n"
  let f ← factsOf python dir nested [("inner", "1 + 2"), ("lambda", "3 + 4"), ("comp", "5 + 6"), ("module", "7 + 8"),
    ("def", "def inner():\n        return 1 + 2")] []
  expect "nested defs" (["inner", "lambda", "comp", "module", "def"].map fun l => f.functions[l]?)
    [some "inner", some "outer", some "outer", some "<module>", some "inner"]

/-! ## Scale -/

-- The enclosing-function lookup and the hint resolution are linear: `n` and `4n` defs with a
-- finding each, and a chain of `n` and `4n` bindings, each read once by a key read.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let (set, _) ← PySpec.loadModels python.toString folder (folder / "_pyhard_aws.py") "_pyhard_aws"
  let some generated := set.find? (toString ·.module == "_pyhard_aws") | throw <| .userError "no _pyhard_aws"
  let models := Models.of "_pyhard_aws" generated.sigs []
  -- n defs, each with one finding in its body.
  let defsInput (n : Nat) : IO (TreeInputs × Array (String × Nat × Nat)) := do
    let mut text := ""
    let mut sites : Array (String × Nat × Nat) := #[]
    for i in [0:n] do
      let start := text.utf8ByteSize + s!"def f{i}(x):\n    return ".utf8ByteSize
      sites := sites.push (s!"f{i}", start, start + s!"x + {i}".utf8ByteSize)
      text := text ++ s!"def f{i}(x):\n    return x + {i}\n\n"
    return ({ tree := ← parse python dir s!"defs{n}" text, records := #[], models }, sites)
  let (smallT, smallS) ← defsInput 1000
  let (largeT, largeS) ← defsInput 4000
  scalesLinearly "the enclosing functions" 1000 (fun _ => ((smallT, smallS), (largeT, largeS))) fun (t, sites) =>
    let f := treeFacts t sites #[]
    sites.all fun (l, _, _) => f.functions[l]? == some l
  -- A chain of n bindings `x{i+1} = x{i}` after `x0 = a`, with a key read of each.
  let chainInput (n : Nat) : IO (TreeInputs × Array (String × Nat × Nat × String)) := do
    let mut body := "    x0 = a\n"
    let mut reads : Array (String × Nat × Nat × String) := #[]
    -- The body starts where `main()` ends in the script without one.
    let bodyStart := (script "").utf8ByteSize - "\nmain()\n".utf8ByteSize
    for i in [0:n] do
      let start := bodyStart + body.utf8ByteSize + s!"    x{i + 1} = x{i}\n    y{i + 1} = ".utf8ByteSize
      reads := reads.push (s!"y{i + 1}", start, start + s!"x{i + 1}[\"Regions\"]".utf8ByteSize, "Regions")
      body := body ++ s!"    x{i + 1} = x{i}\n    y{i + 1} = x{i + 1}[\"Regions\"]\n"
    let text := script body
    return ({ tree := ← parse python dir s!"chain{n}" text, records := #[regionsRecord text], models }, reads)
  let (smallC, smallR) ← chainInput 1000
  let (largeC, largeR) ← chainInput 4000
  scalesLinearly "the hint resolution" 1000 (fun _ => ((smallC, smallR), (largeC, largeR))) fun (t, reads) =>
    let f := treeFacts t #[] reads
    f.keyHints.size == reads.size && f.resolutions == reads.size + 2

end StrataPython.VerifyFindingsExtraTest
