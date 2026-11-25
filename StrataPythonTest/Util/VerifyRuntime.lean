/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import StrataPython.Dyn.Verify.Cli
public meta import StrataPythonTest.Util.Python

/-! # A test runtime for the verify run and the verify command

The tests of `StrataPythonTestExtra/VerifyPipelineTest.lean` and
`StrataPythonTestExtra/VerifyCommandTest.lean` write a runtime folder for each test, with the task
model of the AWS scripts, the Python dialect, a generated module and a list of scenarios,
`fake.json`; its command is `verify_fake_command.py` (in `StrataPythonTestExtra/verify_runtime/`),
which does what the scenario that the script's first line names says. This module writes such
runtimes, the requests, and the checks that the tests share. -/

public meta section

namespace StrataPython.VerifyTestRuntime

open Lean StrataDDM
open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify
open StrataPython (withPython)


/-- A JSON array of strings. -/
def strs (xs : List String) : Json := .arr (xs.map Json.str).toArray

/-- The clause forms of complete-listings, as the demo's manifest has them. -/
def formsText : String :=
  "from typing import Any, Dict, List, NotRequired, Optional, Required, TypedDict, Union\n\n" ++
  "_pyhard_shape_dynamodb_ListTablesInput = TypedDict('_pyhard_shape_dynamodb_ListTablesInput', {\n" ++
  "    'ExclusiveStartTableName': NotRequired[str],\n    'Limit': NotRequired[float],\n})\n" ++
  "_pyhard_shape_dynamodb_ListTablesOutput = TypedDict('_pyhard_shape_dynamodb_ListTablesOutput', {\n" ++
  "    'TableNames': NotRequired[List[str]],\n    'LastEvaluatedTableName': NotRequired[str],\n})\n\n\n" ++
  "def _pyhard_call_dynamodb_ListTables(*, region_name: str, params: _pyhard_shape_dynamodb_ListTablesInput) -> _pyhard_shape_dynamodb_ListTablesOutput:\n" ++
  "    assert 'Limit' in params and isinstance(params['Limit'], int) and not isinstance(params['Limit'], bool) and params['Limit'] >= 1 and params['Limit'] <= 100, \"complete-listings: every dynamodb.ListTables call must pass params['Limit'], an int from 1 to 100, so that it returns one page\"\n\n\n" ++
  "def _pyhard_read_dynamodb_ListTables_TableNames(page: _pyhard_shape_dynamodb_ListTablesOutput) -> List[str]:\n" ++
  "    assert 'LastEvaluatedTableName' not in page, \"complete-listings: a dynamodb.ListTables answer's TableNames is read only when the answer has no LastEvaluatedTableName\"\n"

/-- The body of the denied operation's function in the generated module. -/
def denyBody : String := "    assert False, \"read-only: dynamodb.DeleteTable may change the account\"\n"

/-- The body of the read function in the generated module. -/
def readBody : String :=
  "    assert 'LastEvaluatedTableName' not in page, \"complete-listings: a dynamodb.ListTables answer's TableNames is read only when the answer has no LastEvaluatedTableName\"\n"

/-- A generated module: the forms' functions, with the read function's body `read`, DescribeRegions,
and DeleteTable with the body `deny`. -/
def generated (deny : String := denyBody) (read : String := readBody) : String :=
  let parts := formsText.splitOn "def _pyhard_read_dynamodb_ListTables_TableNames"
  parts[0]! ++
  "_pyhard_shape_DescribeRegionsRequest = TypedDict('_pyhard_shape_DescribeRegionsRequest', {\n    'DryRun': NotRequired[bool],\n})\n" ++
  "_pyhard_shape_Region = TypedDict('_pyhard_shape_Region', {\n    'RegionName': NotRequired[str],\n})\n" ++
  "_pyhard_shape_DescribeRegionsResult = TypedDict('_pyhard_shape_DescribeRegionsResult', {\n    'Regions': NotRequired[List[_pyhard_shape_Region]],\n})\n" ++
  "_pyhard_shape_DeleteTableInput = TypedDict('_pyhard_shape_DeleteTableInput', {\n    'TableName': Required[str],\n})\n\n\n" ++
  "def _pyhard_call_ec2_DescribeRegions(*, region_name: str, params: _pyhard_shape_DescribeRegionsRequest) -> _pyhard_shape_DescribeRegionsResult:\n    ...\n\n\n" ++
  "def _pyhard_call_dynamodb_DeleteTable(*, region_name: str, params: _pyhard_shape_DeleteTableInput) -> None:\n" ++ deny ++ "\n\n" ++
  "def _pyhard_read_dynamodb_ListTables_TableNames(page: _pyhard_shape_dynamodb_ListTablesOutput) -> List[str]:\n" ++ read

/-- The task model of the AWS scripts. -/
def demoTaskPath : System.FilePath := "StrataPythonTest/Admission/aws_scripts_models/demo_task.py"

/-- The trusted entries of the test runtime. -/
def trustedEntries : List (String × String) :=
  [("aws-reads", "Every operation that may change the account requires False."),
   ("listing-reads", "A listing without a next-page token is complete."),
   ("model-frames", (roleSentences.find? (·.1 == "model-frames")).get!.2),
   ("model-values", (roleSentences.find? (·.1 == "answer-values")).get!.2),
   ("runtime-pinned", (roleSentences.find? (·.1 == "runtime-files")).get!.2),
   ("main-start", "The script runs once, as the module __main__."),
   ("use-rules", "The use rules and the call rewrite are correct.")]

/-- The trusted entries that the test runtime derives "model-values" from. -/
def modelValuesFrom : List String := ["listing-reads", "use-rules", "model-frames"]

/-- The trusted entry `i` with the text `t`, as the test runtime's manifest writes it: "model-values"
with its `derivedFrom`. -/
def entryJson (i t : String) : Json :=
  if i == "model-values" then
    Json.mkObj [("id", .str i), ("text", .str t), ("derivedFrom", .arr (modelValuesFrom.map Json.str).toArray)]
  else Json.mkObj [("id", .str i), ("text", .str t)]

/-- The claim rules of the test runtime, with the clause forms `forms`. -/
def claims (forms : String := formsText) : Json := Json.mkObj [("properties", .arr #[
  Json.mkObj [("tag", "no-exception-escapes"), ("id", "no-exception-escapes"), ("shape", "escape")],
  Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"), ("trustedEntry", "aws-reads"),
    ("checkName", "write")],
  Json.mkObj [("tag", "complete-listings"), ("id", "complete-listings"), ("shape", "requires"),
    ("trustedEntry", "listing-reads"), ("forms", .str forms)]])]

/-- The profile of the test runtime's claim rules, with the generated module's entry. -/
def profile : Profile :=
  { properties := (parseClaimRules (Json.mkObj [("claims", claims), ("trusted", .arr (trustedEntries.map fun (i, t) =>
      entryJson i t).toArray), ("reads", .arr #[])])).toOption.get!.properties,
    trusted := trustedEntries.map fun (i, t) => .text i t }

/-- The empty entries of a run that generates no module. -/
def noEntries : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj []), ("operations", Json.mkObj [])]

/-- The entries of a run that calls DescribeRegions. -/
def awsEntries : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj [("_pyhard_call_ec2_DescribeRegions", "ec2 DescribeRegions")]),
  ("operations", Json.mkObj [("_pyhard_call_ec2_DescribeRegions",
    Json.mkObj [("kind", "call"), ("access", "read-only"), ("raises", "Exception")])])]

/-- The byte ranges of the occurrences of `sub` in `text`. -/
def rangesOf (text sub : String) : List (Nat × Nat) :=
  let b := text.toUTF8
  let s := sub.toUTF8
  (List.range (b.size + 1 - s.size)).filterMap fun i =>
    if b.extract i (i + s.size) == s then some (i, i + s.size) else none

/-- A script that every stage admits: it calls DescribeRegions, and reports. -/
def awsScript : String :=
  "# scenario: aws\nfrom _pyhard_aws import _pyhard_call_ec2_DescribeRegions\nfrom demo_task import report, report_unavailable\n\n" ++
  "def main():\n    try:\n        resp = _pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})\n" ++
  "    except Exception:\n        report_unavailable()\n        return\n    report({}, {}, {})\n\nmain()\n"

/-- The script of the scenario "badrecord": `awsScript`, whose record names another function. -/
def badRecordScript : String := awsScript.replace "# scenario: aws" "# scenario: badrecord"

/-- A call record of `fn` for the text `call` of `script`. -/
def callRecord (script call fn op : String) : Json :=
  let (s, e) := (rangesOf script call).head!
  Json.mkObj [("start", toJson s), ("stop", toJson e), ("function", .str fn), ("operation", .str op), ("kind", "call")]

/-- The generated module as a scenario lists it. -/
def awsModule : Json :=
  .arr #[Json.mkObj [("name", "_pyhard_aws"), ("file", "_pyhard_aws.py"), ("from", "generated/_pyhard_aws.py")]]

/-- The scenarios of the test command. -/
def scenarios : Json := Json.mkObj [
  ("plain", Json.mkObj [("entries", noEntries)]),
  ("aws", Json.mkObj [("modules", awsModule), ("entries", awsEntries), ("calls", .arr #[callRecord awsScript
    "_pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})" "_pyhard_call_ec2_DescribeRegions" "ec2 DescribeRegions"])]),
  ("badrecord", Json.mkObj [("modules", awsModule), ("calls", .arr #[callRecord badRecordScript
      "_pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})" "_pyhard_call_nope" "ec2 Nope"]),
    ("entries", Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
      ("displayNames", Json.mkObj []), ("operations", Json.mkObj [("_pyhard_call_nope",
        Json.mkObj [("kind", "call"), ("access", "read-only"), ("raises", "Exception")])])])]),
  ("exit1", Json.mkObj [("exit", toJson (1 : Nat))]),
  ("exit3", Json.mkObj [("exit", toJson (3 : Nat))]),
  ("sleep", Json.mkObj [("sleep", toJson (120 : Nat))]),
  ("none", Json.mkObj [("result", "none")]),
  ("malformed", Json.mkObj [("result", "malformed")]),
  ("pin", Json.mkObj [("pin", "00"), ("entries", noEntries)]),
  ("refuse", Json.mkObj [("refusals", .arr #[Json.mkObj [("stage", "use-rules"), ("rule", "listing-use"),
    ("line", toJson (2 : Nat)), ("col", toJson (16 : Nat)), ("endLine", toJson (2 : Nat)), ("endCol", toJson (22 : Nat)),
    ("message", "the script changes an answer")]])]),
  ("changed", Json.mkObj [("entries", noEntries),
    ("verified", "# scenario: changed\nfrom demo_task import report\n\ndef main():\n    report({}, {}, {})\n\nmaim()\n")]),
  ("noisy", Json.mkObj [("stderr", toJson (20000000 : Nat)), ("exit", toJson (1 : Nat))]),
  ("argv", Json.mkObj [("argv", .bool true)]),
  ("fsize", Json.mkObj [("fsize", .bool true)]),
  ("flood", Json.mkObj [("flood", .bool true)]),
  ("plantpyc", Json.mkObj [("plantPyc", .bool true)]),
  ("besidepyc", Json.mkObj [("entries", noEntries)]),
  ("plantcwd", Json.mkObj [("plantCwd", .bool true)]),
  ("makefolder", Json.mkObj [("makeFolder", "pyspec"), ("entries", noEntries)]),
  ("grandchild", Json.mkObj [("grandchild", toJson (600 : Nat)), ("sleep", toJson (120 : Nat))]),
  ("grandexit", Json.mkObj [("grandchild", toJson (600 : Nat)), ("entries", noEntries)]),
  ("ownsession", Json.mkObj [("grandchild", toJson (600 : Nat)), ("ownSession", .bool true), ("entries", noEntries)]),
  ("ownnoisy", Json.mkObj [("grandchild", toJson (600 : Nat)), ("ownSession", .bool true),
    ("stderr", toJson (5 : Nat)), ("exit", toJson (1 : Nat))]),
  ("trapterm", Json.mkObj [("trapTerm", .bool true), ("grandchild", toJson (600 : Nat)), ("sleep", toJson (120 : Nat))]),
  ("env", Json.mkObj [("env", .bool true), ("entries", noEntries)])]

/-- The files of the test runtime, each with its bytes: the task model `task`, the dialect, the
scenarios and the generated module `gen`. -/
def runtimeFiles (task gen : String) (sc : Json := scenarios) : List (String × ByteArray) :=
  [("demo_task.py", task.toUTF8), ("dialect.st.ion", StrataPython.Python.toIon),
   ("fake.json", sc.compress.toUTF8), ("generated/_pyhard_aws.py", gen.toUTF8)]

/-- The manifest of the test runtime named `name` for the files `files`, with the members of
`change` in place of its own. -/
def manifestOf (name : String) (files : List (String × ByteArray))
    (change : List (String × Json) := []) : Json :=
  let ms : List (String × Json) := [
    ("schema", "pyhard-runtime/1"), ("name", .str name),
    ("argv", strs ["{python}", "-B", "-S", "-m", "verify_fake_command"]),
    ("files", Json.mkObj (files.map fun (p, b) => (p, .str (Strata.Dyn.Util.Sha256.hex b)))),
    ("taskModels", .arr #[Json.mkObj [("module", "demo_task"), ("path", "demo_task.py")]]),
    ("generatedModules", strs ["_pyhard_aws"]), ("reservedModules", strs ["boto3", "botocore"]),
    ("admission", strs ["aws-script"]), ("claims", claims),
    ("trusted", .arr (trustedEntries.map fun (i, t) => entryJson i t).toArray),
    ("reads", .arr #[Json.mkObj [("function", "_pyhard_read_dynamodb_ListTables_TableNames"), ("key", "TableNames")]]),
    ("premises", Json.mkObj [("model-frames", "model-frames"), ("answer-values", "model-values"),
      ("runtime-files", "runtime-pinned")])]
  Json.mkObj (ms.map fun (k, v) => (k, ((change.find? (·.1 == k)).map (·.2)).getD v))

/-- Write the runtime `test/1` under `dir/runtimes` with the files `files` and the manifest
`manifest`, and give the folder of the runtimes. -/
def writeRuntime (dir : System.FilePath) (files : List (String × ByteArray)) (manifest : Json) :
    IO System.FilePath := do
  let rt := dir / "runtimes" / "test" / "1"
  for (p, b) in files do
    let f := rt / p
    if let some parent := f.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile f b
  IO.FS.writeFile (rt / "manifest.json") manifest.compress
  return dir / "runtimes"

/-- The import path of the run's Python children: the caller's, then the test command's folder. -/
def pythonPath : IO (List String) := do
  let cwd ← IO.currentDir
  let env := ((← IO.getEnv "PYTHONPATH").getD "").splitOn ":" |>.filter (!·.isEmpty)
  return env ++ [(cwd / "StrataPythonTestExtra" / "verify_runtime").toString]

/-- The request for the script `source` on the runtime `runtime`. -/
def request (source : String) (runtime : String := "test/1") : RequestRead :=
  let j := Json.mkObj [("runtime", .str runtime), ("budgetSeconds", toJson (60 : Nat)), ("filename", "task.py"),
    ("source", .str source)]
  match Request.read j.compress.toUTF8 with
  | .ok r => r
  | .error e => { request := { runtime := e, budgetSeconds := 0, filename := "" }, source := none, refusals := #[] }

/-- Whether `p` is a regular file, after links, with execute permission for the caller: the files
that a shell's search of PATH takes. -/
def isCommand (p : System.FilePath) : IO Bool := do
  let .ok m ← p.metadata.toBaseIO | return false
  if m.type != .file then return false
  return (← IO.Process.output { cmd := "/usr/bin/test", args := #["-x", p.toString] }).exitCode == 0

/-- `python` as an absolute path, found as a shell finds a command: a name with a '/' from the
working folder, and a bare name as the first regular file with execute permission in the absolute
folders of `path`, folders separated by ':' as in PATH, in order. -/
def absolutePythonIn (path : String) (python : System.FilePath) : IO System.FilePath := do
  if python.isAbsolute then return python
  if python.toString.contains '/' then return (← IO.currentDir) / python
  for d in path.splitOn ":" do
    if (System.FilePath.mk d).isAbsolute then
      let p := System.FilePath.mk d / python
      if ← isCommand p then return p
  throw <| IO.userError s!"the interpreter {python} isn't an executable file in an absolute folder of PATH"

/-- `python` as an absolute path, found in the caller's PATH as `absolutePythonIn` finds it.
`withPython` gives a bare name when PYTHON is one, or when PYTHON is unset and mise has no
interpreter. `run` refuses an interpreter path that isn't absolute, and the children's PATH doesn't
hold the caller's folders. -/
def absolutePython (python : System.FilePath) : IO System.FilePath := do
  absolutePythonIn ((← IO.getEnv "PATH").getD "") python

/-- Runs `action` as `withPython` does, with the interpreter's absolute path. -/
def withAbsPython (action : System.FilePath → IO Unit) : IO Unit :=
  withPython fun python => do action (← absolutePython python)

/-- The run of `source` with the runtimes under `runtimes`, a deadline `ms` milliseconds away (or at
`deadline` on the monotonic clock), the stages `stages`, the lowering `lowering` and the solver
`solver`, with the folders `pathFirst` first on the import path. -/
def runScript (python : System.FilePath) (runtimes : System.FilePath) (source : String)
    (ms : Nat := 60000) (stages : List Stage := stageList) (runtime : String := "test/1")
    (pathFirst : List String := []) (lowering : Lowering := noLowering) (solver : String := "z3")
    (deadline : Option Nat := none) : IO Run := do
  let now ← IO.monoMsNow
  let deadline := deadline.getD (now + ms)
  let cfg : Config := { runtimes, python := python.toString, pythonPath := pathFirst ++ (← pythonPath),
                        deadline, stages, lowering, solver, solverVersion := ← solverVersionOf solver deadline }
  run cfg (request source runtime)

/-- A run's decision, reason and stage, then each refusal's stage, rule and line. -/
def summary (r : Run) : String :=
  let o := Outcome.of r.result
  s!"{o.decision.text} {reasonOf o} {(stageOf o).getD "-"}" ++ String.join (r.result.refusals.toList.map fun f =>
    s!" | {f.stage} {f.rule.getD "-"}")

/-- Why run `r` stopped, in words, if it did. -/
def whyOf (r : Run) : String :=
  match r.result.incomplete with
  | some { why := .internal m, .. } | some { why := .invalidSetup m, .. } | some { why := .failed m, .. } => m
  | _ => ""

/-- Whether the process whose id the file `f` holds has ended, or waits only for its parent to read
its status, within 5 seconds; false when `f` doesn't exist, so that the command never started the
process. -/
def ended (f : System.FilePath) : IO Bool := do
  unless ← f.pathExists do return false
  let pid := (← IO.FS.readFile f).trimAscii.toString
  for _ in [0:500] do
    match ← (IO.FS.readFile s!"/proc/{pid}/stat").toBaseIO with
    | .error _ => return true
    | .ok st => if ((st.splitOn ") ").getD 1 "").startsWith "Z" then return true
    IO.sleep 10
  return false

/-- Whether the host is Linux, whose `/proc` tells whether a process has ended and which file a
process writes its standard error to. -/
def onLinux : Bool := !System.Platform.isOSX && !System.Platform.isWindows

/-- Fails with `what` unless `ended f` is `want`, on Linux; checks nothing on other hosts, which have
no `/proc`. -/
def expectEnded (what : String) (f : System.FilePath) (want : Bool) : IO Unit := do
  if onLinux then
    unless (← ended f) == want do throw <| .userError s!"{what}: got {!want}, want {want}"

/-- Fails with `what` unless `got` equals `want`. -/
def expect {α : Type} [BEq α] [ToString α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw <| .userError s!"{what}: got {got}, want {want}"

/-- The diagnostic text of the stage at which run `r` stopped, if it gave one. -/
def detailOf (r : Run) : String := (r.result.incomplete.bind (·.detail)).getD ""

/-- The last line of `s` that isn't empty. -/
def lastLine (s : String) : String := ((s.splitOn "\n").filter (· != "")).getLastD ""

/-- Fails with `what` unless why run `r` stopped holds `part`. -/
def expectWhy (what : String) (r : Run) (part : String) : IO Unit :=
  unless ((whyOf r).splitOn part).length > 1 do throw <| .userError s!"{what}: stopped because {whyOf r}"

/-- The script that `plain` runs: every stage admits it, and it calls no AWS operation. -/
def plainScript : String :=
  "# scenario: plain\nfrom demo_task import report\n\ndef main():\n    report({}, {}, {})\n\nmain()\n"

/-- The script of the scenario `s`, which otherwise is `plainScript`. -/
def scenarioScript (s : String) : String :=
  s!"# scenario: {s}\nfrom demo_task import report\n\ndef main():\n    report(\{}, \{}, \{})\n\nmain()\n"

/-- A model that PySpec warns about: it drops the conditional expression of a postcondition. -/
def warnModel : String :=
  "@admit(lambda x, result: (result if x else 0) >= 0)\ndef f(x: int) -> int:\n    ...\n"

/-- The number of instructions among `is`, and in their regions at any depth, whose attributes hold
the key `py.hint.tags`. -/
private meta partial def hintTagsIn (is : Array (Instruction Py.env Info)) : Nat :=
  let key := StrataPython.Dyn.Facts.key ["hint", "tags"]
  is.foldl (init := 0) fun n i => match i with
    | .const info _ _ => n + (if info.attrs.any (·.1 == key) then 1 else 0)
    | .apply info _ _ _ _ _ regions =>
      n + (if info.attrs.any (·.1 == key) then 1 else 0) +
        regions.foldl (init := 0) fun k rg => k + rg.blocks.foldl (init := 0) fun j b => j + hintTagsIn b.instrs

/-- The number of instructions of module `m` whose attributes hold the key `py.hint.tags`. -/
def hintTags (m : Module Py.env Info) : Nat :=
  m.raw.funcs.foldl (init := 0) fun n fn => n + fn.blocks.foldl (init := 0) fun k b => k + hintTagsIn b.instrs

/-- A stand-in stage that keeps the module. -/
def keep (name : String) : Stage := { name, run := some fun _ m => .ok m }

/-- A stand-in stage that refuses with `rule`. -/
def refuse (name rule : String) : Stage :=
  { name, run := some fun _ _ => .refused { stage := name, rule := some rule, message := "refused" } }

end StrataPython.VerifyTestRuntime
