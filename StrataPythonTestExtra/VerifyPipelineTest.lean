/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Dyn.Verify.PipelineProps
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataDynTest.ScaleTiming

/-! # A verify run, on real trees, models and a test runtime

The test runtime is a folder written for each test, with the task model of the AWS scripts, the
Python dialect, a generated module and a list of scenarios, `fake.json`; its command is
`verify_fake_command.py` (in `StrataPythonTestExtra/verify_runtime/`), which does what the
scenario that the script's first line names says.

- The runtime: an unknown name; a valid runtime whose entry "model-values" is derived from three
  others; it runs a script that every stage admits up to the
  first stage that isn't in this build, "inline", with the rules that rule U leaves uncovered;
  without the rule set for scripts that call AWS, and with a task model that declares a class, rule
  U leaves more uncovered; a changed pinned file; a file that the manifest
  doesn't pin; an empty folder; a manifest for another runtime, and one without the trusted entry "use-rules"; the
  command exiting with 1 and with 3, running past
  the deadline, echoing another pin, writing no result.json or a malformed one, refusing, and
  writing far more on its standard error than a message quotes; a verified tree that differs from
  the admitted tree; a task model and a generated module that PySpec warns about; a generated module
  that PySpec can't read (a decorator that no model defines), with PySpec's text as the stage's detail; a
  generated module that imports a module of the clause forms; a task model with a ghost; a read
  function of the manifest without a clause form.
- The bytecode prefix: the command can't write a `.pyc` under it, even when the manifest's argv
  sets another one, and a `.pyc` beside a source on the import path doesn't run.
- The working folder: a `.pyc` in the working folder of the command, or of PySpec's interpreter
  wrapper, doesn't run; the run refuses an import path entry that is empty or leads to its working
  folder, and an interpreter's path through /proc. `throughKernel` refuses every path that `realpath`
  resolves to two files from two working folders.
- The test's own search of PATH for the interpreter skips a folder that holds no file of its name,
  a folder of its name and a file without execute permission, as a shell's does.
- PySpec's folders: a folder that the command makes in the run's private folder isn't used;
  two runs of a model that PySpec can't read give the same report.
- The stages: with stand-ins for the inlining pass and the comprehension-effects check, a run
  reaches the lowering; a refusal of either is "refused" at its stage.
- The clause checks, on modules that PySpec translates: the deny form `assert False` and
  `assert (False)` pass; a deny clause that is true in some state fails; for the requires forms,
  the generated module passes, and a weaker clause, a misspelled key, a read function without its
  clause, a clause on a function without a form, and a form with a keyword-only parameter fail;
  forms with two functions of one name, or a function without its tagged clause, are refused.
- The two trees, on trees that CPython parses and that the test rewrites as the runtime's command
  does: the pair passes, and so does a read that is a whole statement, and an unrewritten read
  without a record; each listed difference fails, and so do the admitted trees that name the read
  function (as a def, an exception's name or an import's alias), the read functions added to an
  import inside `main` or to a relative one, and two module-body imports of the generated module; a
  scale test at `n` and `4n` reads.
- The command's processes and environment: a command that runs past the deadline, one whose
  deadline has passed when it starts, one that starts a process and runs past the deadline, the same
  with both ignoring SIGTERM, and one that starts a process and exits, leave no process running,
  and the run doesn't wait for the last one's process; nor does it wait until the deadline for a
  process that the command starts in a session of its own and that keeps the command's standard
  error open; a command that writes on its standard error without end is stopped long before the
  deadline, and the file of its standard error is removed; the command can write no file larger
  than `maxFileBlocks` blocks; the command's interpreter gets exactly the arguments of
  `commandArgs`, and the command sees the environment `childEnv` (its names and its HOME; the
  shell that starts it adds PWD and SHLVL, and CPython adds LC_CTYPE), and so do PySpec's two
  launches of a Python process. Whether a process still runs, and which file the command's standard error goes
  to, are read from `/proc`, so these checks run on Linux only.
- Refusals with no facts: a script that the AWS rules refuse, whose module facts the translator
  can't get, is refused with the rules' refusal. -/

namespace StrataPython.VerifyPipelineExtraTest

open Lean StrataDDM
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)
open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify Strata.Dyn.ScaleTiming

/-! ## The test runtime -/

/-- A JSON array of strings. -/
private meta def strs (xs : List String) : Json := .arr (xs.map Json.str).toArray

/-- The clause forms of complete-listings, as the demo's manifest has them. -/
private meta def formsText : String :=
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
private meta def denyBody : String := "    assert False, \"read-only: dynamodb.DeleteTable may change the account\"\n"

/-- The body of the read function in the generated module. -/
private meta def readBody : String :=
  "    assert 'LastEvaluatedTableName' not in page, \"complete-listings: a dynamodb.ListTables answer's TableNames is read only when the answer has no LastEvaluatedTableName\"\n"

/-- A generated module: the forms' functions, with the read function's body `read`, DescribeRegions,
and DeleteTable with the body `deny`. -/
private meta def generated (deny : String := denyBody) (read : String := readBody) : String :=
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
private meta def demoTaskPath : System.FilePath := "StrataPythonTest/Admission/aws_scripts_models/demo_task.py"

/-- The trusted entries of the test runtime. -/
private meta def trustedEntries : List (String × String) :=
  [("aws-reads", "Every operation that may change the account requires False."),
   ("listing-reads", "A listing without a next-page token is complete."),
   ("model-frames", (roleSentences.find? (·.1 == "model-frames")).get!.2),
   ("model-values", (roleSentences.find? (·.1 == "answer-values")).get!.2),
   ("runtime-pinned", (roleSentences.find? (·.1 == "runtime-files")).get!.2),
   ("main-start", "The script runs once, as the module __main__."),
   ("use-rules", "The use rules and the call rewrite are correct.")]

/-- The trusted entries that the test runtime derives "model-values" from. -/
private meta def modelValuesFrom : List String := ["listing-reads", "use-rules", "model-frames"]

/-- The trusted entry `i` with the text `t`, as the test runtime's manifest writes it: "model-values"
with its `derivedFrom`. -/
private meta def entryJson (i t : String) : Json :=
  if i == "model-values" then
    Json.mkObj [("id", .str i), ("text", .str t), ("derivedFrom", .arr (modelValuesFrom.map Json.str).toArray)]
  else Json.mkObj [("id", .str i), ("text", .str t)]

/-- The claim rules of the test runtime, with the clause forms `forms`. -/
private meta def claims (forms : String := formsText) : Json := Json.mkObj [("properties", .arr #[
  Json.mkObj [("tag", "no-exception-escapes"), ("id", "no-exception-escapes"), ("shape", "escape")],
  Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"), ("trustedEntry", "aws-reads"),
    ("checkName", "write")],
  Json.mkObj [("tag", "complete-listings"), ("id", "complete-listings"), ("shape", "requires"),
    ("trustedEntry", "listing-reads"), ("forms", .str forms)]])]

/-- The profile of the test runtime's claim rules, with the generated module's entry. -/
private meta def profile : Profile :=
  { properties := (parseClaimRules (Json.mkObj [("claims", claims), ("trusted", .arr (trustedEntries.map fun (i, t) =>
      entryJson i t).toArray), ("reads", .arr #[])])).toOption.get!.properties,
    trusted := trustedEntries.map fun (i, t) => .text i t }

/-- The empty entries of a run that generates no module. -/
private meta def noEntries : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj []), ("operations", Json.mkObj [])]

/-- The entries of a run that calls DescribeRegions. -/
private meta def awsEntries : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj [("_pyhard_call_ec2_DescribeRegions", "ec2 DescribeRegions")]),
  ("operations", Json.mkObj [("_pyhard_call_ec2_DescribeRegions",
    Json.mkObj [("kind", "call"), ("access", "read-only"), ("raises", "Exception")])])]

/-- The byte ranges of the occurrences of `sub` in `text`. -/
private meta def rangesOf (text sub : String) : List (Nat × Nat) :=
  let b := text.toUTF8
  let s := sub.toUTF8
  (List.range (b.size + 1 - s.size)).filterMap fun i =>
    if b.extract i (i + s.size) == s then some (i, i + s.size) else none

/-- A script that every stage admits: it calls DescribeRegions, and reports. -/
private meta def awsScript : String :=
  "# scenario: aws\nfrom _pyhard_aws import _pyhard_call_ec2_DescribeRegions\nfrom demo_task import report, report_unavailable\n\n" ++
  "def main():\n    try:\n        resp = _pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})\n" ++
  "    except Exception:\n        report_unavailable()\n        return\n    report({}, {}, {})\n\nmain()\n"

/-- The script of the scenario "badrecord": `awsScript`, whose record names another function. -/
private meta def badRecordScript : String := awsScript.replace "# scenario: aws" "# scenario: badrecord"

/-- A call record of `fn` for the text `call` of `script`. -/
private meta def callRecord (script call fn op : String) : Json :=
  let (s, e) := (rangesOf script call).head!
  Json.mkObj [("start", toJson s), ("stop", toJson e), ("function", .str fn), ("operation", .str op), ("kind", "call")]

/-- The generated module as a scenario lists it. -/
private meta def awsModule : Json :=
  .arr #[Json.mkObj [("name", "_pyhard_aws"), ("file", "_pyhard_aws.py"), ("from", "generated/_pyhard_aws.py")]]

/-- The scenarios of the test command. -/
private meta def scenarios : Json := Json.mkObj [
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
private meta def runtimeFiles (task gen : String) : List (String × ByteArray) :=
  [("demo_task.py", task.toUTF8), ("dialect.st.ion", StrataPython.Python.toIon),
   ("fake.json", scenarios.compress.toUTF8), ("generated/_pyhard_aws.py", gen.toUTF8)]

/-- The manifest of the test runtime named `name` for the files `files`, with the members of
`change` in place of its own. -/
private meta def manifestOf (name : String) (files : List (String × ByteArray))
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
private meta def writeRuntime (dir : System.FilePath) (files : List (String × ByteArray)) (manifest : Json) :
    IO System.FilePath := do
  let rt := dir / "runtimes" / "test" / "1"
  for (p, b) in files do
    let f := rt / p
    if let some parent := f.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile f b
  IO.FS.writeFile (rt / "manifest.json") manifest.compress
  return dir / "runtimes"

/-- The import path of the run's Python children: the caller's, then the test command's folder. -/
private meta def pythonPath : IO (List String) := do
  let cwd ← IO.currentDir
  let env := ((← IO.getEnv "PYTHONPATH").getD "").splitOn ":" |>.filter (!·.isEmpty)
  return env ++ [(cwd / "StrataPythonTestExtra" / "verify_runtime").toString]

/-- The request for the script `source` on the runtime `runtime`. -/
private meta def request (source : String) (runtime : String := "test/1") : RequestRead :=
  let j := Json.mkObj [("runtime", .str runtime), ("budgetSeconds", toJson (60 : Nat)), ("filename", "task.py"),
    ("source", .str source)]
  match Request.read j.compress.toUTF8 with
  | .ok r => r
  | .error e => { request := { runtime := e, budgetSeconds := 0, filename := "" }, source := none, refusals := #[] }

/-- Whether `p` is a regular file, after links, with execute permission for the caller: the files
that a shell's search of PATH takes. -/
private meta def isCommand (p : System.FilePath) : IO Bool := do
  let .ok m ← p.metadata.toBaseIO | return false
  if m.type != .file then return false
  return (← IO.Process.output { cmd := "/usr/bin/test", args := #["-x", p.toString] }).exitCode == 0

/-- `python` as an absolute path, found as a shell finds a command: a name with a '/' from the
working folder, and a bare name as the first regular file with execute permission in the absolute
folders of `path`, folders separated by ':' as in PATH, in order. -/
private meta def absolutePythonIn (path : String) (python : System.FilePath) : IO System.FilePath := do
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
private meta def absolutePython (python : System.FilePath) : IO System.FilePath := do
  absolutePythonIn ((← IO.getEnv "PATH").getD "") python

-- `absolutePythonIn` skips a folder without `py`, a folder named `py` and a file without execute
-- permission, keeps a link to an executable file as the link's path, and fails when no folder of
-- PATH holds one.
/-- info: x/py
l/py
the interpreter py isn't an executable file in an absolute folder of PATH -/
#guard_msgs in
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  IO.FS.createDirAll (dir / "e")
  IO.FS.createDirAll (dir / "d" / "py")
  IO.FS.createDirAll (dir / "n")
  IO.FS.writeFile (dir / "n" / "py") ""
  IO.FS.createDirAll (dir / "x")
  IO.FS.writeFile (dir / "x" / "py") ""
  IO.setAccessRights (dir / "x" / "py") { user := { read := true, execution := true } }
  IO.FS.createDirAll (dir / "l")
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "x" / "py").toString, (dir / "l" / "py").toString] }
  let path (ds : List String) := ":".intercalate (ds.map fun d => (dir / System.FilePath.mk d).toString)
  let rel (p : System.FilePath) := (p.toString.drop (dir.toString.length + 1)).toString
  IO.println (rel (← absolutePythonIn (path ["e", "d", "n", "x"]) "py"))
  IO.println (rel (← absolutePythonIn (path ["e", "d", "n", "l", "x"]) "py"))
  try discard <| absolutePythonIn (path ["e", "d", "n"]) "py" catch e => IO.println e

/-- Runs `action` as `withPython` does, with the interpreter's absolute path. -/
private meta def withAbsPython (action : System.FilePath → IO Unit) : IO Unit :=
  withPython fun python => do action (← absolutePython python)

/-- The run of `source` with the runtimes under `runtimes`, a deadline `ms` milliseconds away, and
the stages `stages`, with the folders `pathFirst` first on the import path. -/
private meta def runScript (python : System.FilePath) (runtimes : System.FilePath) (source : String)
    (ms : Nat := 60000) (stages : List Stage := stageList) (runtime : String := "test/1")
    (pathFirst : List String := []) : IO Run := do
  let cfg : Config := { runtimes, python := python.toString, pythonPath := pathFirst ++ (← pythonPath),
                        deadline := (← IO.monoMsNow) + ms, stages }
  run cfg (request source runtime)

/-- A run's decision, reason and stage, then each refusal's stage, rule and line. -/
private meta def summary (r : Run) : String :=
  let o := Outcome.of r.result
  s!"{o.decision.text} {reasonOf o} {(stageOf o).getD "-"}" ++ String.join (r.result.refusals.toList.map fun f =>
    s!" | {f.stage} {f.rule.getD "-"}")

/-- Why run `r` stopped, in words, if it did. -/
private meta def whyOf (r : Run) : String :=
  match r.result.incomplete with
  | some { why := .internal m, .. } | some { why := .invalidSetup m, .. } | some { why := .failed m, .. } => m
  | _ => ""

/-- Whether the process whose id the file `f` holds has ended, or waits only for its parent to read
its status, within 5 seconds; false when `f` doesn't exist, so that the command never started the
process. -/
private meta def ended (f : System.FilePath) : IO Bool := do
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
private meta def onLinux : Bool := !System.Platform.isOSX && !System.Platform.isWindows

/-- Fails with `what` unless `ended f` is `want`, on Linux; checks nothing on other hosts, which have
no `/proc`. -/
private meta def expectEnded (what : String) (f : System.FilePath) (want : Bool) : IO Unit := do
  if onLinux then
    unless (← ended f) == want do throw <| .userError s!"{what}: got {!want}, want {want}"

/-- Fails with `what` unless `got` equals `want`. -/
private meta def expect {α : Type} [BEq α] [ToString α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw <| .userError s!"{what}: got {got}, want {want}"

/-- The diagnostic text of the stage at which run `r` stopped, if it gave one. -/
private meta def detailOf (r : Run) : String := (r.result.incomplete.bind (·.detail)).getD ""

/-- The last line of `s` that isn't empty. -/
private meta def lastLine (s : String) : String := ((s.splitOn "\n").filter (· != "")).getLastD ""

/-- Fails with `what` unless why run `r` stopped holds `part`. -/
private meta def expectWhy (what : String) (r : Run) (part : String) : IO Unit :=
  unless ((whyOf r).splitOn part).length > 1 do throw <| .userError s!"{what}: stopped because {whyOf r}"

/-- The script that `plain` runs: every stage admits it, and it calls no AWS operation. -/
private meta def plainScript : String :=
  "# scenario: plain\nfrom demo_task import report\n\ndef main():\n    report({}, {}, {})\n\nmain()\n"

/-- The script of the scenario `s`, which otherwise is `plainScript`. -/
private meta def scenarioScript (s : String) : String :=
  s!"# scenario: {s}\nfrom demo_task import report\n\ndef main():\n    report(\{}, \{}, \{})\n\nmain()\n"

/-- A model that PySpec warns about: it drops the conditional expression of a postcondition. -/
private meta def warnModel : String :=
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
private meta def hintTags (m : Module Py.env Info) : Nat :=
  m.raw.funcs.foldl (init := 0) fun n fn => n + fn.blocks.foldl (init := 0) fun k b => k + hintTagsIn b.instrs

/-- A stand-in stage that keeps the module. -/
private meta def keep (name : String) : Stage := { name, run := some fun _ m => .ok m }

/-- A stand-in stage that refuses with `rule`. -/
private meta def refuse (name rule : String) : Stage :=
  { name, run := some fun _ _ => .refused { stage := name, rule := some rule, message := "refused" } }

/-! ## Runs with the test runtime -/

#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  -- An unknown runtime is refused.
  expect "unknown" (summary (← runScript python runtimes plainScript (runtime := "test/2")))
    "refused refused - | input unknown-runtime"
  -- A script that every stage admits runs to the inlining pass, which isn't in this build.
  let r ← runScript python runtimes awsScript
  expect "aws" (summary r) "no-verdict stage-missing inline"
  expect "aws checks" (r.result.shapeChecks.toList.map fun c => (c.tag, c.result == .passed))
    [("read-only", true), ("complete-listings", true)]
  -- Rule U clears every rule but those that need the lowering or the comprehension-effects check,
  -- which this build doesn't have.
  expect "aws rules" (r.result.uncoveredRules.toList.map (·.rule))
    ["nan-key", "comprehension-effects", "model-special-methods"]
  expect "aws sha" r.runtimeSha256 (some (Strata.Dyn.Util.Sha256.hex (← IO.FS.readBinFile (runtimes / "test" / "1" / "manifest.json"))))
  -- The run keeps the entries that "model-values" is derived from, for the report.
  expect "aws derived" r.derivedFrom [("model-values", modelValuesFrom)]
  expect "plain" (summary (← runScript python runtimes plainScript)) "no-verdict stage-missing inline"
  -- The command's exits and outputs.
  for (s, want, why) in [("exit1", "no-verdict internal runtime", "exited with 1"),
      ("exit3", "no-verdict runtime-invalid runtime", "refused its pin"),
      ("none", "no-verdict internal runtime", "result.json can't be read"),
      ("malformed", "no-verdict internal runtime", "result.json is not JSON"),
      ("pin", "no-verdict internal runtime", "another pin"),
      ("refuse", "refused refused - | use-rules listing-use", ""),
      ("changed", "no-verdict internal runtime", "the trees differ")] do
    let r ← runScript python runtimes (scenarioScript s)
    expect s (summary r) want
    unless why.isEmpty do expectWhy s r why
  -- A command that writes far more on its standard error than a message quotes: the run reads only
  -- the excerpt.
  let r ← runScript python runtimes (scenarioScript "noisy")
  expect "noisy" (summary r) "no-verdict internal runtime"
  expect "noisy excerpt" (decide ((whyOf r).utf8ByteSize ≤ stderrExcerpt + 100)) true
  expectWhy "noisy" r "exited with 1: eeee"
  -- A command that writes on its standard error without end is stopped once the file holds more
  -- than `maxStderrBytes`, long before the deadline, 300 s away, and the file is removed (checked
  -- on Linux, where the command reads the file's path from `/proc`).
  let pathFile := dir / "stderr.path"
  let t0 ← IO.monoMsNow
  let r ← runScript python runtimes (scenarioScript "flood") (ms := 300000)
  expect "flood" (summary r) "no-verdict internal runtime"
  expectWhy "flood" r "wrote more than 64 MiB on its standard error"
  expect "flood stopped" (decide ((← IO.monoMsNow) - t0 < 100000)) true
  if onLinux then
    let path ← IO.FS.readFile pathFile
    expect "flood, its file" (path.endsWith "/stderr") true
    expect "flood, file removed" (← System.FilePath.pathExists path) false
  -- The command and its processes can write no file larger than `maxFileBlocks` blocks of 512
  -- bytes: the scenario writes its limits of a file's size on its standard error and exits with 1.
  expectWhy "fsize" (← runScript python runtimes (scenarioScript "fsize")) s!"exited with 1: [{maxFileBlocks * 512}, "
  -- The command's interpreter gets `commandArgs` with the run's folders, which the argument after
  -- `--source` names, after its own name (which a wrapper of the interpreter may change): the
  -- scenario writes them on its standard error and exits with 1.
  let r ← runScript python runtimes (scenarioScript "argv")
  let got : List String := match Json.parse ((whyOf r).drop "the runtime's command exited with 1: ".length).toString with
    | .ok (.arr a) => a.toList.map fun j => j.getStr?.toOption.getD ""
    | _ => []
  let run := ((got.dropWhile (· != "--source")).getD 1 "").dropEnd "/in/source.bytes".length |>.toString
  let rtDir ← IO.FS.realPath (runtimes / "test" / "1")
  let sha := Strata.Dyn.Util.Sha256.hex (← IO.FS.readBinFile (rtDir / "manifest.json"))
  expect "argv" (got.drop 1) ["-P", "-X", "pycache_prefix=/dev/null/no-bytecode", "-B", "-S", "-m", "verify_fake_command",
    "--runtime-dir", rtDir.toString, "--source", s!"{run}/in/source.bytes", "--out", s!"{run}/out", "--pin-sha256", sha]
  -- A record whose function isn't the function that the call at its range calls.
  let r ← runScript python runtimes badRecordScript
  expect "bad record" (summary r) "no-verdict internal runtime"
  expectWhy "bad record" r "names '_pyhard_call_nope', but the call there is of '_pyhard_call_ec2_DescribeRegions'"
  -- Every refusal at once: admission's (an import of boto3) and the translator's (a generator).
  let r ← runScript python runtimes (plainScript ++ "import boto3\n\ndef g():\n    yield 1\n")
  expect "all refusals" ((summary r).startsWith "refused refused -") true
  expect "all stages" (r.result.refusals.toList.map (·.stage)).eraseDups ["admission", "translate"]
  -- A command that runs past the deadline is stopped, long before its 120 s sleep ends; so is one
  -- whose deadline has passed when it starts, before it has made its process group.
  let t0 ← IO.monoMsNow
  expect "sleep" (summary (← runScript python runtimes (scenarioScript "sleep") (ms := 2000))) "no-verdict budget runtime"
  expect "sleep stopped" (decide ((← IO.monoMsNow) - t0 < 60000)) true
  let t0 ← IO.monoMsNow
  expect "sleep, deadline passed" (summary (← runScript python runtimes (scenarioScript "sleep") (ms := 0)))
    "no-verdict budget runtime"
  expect "sleep, deadline passed, stopped" (decide ((← IO.monoMsNow) - t0 < 60000)) true
  -- A command that starts a process and runs past the deadline: the process is stopped with it. The
  -- deadline leaves a loaded machine time to start the command and its process.
  let pidFile := dir / "grandchild.pid"
  let t0 ← IO.monoMsNow
  if ← pidFile.pathExists then IO.FS.removeFile pidFile
  expect "grandchild" (summary (← runScript python runtimes (scenarioScript "grandchild") (ms := 30000)))
    "no-verdict budget runtime"
  expect "grandchild stopped" (decide ((← IO.monoMsNow) - t0 < 100000)) true
  expect "grandchild started" (← pidFile.pathExists) true
  expectEnded "grandchild ended" pidFile true
  -- A command and a process that it starts, both ignoring SIGTERM, past the deadline: both are
  -- stopped, since every process of the group gets SIGKILL.
  if ← pidFile.pathExists then IO.FS.removeFile pidFile
  let t0 ← IO.monoMsNow
  expect "trapterm" (summary (← runScript python runtimes (scenarioScript "trapterm") (ms := 30000)))
    "no-verdict budget runtime"
  expect "trapterm stopped" (decide ((← IO.monoMsNow) - t0 < 100000)) true
  expect "trapterm started" (← pidFile.pathExists) true
  expectEnded "trapterm ended" pidFile true
  -- A command that starts a process, leaves it running with the command's standard error, and
  -- exits: the run doesn't wait for the process until the deadline, 300 s away, and stops it.
  if ← pidFile.pathExists then IO.FS.removeFile pidFile
  let t0 ← IO.monoMsNow
  expect "grandexit" (summary (← runScript python runtimes (scenarioScript "grandexit") (ms := 300000)))
    "no-verdict stage-missing inline"
  expect "grandexit, no wait" (decide ((← IO.monoMsNow) - t0 < 200000)) true
  expect "grandexit started" (← pidFile.pathExists) true
  expectEnded "grandexit ended" pidFile true
  -- A command that starts a process in a session of its own, which the stop of the command's group
  -- doesn't reach and which keeps the command's standard error open, and exits: the run reads the
  -- standard error from its file once the command has exited, so it goes on long before the
  -- deadline, 300 s away. The process still runs after the run, and the test stops it.
  if ← pidFile.pathExists then IO.FS.removeFile pidFile
  let t0 ← IO.monoMsNow
  try
    expect "own session" (summary (← runScript python runtimes (scenarioScript "ownsession") (ms := 300000)))
      "no-verdict stage-missing inline"
    expect "own session, no wait" (decide ((← IO.monoMsNow) - t0 < 200000)) true
    expect "own session started" (← pidFile.pathExists) true
    expectEnded "own session, not stopped" pidFile false
  finally
    if ← pidFile.pathExists then
      discard <| IO.Process.output { cmd := "kill", args := #["-KILL", (← IO.FS.readFile pidFile).trimAscii.toString] }
  -- The same with a command that writes on its standard error and exits with 1: the run quotes
  -- what the command wrote, at once, although the process still holds the file.
  if ← pidFile.pathExists then IO.FS.removeFile pidFile
  let t0 ← IO.monoMsNow
  try
    let r ← runScript python runtimes (scenarioScript "ownnoisy") (ms := 300000)
    expect "own session, noisy" (summary r) "no-verdict internal runtime"
    expectWhy "own session, noisy" r "exited with 1: eeeee"
    expect "own session, noisy, no wait" (decide ((← IO.monoMsNow) - t0 < 200000)) true
    expect "own session, noisy, started" (← pidFile.pathExists) true
    expectEnded "own session, noisy, not stopped" pidFile false
  finally
    if ← pidFile.pathExists then
      discard <| IO.Process.output { cmd := "kill", args := #["-KILL", (← IO.FS.readFile pidFile).trimAscii.toString] }
  -- The command sees none of the caller's variables: it sees the names that the interpreter sees
  -- when a shell starts it with only `childEnv` (the interpreter's own wrapper and CPython add a few,
  -- e.g. LC_CTYPE), and the home folder /dev/null/no-home, although this test's environment holds
  -- other names and another HOME. The scenario writes the names that it sees and its HOME on its
  -- standard error and exits with 1.
  let baseArgs := #["-c",
    "exec \"$0\" -S -c 'import os, json, sys; sys.stderr.write(json.dumps([sorted(os.environ), os.environ.get(\"HOME\")]))'",
    python.toString]
  let baseEnv := childEnv (← pythonPath)
  let base ← IO.Process.output { cmd := "/bin/sh", args := baseArgs, env := baseEnv, inheritEnv := false }
  expect "env: another HOME in the test" ((← IO.getEnv "HOME") != some "/dev/null/no-home") true
  expect "env: the base's HOME" (base.stderr.endsWith ", \"/dev/null/no-home\"]") true
  expectWhy "env" (← runScript python runtimes (scenarioScript "env")) s!"exited with 1: {base.stderr}"
  -- The refusal's range is the command's line and columns.
  let r ← runScript python runtimes (scenarioScript "refuse")
  expect "refuse site" ((r.result.refusals[0]!.site).map fun s => (s.start, s.stop))
    (some ((rangesOf (scenarioScript "refuse") "import")[0]!.1, (rangesOf (scenarioScript "refuse") "import")[0]!.1 + 6))

-- Rule U's evidence: without the rule set for scripts that call AWS in the manifest, no entry
-- clears a rule; a task model with a class keeps getitem-iteration uncovered too.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files [("admission", strs [])])
  let r ← runScript python runtimes awsScript
  expect "no aws rules" (summary r) "no-verdict stage-missing inline"
  expect "no aws rules: uncovered" (r.result.uncoveredRules.toList.map (·.rule))
    (Admission.AnalysisRule.all.map (·.id))
  let files := runtimeFiles (task ++ "\n\nclass Extra:\n    def m(self) -> None:\n        ...\n") (generated)
  let runtimes ← writeRuntime (dir / "class") files (manifestOf "test/1" files)
  let r ← runScript python runtimes awsScript
  expect "model class" (summary r) "no-verdict stage-missing inline"
  expect "model class: uncovered" (r.result.uncoveredRules.toList.map (·.rule))
    ["getitem-iteration", "nan-key", "comprehension-effects", "model-special-methods"]

-- The runtime's folder: a changed pinned file, a file that the manifest doesn't pin, an empty folder,
-- a manifest for another runtime, and a manifest without the trusted entry "use-rules".
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  IO.FS.writeFile (runtimes / "test" / "1" / "demo_task.py") (task ++ "\n")
  let r ← runScript python runtimes plainScript
  expect "changed file" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "changed file" r "doesn't have its sha256"
  IO.FS.writeFile (runtimes / "test" / "1" / "demo_task.py") task
  IO.FS.createDirAll (runtimes / "test" / "1" / "__pycache__")
  IO.FS.writeFile (runtimes / "test" / "1" / "__pycache__" / "x.pyc") ""
  let r ← runScript python runtimes plainScript
  expect "unpinned file" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "unpinned file" r "which the manifest doesn't pin"
  IO.FS.removeDirAll (runtimes / "test" / "1" / "__pycache__")
  -- An empty folder holds no file that a pin covers, but the command can see it.
  IO.FS.createDirAll (runtimes / "test" / "1" / "empty")
  let r ← runScript python runtimes plainScript
  expect "empty folder" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "empty folder" r "holds the empty folder 'empty'"
  IO.FS.removeDirAll (runtimes / "test" / "1" / "empty")
  -- A folder whose only entry is an empty folder.
  IO.FS.createDirAll (runtimes / "test" / "1" / "outer" / "inner")
  let r ← runScript python runtimes plainScript
  expect "nested empty folder" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "nested empty folder" r "holds the empty folder 'outer/inner'"
  IO.FS.removeDirAll (runtimes / "test" / "1" / "outer")
  -- A folder whose only entry is a symbolic link to an empty folder outside the runtime.
  IO.FS.createDirAll (dir / "elsewhere")
  IO.FS.createDirAll (runtimes / "test" / "1" / "outer")
  -- Without the link, the run would name the empty folder 'outer' instead.
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "elsewhere").toString,
    (runtimes / "test" / "1" / "outer" / "link").toString] }
  let r ← runScript python runtimes plainScript
  expect "link to an empty folder" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "link to an empty folder" r "holds the empty folder 'outer/link'"
  IO.FS.removeDirAll (runtimes / "test" / "1" / "outer")
  -- A runtime folder with no entry at all. `findRuntime` never gives `listFolder` such a folder: it
  -- reads manifest.json there first.
  IO.FS.createDirAll (dir / "bare")
  expect "empty runtime folder" (match ← listFolder (dir / "bare") with | .ok _ => "ok" | .error e => e)
    "the runtime's folder is empty"
  expect "back" (summary (← runScript python runtimes plainScript)) "no-verdict stage-missing inline"
  -- A folder of the runtime that can't be read.
  let locked := runtimes / "test" / "1" / "locked"
  IO.FS.createDirAll locked
  IO.setAccessRights locked {}
  let r ← runScript python runtimes plainScript
  IO.setAccessRights locked { user := { read := true, write := true, execution := true } }
  IO.FS.removeDirAll locked
  expect "locked folder" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "locked folder" r "the runtime's folder 'locked' can't be read"
  IO.FS.writeFile (runtimes / "test" / "1" / "manifest.json") (manifestOf "other/1" files).compress
  let r ← runScript python runtimes plainScript
  expect "other runtime" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "other runtime" r "the manifest names the runtime 'other/1'"
  -- Without "use-rules", and without the derivedFrom that names it.
  let noUseRules := trustedEntries.filter (·.1 != "use-rules")
  IO.FS.writeFile (runtimes / "test" / "1" / "manifest.json") (manifestOf "test/1" files
    [("trusted", .arr (noUseRules.map fun (i, t) => Json.mkObj [("id", .str i), ("text", .str t)]).toArray)]).compress
  let r ← runScript python runtimes plainScript
  expect "no use-rules" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "no use-rules" r "the manifest has no trusted entry 'use-rules'"

-- Models that PySpec warns about, and a task model with a ghost: no verdict, by the model's origin.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let warned := runtimeFiles (task ++ "\n" ++ warnModel) (generated)
  let runtimes ← writeRuntime (dir / "a") warned (manifestOf "test/1" warned)
  let r ← runScript python runtimes plainScript
  expect "task warns" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "task warns" r "PySpec warns about the model of 'demo_task'"
  let genWarned := runtimeFiles task (generated ++ "\n" ++ warnModel)
  let runtimes ← writeRuntime (dir / "b") genWarned (manifestOf "test/1" genWarned)
  let r ← runScript python runtimes awsScript
  expect "generated warns" (summary r) "no-verdict internal pyspec"
  expectWhy "generated warns" r "PySpec warns about the model of '_pyhard_aws'"
  let ghosted := runtimeFiles (task ++ "\nghost(name=\"ok\", type=bool, init=True)\n") (generated)
  let runtimes ← writeRuntime (dir / "c") ghosted (manifestOf "test/1" ghosted)
  let r ← runScript python runtimes plainScript
  expect "ghost" (summary r) "no-verdict runtime-invalid runtime"
  expectWhy "ghost" r "declares or names the ghost"

/-- The report of run `r`, with fixed values for what the run doesn't give. -/
private meta def reportOf (r : Run) : String :=
  let solver : Solver := { name := "z3", version := "4.12.6", timeoutSeconds := 5, incremental := false }
  let ctx : Context :=
    { profile := r.profile.getD profile, filename := "task.py", sourceSha256 := none,
      runtimeName := "test/1", runtimeSha256 := r.runtimeSha256.getD "", pyhard := "build", solver,
      derivedFrom := r.derivedFrom }
  r.reportText ctx

-- A generated module that PySpec can't read: a decorator, `@pyhard_unknown_marker`, that no model defines.
-- The run has no verdict, at stage "pyspec", with PySpec's own text as the detail, in which the
-- model's file is in PySpec's folder, `<pyspec>/`; with stand-ins for every later stage too. Two
-- runs give the same report, byte for byte.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let gen := (generated).replace "def _pyhard_call_ec2_DescribeRegions"
    "@pyhard_unknown_marker\ndef _pyhard_call_ec2_DescribeRegions"
  let line := ((gen.splitOn "@pyhard_unknown_marker")[0]!.splitOn "\n").length
  let files := runtimeFiles task gen
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  for stages in [stageList, [refToRegStage, keep "inline", keep "comprehension-effects"]] do
    let r ← runScript python runtimes awsScript (stages := stages)
    expect "unreadable model" (summary r) "no-verdict internal pyspec"
    expect "unreadable model detail" ((detailOf r).splitOn "\n" |>.take 2)
      ["Translation errors:", s!"<pyspec>/models/_pyhard_aws.py:{line}:2-23: Unknown identifier pyhard_unknown_marker."]
    expect "unreadable model report" (stageDetailOf (Outcome.of r.result)) (some (detailOf r))
    expect "unreadable model never proved" ((Outcome.of r.result).decision == .proved) false
  let first ← runScript python runtimes awsScript
  let second ← runScript python runtimes awsScript
  expect "unreadable model, two reports" (reportOf first == reportOf second) true
  -- The report's source hash is the run's, of the script's bytes, although the context gives none.
  expect "the script's hash" first.sourceSha256 (some (Strata.Dyn.Util.Sha256.hex awsScript.toUTF8))
  expect "the report's hash" (((reportOf first).splitOn
    s!"\"sha256\":\"{Strata.Dyn.Util.Sha256.hex awsScript.toUTF8}\"").length) 2
  expect "unreadable model, the report's detail" (((reportOf first).splitOn
    "\"stageDetail\":\"Translation errors:\\n<pyspec>/models/_pyhard_aws.py:").length) 2

-- Both of PySpec's launches of a Python process (the module itself, and the module that it imports)
-- get only `childEnv`: an interpreter that writes the names and the HOME of its environment before it
-- runs the real one records, for each launch, the names and the HOME that a shell started with only
-- `childEnv` gives (the shell adds `_`).
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let gen := "from _pyhard_forms_0 import _pyhard_shape_dynamodb_ListTablesOutput as _forms_shape\n" ++ generated
  let models := dir / "models"
  IO.FS.createDirAll models
  IO.FS.createDirAll (dir / "sigs")
  IO.FS.writeFile (models / "_pyhard_aws.py") gen
  IO.FS.writeFile (models / "_pyhard_forms_0.py") formsText
  let record := dir / "envs"
  let probe := dir / "probe.sh"
  let envLine := "import os, json; print(json.dumps([sorted(k for k in os.environ if k != '_'), os.environ.get('HOME')]))"
  IO.FS.writeFile probe s!"#!/bin/sh\n'{python}' -S -c \"{envLine}\" >> '{record}'\nexec '{python}' \"$@\"\n"
  IO.setAccessRights probe { user := { read := true, write := true, execution := true } }
  let env := childEnv (← pythonPath)
  discard <| loadModelSet probe.toString env models (dir / "sigs") "_pyhard_aws" .generated
  let baseArgs := #["-c", s!"exec \"$0\" -S -c \"{envLine}\"", python.toString]
  let base ← IO.Process.output { cmd := "/bin/sh", args := baseArgs, env, inheritEnv := false }
  let lines := ((← IO.FS.readFile record).splitOn "\n").filter (· != "")
  expect "launches" lines.length 2
  expect "launch environments" lines [base.stdout.trimAscii.toString, base.stdout.trimAscii.toString]

-- A generated module that imports from a module of the clause forms: refused when PySpec finds the
-- forms module, and no verdict in a run, whose folder of models holds no forms module.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let gen := "from _pyhard_forms_0 import _pyhard_shape_dynamodb_ListTablesOutput as _forms_shape\n" ++ generated
  let models := dir / "models"
  IO.FS.createDirAll models
  IO.FS.createDirAll (dir / "sigs")
  IO.FS.writeFile (models / "_pyhard_aws.py") gen
  IO.FS.writeFile (models / "_pyhard_forms_0.py") formsText
  match ← loadModelSet python.toString (childEnv (← pythonPath)) models (dir / "sigs") "_pyhard_aws" .generated with
  | .ok _ => throw <| .userError "a model set that imports the forms is loaded"
  | .error e =>
    expect "imports the forms" e.message "the model set of '_pyhard_aws' imports the module '_pyhard_forms_0' of the clause forms"
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task gen
  let runtimes ← writeRuntime (dir / "rt") files (manifestOf "test/1" files)
  expect "imports the forms, run" (summary (← runScript python runtimes awsScript)) "no-verdict internal pyspec"

-- A read function of the manifest without a clause form: with the read function's requires and
-- without it, the runtime is invalid.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let noReadForm := (formsText.splitOn "def _pyhard_read_dynamodb_ListTables_TableNames")[0]!
  for (k, gen) in [("a", generated), ("b", generated (read := "    ...\n"))] do
    let files := runtimeFiles task gen
    let runtimes ← writeRuntime (dir / k) files (manifestOf "test/1" files [("claims", claims noReadForm)])
    let r ← runScript python runtimes awsScript (stages := [refToRegStage, keep "inline", keep "comprehension-effects"])
    expect "read without form" (summary r) "no-verdict runtime-invalid runtime"
    expectWhy "read without form" r "the manifest's read function '_pyhard_read_dynamodb_ListTables_TableNames' has no clause form"

-- The command's attempt to write a .pyc under its bytecode prefix fails with ENOTDIR, since the
-- prefix is below /dev/null, also when the manifest's argv sets another prefix after PyHard's. PySpec's
-- folders aren't in the run's private folder: a folder `pyspec` that the command makes there changes
-- nothing.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  let r ← runScript python runtimes (scenarioScript "plantpyc")
  expectWhy "planted pyc" r "exited with 1: prefix /dev/null/no-bytecode, errno 20"
  expect "made folder" (summary (← runScript python runtimes (scenarioScript "makefolder"))) "no-verdict stage-missing inline"
  let own ← writeRuntime (dir / "own") files (manifestOf "test/1" files
    [("argv", strs ["{python}", "-X", "pycache_prefix=pyc", "-B", "-S", "-m", "verify_fake_command"])])
  expectWhy "own prefix" (← runScript python own (scenarioScript "plantpyc")) "exited with 1: prefix /dev/null/no-bytecode, errno 20"

/-- A Python program that copies the package folder `argv[1]` to `argv[2]` without its `__pycache__`
folders, and writes, in the copy's `__pycache__`, an unchecked `.pyc` that raises, for each of
`gen.py` and `pythonast.py`. -/
private meta def plantBeside : String :=
  "import importlib._bootstrap_external as b, importlib.util, os, shutil, sys\n" ++
  "src, dst = sys.argv[1], sys.argv[2]\n" ++
  "shutil.copytree(src, dst, ignore=shutil.ignore_patterns('__pycache__'))\n" ++
  "os.mkdir(os.path.join(dst, '__pycache__'))\n" ++
  "for m in ['gen', 'pythonast']:\n" ++
  "    origin = os.path.join(dst, m + '.py')\n" ++
  "    code = compile(\"raise ImportError('a planted .pyc ran')\", origin, 'exec')\n" ++
  "    data = b._code_to_hash_pyc(code, importlib.util.source_hash(open(origin, 'rb').read()), checked=False)\n" ++
  "    name = m + '.' + sys.implementation.cache_tag + '.pyc'\n" ++
  "    open(os.path.join(dst, '__pycache__', name), 'wb').write(data)\n"

/-- A Python program that writes, in the folder `argv[1]`, a `.pyc` without a source for the module
`argv[2]`, which raises when it runs. -/
private meta def plantSourceless : String :=
  "import importlib._bootstrap_external as b, os, sys\n" ++
  "code = compile(\"raise ImportError('a planted .pyc ran')\", sys.argv[2], 'exec')\n" ++
  "open(os.path.join(sys.argv[1], sys.argv[2] + '.pyc'), 'wb').write(b._code_to_timestamp_pyc(code))\n"

-- No Python child of the run has its working folder on its import path: the command writes, in its
-- working folder, a .pyc without a source that would raise, and its import of that name finds
-- nothing. In a Python started in a folder that holds the same .pyc, the import runs it.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  expectWhy "plant in cwd" (← runScript python runtimes (scenarioScript "plantcwd"))
    "exited with 1: the working folder's .pyc didn't run"
  -- /proc/self/cwd names each process's own working folder. The run resolves it once, to its own
  -- working folder, where PySpec's children run, and refuses it; so does the folder itself.
  if onLinux then
    let r ← runScript python runtimes (scenarioScript "plantcwd") (pathFirst := ["/proc/self/cwd"])
    expect "proc cwd entry" (summary r) "no-verdict internal input"
    expectWhy "proc cwd entry" r "leads to the working folder of PySpec's children"
  let r ← runScript python runtimes (scenarioScript "plantcwd") (pathFirst := [(← IO.currentDir).toString])
  expectWhy "cwd entry" r "leads to the working folder of PySpec's children"
  -- An interpreter's path through /proc may lead each process to another file: refused.
  if onLinux then
    let cfg : Config := { runtimes, python := "/proc/self/root" ++ python.toString, pythonPath := ← pythonPath,
                          deadline := (← IO.monoMsNow) + 60000 }
    let r ← run cfg (request (scenarioScript "plantcwd"))
    expect "proc interpreter" (summary r) "no-verdict internal input"
    expectWhy "proc interpreter" r "leads through /proc or /dev"
  -- An empty entry of the import path would put the working folder back: the run refuses it.
  let r ← runScript python runtimes (scenarioScript "plantcwd") (pathFirst := [""])
  expect "empty path entry" (summary r) "no-verdict internal input"
  expectWhy "empty path entry" r "the import path's entry '' isn't an absolute path without ':'"
  let cwd := dir / "cwd"
  IO.FS.createDirAll cwd
  let made ← IO.Process.output { cmd := python.toString, args := #["-I", "-S", "-c", plantSourceless, cwd.toString, "_pyhard_planted"] }
  expect "plant in cwd: plant" made.exitCode 0
  let ran ← IO.Process.output { cmd := python.toString, args := #["-S", "-c", "import _pyhard_planted"], cwd := some cwd }
  expect "plant in cwd: the plant raises" (lastLine ran.stderr) "ImportError: a planted .pyc ran"

-- PySpec's interpreter wrapper, started as PySpec starts it (with `childEnv`): with a .pyc for
-- argparse, without a source, in the folder that the wrapper runs in, strata_python.gen (which imports
-- argparse) still runs from the standard library's argparse. In a Python started in that folder
-- without the wrapper, the same .pyc raises.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let cwd := dir / "cwd"
  IO.FS.createDirAll cwd
  let made ← IO.Process.output { cmd := python.toString, args := #["-I", "-S", "-c", plantSourceless, cwd.toString, "argparse"] }
  expect "wrapper cwd: plant" made.exitCode 0
  let ran ← IO.Process.output { cmd := python.toString, args := #["-S", "-c", "import argparse"], cwd := some cwd }
  expect "wrapper cwd: the plant raises" (lastLine ran.stderr) "ImportError: a planted .pyc ran"
  let some text := pythonScript python.toString
    | throw <| .userError "wrapper cwd: a quote in the interpreter's path"
  IO.FS.writeFile (dir / "python.sh") text
  let wrapperArgs := #[(dir / "python.sh").toString, "-m", "strata_python.gen", "--help"]
  let wrapperEnv := childEnv (← pythonPath)
  let out ← IO.Process.output { cmd := "/bin/sh", args := wrapperArgs, cwd := some cwd, env := wrapperEnv, inheritEnv := false }
  expect "wrapper cwd: exit" out.exitCode 0
  expect "wrapper cwd: usage" (out.stdout.startsWith "usage:") true

-- `throughKernel` against `realpath`: `realpath`, run in two working folders, gives the file that a
-- path leads a process to from each. `throughKernel` refuses (true, or an error) every path for which
-- the two differ; the paths that it accepts are those below without /proc, /dev or a missing step.
#eval show IO Unit from IO.FS.withTempDir fun dir0 => do
  unless onLinux do return
  let dir ← IO.FS.realPath dir0
  let d := dir.toString
  IO.FS.createDirAll (dir / "a" / "b")
  IO.FS.writeFile (dir / "a" / "b" / "py") ""
  for (target, link) in [("/proc/self/cwd", "lcwd"), ("a/b", "lrel"), (s!"/dev/..{d}/a/b/py", "ldev"),
      ("../../a", "a/b/lup"), (s!"{d}/lcwd", "lchain"), (s!"{d}/a/b/py", "labs"), ("/proc/self/root", "lroot"),
      ("lcwd/py", "lcwdpy")] do
    discard <| IO.Process.output { cmd := "ln", args := #["-s", target, s!"{d}/{link}"] }
  let paths := [s!"{d}/a/b/py", s!"{d}/lrel/py", s!"{d}/ldev", s!"{d}/a/b/lup/b/py", s!"{d}/lcwd/py",
    s!"{d}/lchain/py", s!"{d}/labs", s!"{d}/lroot{d}/a/b/py", s!"{d}/lcwdpy", s!"{d}/./a/../a/b/py",
    "/proc/self/cwd/py", "/proc/self/cwd/../b/py", s!"/proc/self/root{d}/a/b/py", "/dev/null", s!"{d}/missing"]
  let resolve (cwd : System.FilePath) (p : String) : IO String := do
    let o ← IO.Process.output { cmd := "realpath", args := #[p], cwd := some cwd }
    return s!"{o.exitCode} {o.stdout}"
  let mut apart : List String := []
  let mut accepted : List String := []
  for p in paths do
    let k ← throughKernel p
    if (← resolve (dir / "a" / "b") p) != (← resolve dir p) then
      apart := apart ++ [p.replace d "<d>"]
      if k matches .ok false then throw <| .userError s!"throughKernel accepts {p}"
    if k matches .ok false then accepted := accepted ++ [p.replace d "<d>"]
  expect "led apart" apart ["<d>/lcwd/py", "<d>/lchain/py", "<d>/lcwdpy", "/proc/self/cwd/py", "/proc/self/cwd/../b/py"]
  expect "accepted" accepted ["<d>/a/b/py", "<d>/lrel/py", "<d>/a/b/lup/b/py", "<d>/labs", "<d>/./a/../a/b/py"]
  -- A link whose target isn't UTF-8: the link exists, and `throughKernel` gives an error for it.
  discard <| IO.Process.output { cmd := "/bin/sh", args := #["-c", "ln -s \"$(printf '\\377')\" \"$0\"", s!"{d}/lbad"] }
  expect "non-UTF-8 link" ((← (System.FilePath.mk s!"{d}/lbad").symlinkMetadata).type == .symlink) true
  expect "non-UTF-8 target" ((← throughKernel s!"{d}/lbad") matches .error _) true

-- A .pyc beside a source doesn't run either: with a copy of strata_python first on the import path,
-- whose __pycache__ holds a .pyc that raises beside gen.py (which PySpec's children run) and beside
-- pythonast.py (which the command runs), the run reaches the same stage as without it. In a Python
-- without the prefix, the same .pyc raises, so the plant works.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  let some entry ← (← pythonPath).findM? fun e => (System.FilePath.mk e / "strata_python" / "gen.py").pathExists
    | throw <| .userError "beside pyc: no strata_python on the import path"
  let pp := dir / "pp"
  IO.FS.createDirAll pp
  let plantArgs := #["-I", "-S", "-c", plantBeside, (System.FilePath.mk entry / "strata_python").toString,
    (pp / "strata_python").toString]
  let made ← IO.Process.output { cmd := python.toString, args := plantArgs }
  expect "beside pyc: plant" made.exitCode 0
  let importArgs := #["-I", "-S", "-c", s!"import sys; sys.path.insert(0, {repr pp.toString}); import strata_python.gen"]
  let ran ← IO.Process.output { cmd := python.toString, args := importArgs }
  expect "beside pyc: the plant raises" (lastLine ran.stderr) "ImportError: a planted .pyc ran"
  expect "beside pyc" (summary (← runScript python runtimes (scenarioScript "besidepyc") (pathFirst := [pp.toString])))
    "no-verdict stage-missing inline"

-- A script that admission accepts and the AWS rules refuse (a class): the run is refused with the
-- rules' refusal, and the translator runs with no facts, so that its refusals would join it. Scripts
-- that import nothing, which admission gives facts of their expressions (e.g. of `y[0]`): the
-- translator takes them, since the verified tree is the admitted tree, so the translated module
-- carries `py.hint.tags` attributes, and the runs go on to the inlining pass.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  let cls := plainScript.replace "def main():" "class C:\n    def m(self):\n        return 1\n\ndef main():"
  expect "class" (summary (← runScript python runtimes cls)) "refused refused - | admission script-shape"
  for (what, text, hints) in [("index", "# scenario: plain\ndef main():\n    y = [1, 2]\n    z = y[0]\n\nmain()\n", 2),
      ("pass", "# scenario: plain\ndef main():\n    pass\n\nmain()\n", 1)] do
    let r ← runScript python runtimes text
    expect what (summary r) "no-verdict stage-missing inline"
    expect s!"{what}: expression facts"
      ((r.verdict.bind (·.facts.find? (·.1 == "__main__"))).any (!·.2.exprs.isEmpty)) true
    -- With stand-ins for the stages after the translator, the translated module reaches the lowering.
    let r ← runScript python runtimes text (stages := [keep "inline", keep "comprehension-effects"])
    expect s!"{what}: stand-ins" (summary r) "no-verdict stage-missing lowering"
    expect s!"{what}: hints in the module" (r.lowering.map (hintTags ·.1)) (some hints)

/-! ## The stages after translation, with stand-ins -/

#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let task ← IO.FS.readFile demoTaskPath
  let files := runtimeFiles task (generated)
  let runtimes ← writeRuntime dir files (manifestOf "test/1" files)
  let r ← runScript python runtimes awsScript (stages := [refToRegStage, keep "inline", keep "comprehension-effects"])
  expect "stand-ins" (summary r) "no-verdict stage-missing lowering"
  expect "lowering set" ((r.lowering.map fun (m, ms) => Build.nameText m.raw.name :: ms.toList.map (·.name)).getD [])
    ["__main__", "_pyhard_aws", "demo_task"]
  let r ← runScript python runtimes awsScript (stages := [refToRegStage, refuse "inline" "inline-helper-def"])
  expect "inline refuses" (summary r) "refused refused - | inline inline-helper-def"
  let r ← runScript python runtimes awsScript
    (stages := [refToRegStage, keep "inline", refuse "comprehension-effects" "comprehension-effects"])
  expect "effects refuse" (summary r) "refused refused - | comprehension-effects comprehension-effects"
  -- The record's function and the stages' input: the generated module's extern.
  expect "aws functions" (r.output.map (·.records.size)) (some 1)

/-! ## The clause checks, on modules that PySpec translates -/

/-- The clause checks of the test profile on the generated module `gen`, with the forms `forms`:
each property's result, or why the forms are refused. -/
private meta def checksOf (python : System.FilePath) (gen : String) (forms : String := formsText) : IO String :=
  IO.FS.withTempDir fun dir => do
    let models := dir / "models"
    let fdir := dir / "forms"
    let scratch := dir / "sigs"
    for d in [models, fdir, scratch] do IO.FS.createDirAll d
    IO.FS.writeFile (models / "_pyhard_aws.py") gen
    IO.FS.writeFile (fdir / "_pyhard_forms_0.py") forms
    let set ← match ← loadModelSet python.toString (childEnv (← pythonPath)) models scratch "_pyhard_aws" .generated with
      | .ok s => pure (s.map (·.input))
      | .error e => return s!"load: {e.message}"
    let fset ← match ← loadModelSet python.toString (childEnv (← pythonPath)) fdir scratch "_pyhard_forms_0" .task with
      | .ok s => pure (s.map (·.input))
      | .error e => return s!"forms load: {e.message}"
    let .ok mods := PySpec.translateModels set | return "PySpec rejects the model"
    let .ok fmods := PySpec.translateModels fset | return "PySpec rejects the forms"
    let some fm := fmods.find? (Build.nameText ·.raw.name == "_pyhard_forms_0") | return "no forms module"
    let some fin := fset.find? (toString ·.module == "_pyhard_forms_0") | return "no forms input"
    let fs ← match formsOf profile "complete-listings" "_pyhard_forms_0" fin.sigs fm with
      | .ok fs => pure fs
      | .error e => return s!"forms: {e}"
    let mms := mods.map fun m => { name := Build.nameText m.raw.name, module := m, origin := .generated : ModelModule }
    return ", ".intercalate ((shapeChecks profile [("complete-listings", fs)] mms).toList.map fun c =>
      match c.result with
      | .passed => s!"{c.tag}: passed"
      | .failed o msg => s!"{c.tag}: failed ({repr o}) {msg}")

/-- The read function with the body `body` and the parameter list `params`. -/
private meta def formsWithRead (params body : String) : String :=
  (formsText.splitOn "def _pyhard_read_dynamodb_ListTables_TableNames")[0]! ++
    s!"def _pyhard_read_dynamodb_ListTables_TableNames({params}) -> List[str]:\n" ++ body

#eval show IO Unit from withAbsPython fun python => do
  let pass := "read-only: passed, complete-listings: passed"
  expect "generated" (← checksOf python (generated)) pass
  expect "assert (False)" (← checksOf python (generated (deny := "    assert (False), \"read-only: x\"\n"))) pass
  let failsDeny (body : String) : IO Unit := do
    let got ← checksOf python (generated (deny := body))
    unless got.startsWith "read-only: failed (Strata.Dyn.Verify.ModuleOrigin.generated) the clause of 'read-only'" do
      throw <| .userError s!"deny {body}: {got}"
  failsDeny "    if \"TableName\" in params:\n        assert False, \"read-only: x\"\n"
  failsDeny "    assert False or \"TableName\" in params, \"read-only: x\"\n"
  failsDeny "    assert 0, \"read-only: x\"\n"
  failsDeny "    assert False, \"read-only: x\"\n    assert False, \"read-only: y\"\n    assert True, \"read-only: z\"\n"
  let failsRequires (gen : String) (why : String) : IO Unit := do
    let got ← checksOf python gen
    unless got == s!"read-only: passed, complete-listings: failed (Strata.Dyn.Verify.ModuleOrigin.generated) {why}" do
      throw <| .userError s!"requires: {got}"
  let notForm := "the clause of 'complete-listings' of _pyhard_aws._pyhard_read_dynamodb_ListTables_TableNames in the module '_pyhard_aws' isn't its clause form"
  failsRequires (generated (read := "    assert True, \"complete-listings: x\"\n")) notForm
  failsRequires (generated (read := "    assert 'LastEvaluatedTablename' not in page, \"complete-listings: x\"\n")) notForm
  failsRequires (generated (read := "    if 'Limit' in page:\n        assert 'LastEvaluatedTableName' not in page, \"complete-listings: x\"\n")) notForm
  failsRequires (generated (read := "    ...\n"))
    "_pyhard_aws._pyhard_read_dynamodb_ListTables_TableNames in the module '_pyhard_aws' has a clause form of 'complete-listings' but no clause of it"
  failsRequires (generated (deny := denyBody ++ "    assert True, \"complete-listings: x\"\n"))
    "_pyhard_aws._pyhard_call_dynamodb_DeleteTable in the module '_pyhard_aws' has a clause of 'complete-listings' but no clause form"
  -- A form whose parameter is keyword-only reads the parameter at another position.
  let got ← checksOf python (generated) (formsWithRead "*, page: _pyhard_shape_dynamodb_ListTablesOutput" readBody)
  unless got.endsWith notForm do throw <| .userError s!"keyword-only form: {got}"
  -- Forms that the manifest can't give: two functions of one name, a function without its clause.
  let got ← checksOf python (generated) (formsText ++ "\n\ndef _pyhard_read_dynamodb_ListTables_TableNames(page: dict) -> List[str]:\n" ++ readBody)
  expect "two forms" got
    "forms: the clause forms of 'complete-listings' define '_pyhard_read_dynamodb_ListTables_TableNames' twice"
  expect "form without clause" (← checksOf python (generated) (formsWithRead "page: _pyhard_shape_dynamodb_ListTablesOutput" "    ...\n"))
    "forms: PySpec doesn't translate the clause form '_pyhard_read_dynamodb_ListTables_TableNames' of 'complete-listings' to exactly one tagged requires"

/-! ## The two trees -/

/-- The read function of the tests. -/
private meta def readFn : String := "_pyhard_read_dynamodb_ListTables_TableNames"

/-- The manifest's read functions of the tests. -/
private meta def reads : List ReadFunction := [{ function := readFn, key := "TableNames" }]

/-- The script of the two-tree tests: one read, inside a comprehension, with `body` after it in main. -/
private meta def readScript (read : String := "page.get(\"TableNames\", [])") (body : String := "") : String :=
  "from _pyhard_aws import _pyhard_call_dynamodb_ListTables\nfrom demo_task import report\n\ndef main():\n" ++
  "    page = _pyhard_call_dynamodb_ListTables(region_name=\"us-east-1\", params={\"Limit\": 100})\n" ++
  s!"    names = [n for n in {read}]\n" ++ body ++ "    report({}, {}, {})\n\nmain()\n"

/-- The tree of `text`, as CPython parses it. -/
private meta def parse (python dir : System.FilePath) (name text : String) : IO (Array (StrataPython.stmt SourceRange)) := do
  let py := dir / s!"{name}.py"
  IO.FS.writeFile py text
  let ion ← compilePython python py dir
  match readTree ion.toString (← IO.FS.readBinFile ion) with
  | .ok s => return s
  | .error e => throw <| .userError e

/-- `o`, with each node for which `f` gives a node replaced by it, top down. -/
private meta partial def mapOp (f : Operation → Option Operation) (o : Operation) : Operation :=
  match f o with
  | some o' => o'
  | none => { o with args := o.args.map (mapArg f) }
where
  mapArg (f : Operation → Option Operation) : Arg → Arg
    | .op o => .op (mapOp f o)
    | .option a (some x) => .option a (some (mapArg f x))
    | .seq a s l => .seq a s (l.map (mapArg f))
    | x => x

/-- `stmts` with each node for which `f` gives a node replaced by it. -/
private meta def mapTree (f : Operation → Option Operation) (stmts : Array (StrataPython.stmt SourceRange)) :
    Array (StrataPython.stmt SourceRange) :=
  stmts.map fun s => match StrataPython.stmt.ofAst (mapOp f s.toAst) with
    | .ok s' => s'
    | .error _ => s

/-- The range from byte `a` to byte `b`. -/
private meta def rng (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

/-- How the test rewrites a read: the callee's name, its range (none: the key constant's), the
argument's identifier and its range (none: the name's own). -/
private structure ReadRewrite where
  callee : String := readFn
  calleeRange : Option SourceRange := none
  arg : Option String := none
  argRange : Option SourceRange := none

/-- The verified node of the read call `o` of `N.get(K, [])`, rewritten by `rw`. -/
private meta def rewriteRead (rw : ReadRewrite) (o : Operation) : Option Operation :=
  match StrataPython.expr.ofAst o with
  | .ok (.Call ann (.Attribute _ (.Name nr ⟨ni, n⟩ ctx) _ _) ⟨aa, args⟩ ⟨ka, _⟩) =>
    match (args[0]? : Option (StrataPython.expr SourceRange)) with
    | some (.Constant kr _ _) =>
      let cr := rw.calleeRange.getD kr
      let argR := rw.argRange.getD nr
      some (StrataPython.expr.Call ann (.Name cr ⟨cr, rw.callee⟩ (.Load cr))
        ⟨aa, #[.Name argR ⟨if rw.argRange.isSome then argR else ni, rw.arg.getD n⟩ ctx]⟩ ⟨ka, #[]⟩).toAst
    | _ => none
  | _ => none

/-- The aliases that the test adds to the import of `_pyhard_aws`, or to the one import that starts at
byte `only` when it is given: each name with its `as`, at the zero-width range at `at_`. -/
private meta def addAliases (names : List (String × Option String)) (at_ : Nat) (only : Option Nat) (o : Operation) :
    Option Operation :=
  if isPyNode o.name "ImportFrom" && (only.all (· == (offsets o.ann).1)) then
    match StrataPython.stmt.ofAst o with
    | .ok (.ImportFrom _ ⟨_, some ⟨_, "_pyhard_aws"⟩⟩ _ _) =>
      let z := rng at_ at_
      let added := names.map fun (n, as_) =>
        ArgF.op (StrataPython.alias.mk_alias z ⟨z, n⟩ ⟨z, as_.map (⟨z, ·⟩)⟩).toAst
      some { o with args := o.args.map fun
        | .seq a s l => .seq a s (l ++ added.toArray)
        | x => x }
    | _ => none
  else none

/-- The verified tree of `admitted`, with the reads at `ranges` rewritten by `rw` and the aliases
`aliases` added to the import (to the one that starts at byte `only`, when it is given), the way the
runtime's command writes it. -/
private meta def verifiedOf (src : String) (admitted : Array (StrataPython.stmt SourceRange)) (ranges : List (Nat × Nat))
    (rw : ReadRewrite := {}) (aliases : List (String × Option String) := [(readFn, none)]) (only : Option Nat := none) :
    Array (StrataPython.stmt SourceRange) :=
  let size := src.toUTF8.size
  let withReads := mapTree (fun o =>
    if isPyNode o.name "Call" && ranges.contains (offsets o.ann) then rewriteRead rw o else none) admitted
  mapTree (addAliases aliases size only) withReads

/-- The command's output with read records at `ranges`. -/
private meta def outputWith (ranges : List (Nat × Nat)) : CommandOutput :=
  { tree := "v.ion", admissionTree := "a.ion", modules := [("_pyhard_aws", "_pyhard_aws.py")],
    records := (ranges.map fun (s, e) => (⟨s, e, readFn, "dynamodb ListTables answer", .read⟩ : CallRecord)).toArray,
    entries := { module := "_pyhard_aws", defaultProperty := "no-exception-escapes", displayNames := [], operations := [] } }

/-- What the two-tree check says: "same" or its difference. -/
private meta def twoTrees (ranges : List (Nat × Nat)) (admitted verified : Array (StrataPython.stmt SourceRange)) : String :=
  (checkTwoTrees reads (outputWith ranges) admitted verified).getD "same"

#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let text := readScript
  let admitted ← parse python dir "pair" text
  let r := rangesOf text "page.get(\"TableNames\", [])"
  let verified := verifiedOf text admitted r
  -- The pair passes, and its two trees differ.
  expect "pair" (twoTrees r admitted verified) "same"
  expect "pair differs" (admitted.map (·.toAst) == verified.map (·.toAst)) false
  -- A read record without its replacement, and a replacement without its record.
  let noAlias := verifiedOf text admitted [] (aliases := [])
  expect "record without replacement" (twoTrees r admitted noAlias)
    s!"the read of '{readFn}' at bytes {r[0]!.1} to {r[0]!.2} isn't the read function's call in the verified tree"
  expect "replacement without record" ((twoTrees [] admitted verified).startsWith "the trees differ") true
  -- A script without reads gives two equal trees; an unrewritten read without a record passes too.
  expect "no reads" (twoTrees [] admitted admitted) "same"
  -- Each listed difference.
  let diff (what : String) (v : Array (StrataPython.stmt SourceRange)) (rs := r) : IO Unit := do
    let got := twoTrees rs admitted v
    if got == "same" then throw <| .userError s!"{what}: the check passes"
  let (s, e) := r[0]!
  diff "argument name" (verifiedOf text admitted r { arg := some "other" })
  diff "argument range" (verifiedOf text admitted r { argRange := some (rng (s + 1) (s + 5)) })
  diff "callee range" (verifiedOf text admitted r { calleeRange := some (rng s e) })
  diff "callee name" (verifiedOf text admitted r { callee := "_pyhard_call_dynamodb_ListTables" })
  diff "extra alias" (verifiedOf text admitted r (aliases := [(readFn, none), ("report", none)]))
  diff "alias twice" (verifiedOf text admitted r (aliases := [(readFn, none), (readFn, none)]))
  diff "as" (verifiedOf text admitted r (aliases := [(readFn, some "_pyhard_call_dynamodb_ListTables")]))
  diff "alias range" (mapTree (fun o => if isPyNode o.name "mk_alias" && (offsets o.ann).1 < 30 then
    some { o with ann := rng 5 6 } else none) verified)
  diff "other node" (mapTree (fun o => match StrataPython.expr.ofAst o with
    | .ok (.Constant a (.ConString sa ⟨sv, "us-east-1"⟩) k) => some (StrataPython.expr.Constant a (.ConString sa ⟨sv, "us-east-2"⟩) k).toAst
    | _ => none) verified)
  expect "unlisted read function" (checkTwoTrees [] (outputWith r) admitted verified)
    (some s!"the read record of '{readFn}' names no read function of the manifest")
  -- The admitted tree's read: another key, a keyword, a default that isn't an empty list.
  for read in ["page.get(\"Other\", [])", "page.get(\"TableNames\", [], x=1)", "page.get(\"TableNames\", [1])",
      "page.pop(\"TableNames\", [])"] do
    let t := readScript read
    let a ← parse python dir "variant" t
    let rr := rangesOf t read
    let got := twoTrees rr a (verifiedOf t a rr)
    unless got.endsWith "isn't a call of get with the key 'TableNames' and an empty list in the admitted tree" do
      throw <| .userError s!"{read}: {got}"
  -- A read call that is a whole expression statement is checked at the call.
  let t := readScript (body := "    page.get(\"TableNames\", [])\n")
  let a ← parse python dir "stmt" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  expect "statement" (twoTrees rs a (verifiedOf t a rs)) "same"
  -- The admitted tree names the read function: as a def, as an exception's name, and as an import's
  -- alias.
  for body in [s!"    def {readFn}(p):\n        return []\n",
               s!"    try:\n        pass\n    except ValueError as {readFn}:\n        pass\n"] do
    let t := readScript (body := body)
    let a ← parse python dir "named" t
    let rs := rangesOf t "page.get(\"TableNames\", [])"
    unless (twoTrees rs a (verifiedOf t a rs)).startsWith s!"the admitted tree names the read function '{readFn}'" do
      throw <| .userError s!"named: {body}"
  let t := (readScript).replace "from demo_task import report\n" s!"from demo_task import report, report_unavailable as {readFn}\n"
  let a ← parse python dir "n5" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  expect "n5" ((twoTrees rs a (verifiedOf t a rs)).startsWith s!"the admitted tree names the read function '{readFn}'") true
  -- Main ends with a second import from the generated module, and the read
  -- function is added to it, so in the verified program the read raises UnboundLocalError, which
  -- the script may catch.
  let imp := "from _pyhard_aws import _pyhard_call_dynamodb_ListTables\n"
  let t := readScript (body := "    " ++ imp)
  let a ← parse python dir "x6" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  let inMain := (rangesOf t ("    " ++ imp))[0]!.1 + 4
  let (is, ie) := (inMain, inMain + imp.length - 1)
  expect "x6" (twoTrees rs a (verifiedOf t a rs (only := some inMain)))
    s!"the verified tree adds aliases to an import from '_pyhard_aws' that isn't a statement of the module body: the trees differ at the node ImportFrom at bytes {is} to {ie}"
  -- Without the module's own import, the one in main is the only one, and still not a statement of
  -- the module body.
  let t := (readScript (body := "    " ++ imp)).replace ("from _pyhard_aws import _pyhard_call_dynamodb_ListTables\nfrom demo_task") "from demo_task"
  let a ← parse python dir "x6b" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  expect "only in main" ((twoTrees rs a (verifiedOf t a rs)).startsWith
    "the verified tree adds aliases to an import from '_pyhard_aws' that isn't a statement of the module body") true
  -- Two imports from the generated module in the module body.
  let t := imp ++ readScript
  let a ← parse python dir "two" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  expect "two imports" (twoTrees rs a (verifiedOf t a rs (only := some 0)))
    "the admitted tree has 2 imports from '_pyhard_aws', not one"
  -- A relative import from a module of the same name isn't the generated module's.
  let t := readScript (body := "    from ._pyhard_aws import x\n")
  let a ← parse python dir "relative" t
  let rs := rangesOf t "page.get(\"TableNames\", [])"
  let rel := (rangesOf t "from ._pyhard_aws")[0]!.1
  expect "relative" ((twoTrees rs a (verifiedOf t a rs (only := some rel))).startsWith
    "the verified tree adds aliases to an import that isn't of the generated module of the read functions") true

/-- What the check of the records against the calls says: "match" or its difference, for read
records at `reads` and call records `calls`, each a range and a function. -/
private meta def callsMatch (reads : List (Nat × Nat)) (calls : List ((Nat × Nat) × String))
    (verified : Array (StrataPython.stmt SourceRange)) : String :=
  let o := outputWith reads
  let callRecs := calls.map fun ((s, e), f) => (⟨s, e, f, "dynamodb ListTables", .call⟩ : CallRecord)
  (checkCallRecords { o with records := o.records ++ callRecs.toArray } verified).getD "match"

-- The records and the calls of the generated module's functions match in both directions.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let fn := "_pyhard_call_dynamodb_ListTables"
  let callText := s!"{fn}(region_name=\"us-east-1\", params=\{\"Limit\": 100})"
  let check (name text : String) (calls : String → List ((Nat × Nat) × String)) (want : String) : IO Unit := do
    let a ← parse python dir name text
    let rs := rangesOf text "page.get(\"TableNames\", [])"
    expect name (callsMatch rs (calls text) (verifiedOf text a rs)) want
  let one (t : String) := [((rangesOf t callText)[0]!, fn)]
  let t := readScript
  let (cs, ce) := (rangesOf t callText)[0]!
  check "calls match" t one "match"
  -- A call without its record, a record without its call, and a record of another function.
  check "call without record" t (fun _ => []) s!"the call of '{fn}' at bytes {cs} to {ce} has no record"
  check "record without call" t (fun t => one t ++ [((0, 4), fn)])
    s!"the call record of '{fn}' at bytes 0 to 4 names no call of an imported function of '_pyhard_aws'"
  check "other function" t (fun _ => [((cs, ce), "_pyhard_call_ec2_DescribeRegions")])
    s!"the call record at bytes {cs} to {ce} names '_pyhard_call_ec2_DescribeRegions', but the call there is of '{fn}'"
  check "two records, one range" t (fun t => one t ++ one t) "two records of the runtime's command have one range"
  -- A generated function named other than as a callee, and an import of it with `as`.
  let t := readScript (body := s!"    f = {fn}\n")
  let (fs, fe) := (rangesOf t s!"f = {fn}")[0]!
  check "not a callee" t one s!"the verified tree names '{fn}' at bytes {fs + 4} to {fe}, but not as the callee of a call"
  let t := (readScript).replace s!"import {fn}\n" s!"import {fn} as g\n"
  check "as" ((t.replace s!"page = {fn}(" "page = g(")) (fun t =>
      [((rangesOf t "g(region_name=\"us-east-1\", params={\"Limit\": 100})")[0]!, fn)])
    s!"the verified tree imports '{fn}' from '_pyhard_aws' with 'as'"
  -- The generated module named other than as the module of an absolute from import: by an import of
  -- it and a call through it, by an import of *, and by a relative import.
  let viaModule := "import _pyhard_aws\n" ++ readScript (body := s!"    _pyhard_aws.{fn}(region_name=\"us-east-1\", params=\{})\n")
  let a ← parse python dir "via-module" viaModule
  let rs := rangesOf viaModule "page.get(\"TableNames\", [])"
  expect "via the module" (callsMatch rs (one viaModule) (verifiedOf viaModule a rs))
    "the verified tree names the generated module '_pyhard_aws' at bytes 7 to 18, other than as the module of an absolute from import"
  check "import *" ((readScript).replace s!"import {fn}\n" "import *\n") (fun _ => [])
    "the verified tree imports * from '_pyhard_aws'"
  let sub := readScript (body := "    from _pyhard_aws.sub import f\n")
  let a ← parse python dir "sub-module" sub
  let rs := rangesOf sub "page.get(\"TableNames\", [])"
  expect "submodule" ((callsMatch rs (one sub) (verifiedOf sub a rs)).startsWith
    "the verified tree names the generated module '_pyhard_aws' at bytes") true
  -- Another generated module, whose functions no record may name.
  let second := readScript (body := "    from _pyhard_x import g\n")
  let a ← parse python dir "second-module" second
  let rs := rangesOf second "page.get(\"TableNames\", [])"
  let o := outputWith rs
  let o := { o with modules := o.modules ++ [("_pyhard_x", "_pyhard_x.py")],
                    records := o.records.push ⟨(one second)[0]!.1.1, (one second)[0]!.1.2, fn, "dynamodb ListTables", .call⟩ }
  expect "second module" (((checkCallRecords o (verifiedOf second a rs)).getD "match").startsWith
    "the verified tree names the generated module '_pyhard_x' at bytes") true
  let rel := readScript (body := "    from ._pyhard_aws import x\n")
  let a ← parse python dir "relative-module" rel
  let rs := rangesOf rel "page.get(\"TableNames\", [])"
  expect "relative" ((callsMatch rs (one rel) (verifiedOf rel a rs)).startsWith
    "the verified tree names the generated module '_pyhard_aws' at bytes") true

-- The check is linear in the number of reads: `n` and `4n` reads, as CPython parses them.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let inputs (n : Nat) : IO (Array (StrataPython.stmt SourceRange) × Array (StrataPython.stmt SourceRange) × List (Nat × Nat)) := do
    let t := readScript (body := String.join (List.replicate n "    x = [n for n in page.get(\"TableNames\", [])]\n"))
    let a ← parse python dir s!"scale{n}" t
    let rs := rangesOf t "page.get(\"TableNames\", [])"
    return (a, verifiedOf t a rs, rs)
  let small ← inputs 400
  let large ← inputs 1600
  scalesLinearly "two trees" 400 (fun _ => (small, large)) fun (a, v, rs) => twoTrees rs a v == "same"

end StrataPython.VerifyPipelineExtraTest
