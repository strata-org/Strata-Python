/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.PipelineProps
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.Verify.PipelineProps
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # The runtime of a verify run, without Python

The manifest: a valid one, and each refusal of `Manifest.parse` (the scan, the fields, the pinned
files, the models' names, the admission rule sets, the claim rules, the trusted entries "main-start" and
"use-rules",
the premises by role and the command). result.json: its refusals, with their ranges turned into
bytes, a valid output, each malformed form, and a scale test at `n` and `4n` records. The command's
standard error, read up to its excerpt. The byte offset of a line and a column. The name check,
with a scale test. The reason codes of a stage that the runtime or its command gave a wrong input,
and the facts that the translator takes. The environment of the Python children. The ghosts and
loop invariants of the modules that reach the lowering. -/

namespace StrataPython.Dyn.VerifyRuntimeTest

open Lean Strata.Dyn Strata.Dyn.Verify Strata.Dyn.Util StrataPython.Dyn.Verify Strata.Dyn.ScaleTiming

/-! ## The manifest -/

/-- A JSON array of strings. -/
def strs (xs : List String) : Json := .arr (xs.map Json.str).toArray

/-- The sha256 of the empty file, as a pinned file's hash. -/
def emptySha : String := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- The trusted entries of the test runtime. -/
def trustedEntries : List (String × String) :=
  [("aws-reads", "Every operation that may change the account requires False."),
   ("listing-reads", "A listing without a next-page token is complete."),
   ("model-frames", (roleSentences.find? (·.1 == "model-frames")).get!.2),
   ("model-values", (roleSentences.find? (·.1 == "answer-values")).get!.2),
   ("runtime-pinned", (roleSentences.find? (·.1 == "runtime-files")).get!.2),
   ("cpython", "CPython 3.12 behaves as specified."),
   ("main-start", "The script runs once, as the module __main__."),
   ("use-rules", "The use rules and the call rewrite are correct.")]

/-- The clause forms of the test runtime's `requires` property. -/
def formsText : String :=
  "def _pyhard_read_dynamodb_ListTables_TableNames(page: dict) -> list:\n" ++
  "    assert 'LastEvaluatedTableName' not in page, \"complete-listings: one page\"\n"

/-- The members of a valid manifest. -/
def manifestMembers : List (String × Json) := [
  ("schema", "pyhard-runtime/1"), ("name", "test/1"),
  ("argv", strs ["{python}", "-B", "-S", "-m", "verify_fake_command"]),
  ("files", Json.mkObj [("demo_task.py", .str emptySha), ("data/x.json", .str emptySha)]),
  ("taskModels", .arr #[Json.mkObj [("module", "demo_task"), ("path", "demo_task.py")]]),
  ("generatedModules", strs ["_pyhard_aws"]), ("reservedModules", strs ["boto3", "botocore"]),
  ("admission", strs ["aws-script"]),
  ("claims", Json.mkObj [("properties", .arr #[
    Json.mkObj [("tag", "no-exception-escapes"), ("id", "no-exception-escapes"), ("shape", "escape")],
    Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"), ("trustedEntry", "aws-reads"),
      ("checkName", "write")],
    Json.mkObj [("tag", "complete-listings"), ("id", "complete-listings"), ("shape", "requires"),
      ("trustedEntry", "listing-reads"), ("forms", .str formsText)]])]),
  ("trusted", .arr (trustedEntries.map fun (i, t) => Json.mkObj [("id", .str i), ("text", .str t)]).toArray),
  ("reads", .arr #[Json.mkObj [("function", "_pyhard_read_dynamodb_ListTables_TableNames"), ("key", "TableNames")]]),
  ("premises", Json.mkObj [("model-frames", "model-frames"), ("answer-values", "model-values"),
    ("runtime-files", "runtime-pinned")])]

/-- The manifest's bytes with the members `ms`. -/
def bytesOf (ms : List (String × Json)) : ByteArray := (Json.mkObj ms).compress.toUTF8

/-- `manifestMembers` with member `k` set to `v` (added if it isn't there). -/
def setM (k : String) (v : Json) : List (String × Json) :=
  if manifestMembers.any (·.1 == k) then manifestMembers.map fun (k', v') => (k', if k' == k then v else v')
  else manifestMembers ++ [(k, v)]

/-- `manifestMembers` without member `k`. -/
def dropM (k : String) : List (String × Json) := manifestMembers.filter (·.1 != k)

/-- What `Manifest.parse` says of the bytes `b`: "ok" or its refusal. -/
def parseOf (b : ByteArray) : String :=
  match Manifest.parse b with
  | .ok _ => "ok"
  | .error e => e

/-- The manifest of `manifestMembers`. -/
def manifest : Manifest := (Manifest.parse (bytesOf manifestMembers)).toOption.get!

#guard parseOf (bytesOf manifestMembers) == "ok"
-- The roles' sentences, word for word: a runtime's manifest holds each one exactly, so an edit of one
-- must show here.
#guard roleSentences == [
  ("model-frames", "A call of a model function rebinds no name that an admitted script's code can name, " ++
    "and changes no object that existed before the call and that the script's code can read. Such names " ++
    "are every name of the script's own module and of the builtins, and the members that it reads as M.n " ++
    "through a module it imports. Such objects are every object that the script made or that an earlier " ++
    "call returned, every element, key and value inside these at any depth, and every object that such a " ++
    "name holds."),
  ("answer-values", "Every value that a call of a model function returns, and every key, value and list " ++
    "element inside it at any depth, is None or has an exact built-in type: dict, list, str, int, float " ++
    "or bool."),
  ("runtime-files", "From the time PyHard reads the runtime's manifest.json until the verify run " ++
    "ends, the following stays true, whatever the runtime's command or any other process does. The " ++
    "runtime's path under the folder of the installed runtimes keeps leading to the same folder. " ++
    "Every path in that folder keeps leading to the same file or the same folder, and a path that " ++
    "leads to nothing keeps leading to nothing. Every file that such a path leads to keeps its " ++
    "bytes. A path in that folder only goes down from the folder, and it follows symbolic links, " ++
    "as PyHard's check of the runtime's folder does. In addition, the runtime's command meets two " ++
    "conditions. First, when the command gives a result, that result depends on the runtime's " ++
    "folder, and on the files and folders that the paths in that folder lead to, only through " ++
    "which of these paths lead to a file, which of them lead to a folder, and the bytes of these " ++
    "files. So nothing else about them, such as their permissions, their times, their extended " ++
    "attributes or the order of a folder's listing, can change a result that the command gives. " ++
    "Second, when the command gives a result, the command would give the same result if, for the " ++
    "whole run, it and every process that it starts, directly or through other processes, could " ++
    "read every one of these files and list every one of these folders.")]
-- The fields that only the runtime's command reads are allowed.
#guard parseOf (bytesOf (setM "services" (Json.mkObj [("ec2", Json.mkObj [("botocore", "x")])]))) == "ok"
#guard manifest.forms.map (fun (q, n, _) => (q.tag, n)) == [("complete-listings", "_pyhard_forms_0")]

/-- The task model `module` with the file `path`. -/
def tm (module path : String) : Json := Json.mkObj [("module", .str module), ("path", .str path)]

/-- The trusted entries with the text of `id` replaced by `text`. -/
def trustedWith (id text : String) : Json :=
  .arr (trustedEntries.map fun (i, t) => Json.mkObj [("id", .str i), ("text", .str (if i == id then text else t))]).toArray

/--
info: the manifest has the schema 'pyhard-runtime/2', not 'pyhard-runtime/1'
the manifest has an unknown field 'models'
the manifest has no field 'premises'
the manifest has a number with a fraction or an exponent, at byte 21
the manifest has a number of more than 0 characters
the manifest gives the key 'name' twice in one object, the second time at byte 14
the manifest nests objects and arrays more than 8 deep, at byte 13
the manifest holds the escape of a lone surrogate, at byte 10
the manifest pins the path '../x' has an empty part, a part '.' or a part '..'
the manifest pins the path '/x' starts with '/'
the manifest pins the path 'a//b' has an empty part, a part '.' or a part '..'
the manifest pins the path 'é' holds a character that a path may not hold
the manifest pins manifest.json itself
the sha256 of the pinned file 'demo_task.py' is not 64 lowercase hex digits
the file 'other.py' of the task model 'demo_task' is not pinned
the task model: the module name 'pyhard' is PyHard's own
the task model: the module name '__main__' is PyHard's own
the task model: the module name '_pyhard_forms_0' starts with '_pyhard_forms'
the task model: the module name '_demo' starts with '_'
the task model: the module name 'json' is a module of CPython 3.12
the task model: the module name 'boto3' is reserved by the runtime
the task model: the module name 'a.b' is not an identifier
the task model: the module name '1x' is not an identifier
the task model: the module name 'ｊｓｏｎ' is not an identifier
the generated module: the module name 'json' is a module of CPython 3.12
the generated module: the module name '__main__' is PyHard's own
the generated module: the module name '_pyhard_forms_x' starts with '_pyhard_forms'
the manifest names the module 'demo_task' twice among its task models and generated modules
the manifest names the module 'demo_task' twice among its task models and generated modules
the manifest names the admission rule set 'other', which PyHard doesn't know
the property 'read-only' has an unknown field 'needs'
the tag 'read-only-x' starts with the tag 'read-only'
the property 'read-only' rests on the trusted entry 'nope', which the profile doesn't have
the property 'x' has the shape 'main-ensures', which is none of escape, deny and requires
the manifest has no trusted entry 'main-start'
the manifest has no trusted entry 'use-rules'
the manifest's premises map no entry to 'answer-values'
the trusted entry 'cpython' that the premises map to 'model-frames' doesn't have the role's sentence
the manifest's premises map 'other', which is no role
the premises map 'answer-values' to 'nope', which is not a trusted entry of the manifest
the trusted entry 'model-frames' that the premises map to 'model-frames' doesn't have the role's sentence
the manifest's premises map no entry to 'runtime-files'
the trusted entry 'runtime-pinned' that the premises map to 'runtime-files' doesn't have the role's sentence
the trusted entry 'model-frames' that the premises map to 'runtime-files' doesn't have the role's sentence
the command starts with '/usr/bin/python3', not with '{python}'
the command's element '/usr/bin/x' names a path other than a pinned file of the runtime
the command's element '{runtime}/other.py' names a path other than a pinned file of the runtime
the command's element '{runtime}' names a path other than a pinned file of the runtime
the command's element '-c{python}' names a path other than a pinned file of the runtime
ok
-/
#guard_msgs in
#eval do
  let props (extra : Json) := Json.mkObj [("properties", .arr #[
    Json.mkObj [("tag", "no-exception-escapes"), ("id", "no-exception-escapes"), ("shape", "escape")], extra])]
  let cases : List ByteArray := [
    bytesOf (setM "schema" "pyhard-runtime/2"),
    bytesOf (setM "models" "x"),
    bytesOf (dropM "premises"),
    "{\"schema\": \"x\", \"a\": 1.5}".toUTF8,
    "{\"schema\": \"x\", \"a\": 1}".toUTF8,
    "{\"name\": \"a\", \"name\": \"b\"}".toUTF8,
    ("{\"a\": " ++ "".pushn '[' 9 ++ "".pushn ']' 9 ++ "}").toUTF8,
    "{\"name\": \"\\ud800\"}".toUTF8,
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", .str emptySha), ("../x", .str emptySha)])),
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", .str emptySha), ("/x", .str emptySha)])),
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", .str emptySha), ("a//b", .str emptySha)])),
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", .str emptySha), ("é", .str emptySha)])),
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", .str emptySha), ("manifest.json", .str emptySha)])),
    bytesOf (setM "files" (Json.mkObj [("demo_task.py", "ABC")])),
    bytesOf (setM "taskModels" (.arr #[tm "demo_task" "other.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "pyhard" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "__main__" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "_pyhard_forms_0" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "_demo" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "json" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "boto3" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "a.b" "demo_task.py"])),
    bytesOf (setM "taskModels" (.arr #[tm "1x" "demo_task.py"])),
    -- CPython reads this name as `json` (it normalizes identifiers by NFKC), so module names must be ASCII.
    bytesOf (setM "taskModels" (.arr #[tm "ｊｓｏｎ" "demo_task.py"])),
    bytesOf (setM "generatedModules" (strs ["json"])),
    bytesOf (setM "generatedModules" (strs ["__main__"])),
    bytesOf (setM "generatedModules" (strs ["_pyhard_forms_x"])),
    bytesOf (setM "generatedModules" (strs ["demo_task"])),
    bytesOf (setM "taskModels" (.arr #[tm "demo_task" "demo_task.py", tm "demo_task" "data/x.json"])),
    bytesOf (setM "admission" (strs ["aws-script", "other"])),
    bytesOf (setM "claims" (props (Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"),
      ("trustedEntry", "aws-reads"), ("needs", "x")]))),
    bytesOf (setM "claims" (Json.mkObj [("properties", .arr #[
      Json.mkObj [("tag", "no-exception-escapes"), ("id", "no-exception-escapes"), ("shape", "escape")],
      Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"), ("trustedEntry", "aws-reads")],
      Json.mkObj [("tag", "read-only-x"), ("id", "read-only-x"), ("shape", "deny"), ("trustedEntry", "aws-reads")]])])),
    bytesOf (setM "claims" (props (Json.mkObj [("tag", "read-only"), ("id", "read-only"), ("shape", "deny"),
      ("trustedEntry", "nope")]))),
    bytesOf (setM "claims" (props (Json.mkObj [("tag", "x"), ("id", "x"), ("shape", "main-ensures")]))),
    bytesOf (setM "trusted" (.arr ((trustedEntries.filter fun (p : String × String) => p.1 != "main-start").map
      fun (p : String × String) => Json.mkObj [("id", .str p.1), ("text", .str p.2)]).toArray)),
    bytesOf (setM "trusted" (.arr ((trustedEntries.filter fun (p : String × String) => p.1 != "use-rules").map
      fun (p : String × String) => Json.mkObj [("id", .str p.1), ("text", .str p.2)]).toArray)),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "model-frames")])),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "cpython"), ("answer-values", "model-values")])),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "model-frames"), ("answer-values", "model-values"),
      ("other", "cpython")])),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "model-frames"), ("answer-values", "nope")])),
    bytesOf (setM "trusted" (trustedWith "model-frames" "A call of a model function changes none of the script's objects.")),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "model-frames"), ("answer-values", "model-values")])),
    -- An entry that says only that the runtime loads exactly its pinned files, and not that the folder
    -- stays as the check saw it until the run ends, nor what the command's result may depend on.
    bytesOf (setM "trusted" (trustedWith "runtime-pinned" "The runtime loads exactly its pinned files.")),
    bytesOf (setM "premises" (Json.mkObj [("model-frames", "model-frames"), ("answer-values", "model-values"),
      ("runtime-files", "model-frames")])),
    bytesOf (setM "argv" (strs ["/usr/bin/python3", "-m", "x"])),
    bytesOf (setM "argv" (strs ["{python}", "/usr/bin/x"])),
    bytesOf (setM "argv" (strs ["{python}", "{runtime}/other.py"])),
    bytesOf (setM "argv" (strs ["{python}", "{runtime}"])),
    bytesOf (setM "argv" (strs ["{python}", "-c{python}"])),
    bytesOf (setM "argv" (strs ["{python}", "-B", "{runtime}/demo_task.py"]))]
  for c in cases do IO.println (parseOf c)

/-! ## The runtime's command and result.json -/

/-- The test runtime, as `checkFolder` gives it. -/
def runtime : Runtime := { dir := "/rt/test/1", manifest, sha256 := emptySha, taskModelBytes := [] }

/-- The script of the result.json tests: a call on line 4 and a read on line 5. -/
def script : String :=
  "from _pyhard_aws import f, g\n\ndef main():\n    page = f(region_name='x', params={})\n" ++
  "    for n in page.get('TableNames', []):\n        print(n)\n\nmain()\n"

/-- The script's bytes. -/
def src : Source := Source.ofText script

-- The arguments of the command: no working folder on the import path, the bytecode prefix, the
-- manifest's elements, the command's options.
#guard (commandArgs runtime { source := "/p/in/source.bytes", out := "/p/out", work := "/p/work",
                              stderr := "/p/stderr" }).toList ==
  ["-P", "-X", "pycache_prefix=/dev/null/no-bytecode", "-B", "-S", "-m", "verify_fake_command", "--runtime-dir", "/rt/test/1",
   "--source", "/p/in/source.bytes", "--out", "/p/out", "--pin-sha256", emptySha]

/-- A call record. -/
def callRec (start stop : Nat) (fn : String := "f") : Json :=
  Json.mkObj [("start", toJson start), ("stop", toJson stop), ("function", .str fn), ("operation", "svc F"),
    ("kind", "call")]

/-- A read record. -/
def readRec (start stop : Nat) (fn : String := "_pyhard_read_dynamodb_ListTables_TableNames") : Json :=
  Json.mkObj [("start", toJson start), ("stop", toJson stop), ("function", .str fn),
    ("operation", "dynamodb ListTables answer"), ("kind", "read"), ("changes", "none")]

/-- The entries of a run that calls `f` and reads. -/
def entriesJson : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj [("f", "svc F")]),
  ("operations", Json.mkObj [
    ("f", Json.mkObj [("kind", "call"), ("access", "read-only"), ("raises", "Exception")]),
    ("g", Json.mkObj [("kind", "call"), ("access", "write"), ("action", "svc:G"), ("level", "Write"), ("raises", "Exception")]),
    ("h", Json.mkObj [("kind", "call"), ("access", "write"), ("reason", "denylisted"), ("raises", "Exception")]),
    ("_pyhard_read_dynamodb_ListTables_TableNames", Json.mkObj [("kind", "read"), ("fact", "one-page"),
      ("outputToken", "LastEvaluatedTableName"), ("limitKey", "Limit"), ("limitMax", toJson (100 : Nat))])])]

/-- The members of a valid result.json without refusals. -/
def outputMembers : List (String × Json) := [
  ("schema", "pyhard-runtime-result/1"), ("runtime", "test/1"), ("pinSha256", .str emptySha),
  ("refusals", .arr #[]), ("tree", "script.python.st.ion"), ("admissionTree", "script.admission.python.st.ion"),
  ("modules", .arr #[Json.mkObj [("name", "_pyhard_aws"), ("file", "_pyhard_aws.py")]]),
  ("calls", .arr #[callRec 53 82, readRec 96 122]), ("entries", entriesJson)]

/-- `outputMembers` with member `k` set to `v`. -/
def setO (k : String) (v : Json) : List (String × Json) :=
  if outputMembers.any (·.1 == k) then outputMembers.map fun (k', v') => (k', if k' == k then v else v')
  else outputMembers ++ [(k, v)]

/-- What `CommandResult.parse` says of the members `ms`. -/
def resultOf (ms : List (String × Json)) : String :=
  match CommandResult.parse runtime "test/1" src (Json.mkObj ms).compress.toUTF8 with
  | .error e => e
  | .ok (.refused rs) => s!"refused {rs.toList.map fun r => (r.stage, r.rule, r.site.map fun s => (s.start, s.stop), r.message)}"
  | .ok (.output o) => s!"output {o.tree} {o.admissionTree} {o.modules} {o.records.size} {o.entries.operations.length}"

/-- A refusal of result.json. -/
def refusal (stage : String) (l c el ec : Nat) : Json :=
  Json.mkObj [("stage", .str stage), ("rule", "listing-use"), ("line", toJson l), ("col", toJson c),
    ("endLine", toJson el), ("endCol", toJson ec), ("message", "page is changed")]

/-- The members of a result.json with the refusals `rs`. -/
def refusedMembers (rs : Array Json) : List (String × Json) :=
  [("schema", "pyhard-runtime-result/1"), ("runtime", "test/1"), ("pinSha256", .str emptySha), ("refusals", .arr rs)]

/--
info: output script.python.st.ion script.admission.python.st.ion [(_pyhard_aws, _pyhard_aws.py)] 2 4
refused [(use-rules, ((some listing-use), ((some (96, 122)), page is changed))), (rewrite, ((some listing-use), ((some (31, 31)), page is changed)))]
a refusal of result.json has the stage 'verify'
a refusal of result.json has an unknown field 'hint'
a refusal of result.json starts at 6:40, which is not in the source
result.json has the schema 'pyhard-runtime-result/2'
result.json names the runtime 'other/1', not 'test/1'
result.json has another pin than the manifest's sha256
result.json has an unknown field 'pagingFacts'
result.json has an unknown field 'forms'
result.json has an unknown field 'tree'
a record of result.json's calls has an unknown field 'reaches'
a record of result.json's calls has the kind 'invoke'
a record of result.json's calls has no field 'changes'
the record of '_pyhard_read_x' has no entry
two records of result.json have the range of bytes 53 to 82
the records of result.json are not sorted by start
the record of 'f' at bytes 53 to 9999 doesn't fit the source
the record of '_pyhard_read_dynamodb_ListTables_TableNames' is a call, and its entry is not
the record of 'nope' has no entry
result.json generates the module 'json', which the manifest doesn't list
result.json generates no module, but has display names, operations or records
the entries of result.json are for the module 'other', which it doesn't generate
the entry of 'f' in result.json has an unknown field 'level'
the entry of 'f' in result.json has the access 'admin'
the entry of 'r' in result.json has no field 'limitMax'
result.json: 'a/b' is not a file name of the out folder
result.json names the file 'script.python.st.ion' twice
-/
#guard_msgs in
#eval do
  let ents (ops : List (String × Json)) : Json := Json.mkObj [("module", "_pyhard_aws"),
    ("defaultProperty", "no-exception-escapes"), ("displayNames", Json.mkObj []), ("operations", Json.mkObj ops)]
  let cases : List (List (String × Json)) := [
    outputMembers,
    refusedMembers #[refusal "use-rules" 5 14 5 40, refusal "rewrite" 3 2 3 2],
    refusedMembers #[refusal "verify" 5 14 5 40],
    refusedMembers #[Json.mkObj [("stage", "use-rules"), ("rule", "r"), ("line", toJson (5 : Nat)), ("col", toJson (14 : Nat)),
      ("endLine", toJson (5 : Nat)), ("endCol", toJson (41 : Nat)), ("message", "m"), ("hint", "x")]],
    refusedMembers #[refusal "use-rules" 6 40 6 41],
    setO "schema" "pyhard-runtime-result/2",
    setO "runtime" "other/1",
    setO "pinSha256" "00",
    setO "pagingFacts" (.arr #[]),
    setO "forms" "def f(): ...",
    refusedMembers #[refusal "use-rules" 5 14 5 40] ++ [("tree", Json.str "script.python.st.ion")],
    setO "calls" (.arr #[Json.mkObj [("start", toJson (53 : Nat)), ("stop", toJson (82 : Nat)), ("function", "f"),
      ("operation", "svc F"), ("kind", "call"), ("reaches", .arr #[])]]),
    setO "calls" (.arr #[Json.mkObj [("start", toJson (53 : Nat)), ("stop", toJson (82 : Nat)), ("function", "f"),
      ("operation", "svc F"), ("kind", "invoke")]]),
    setO "calls" (.arr #[Json.mkObj [("start", toJson (96 : Nat)), ("stop", toJson (122 : Nat)), ("function", "f"),
      ("operation", "x"), ("kind", "read")]]),
    setO "calls" (.arr #[readRec 96 122 "_pyhard_read_x"]),
    setO "calls" (.arr #[callRec 53 82, callRec 53 82]),
    setO "calls" (.arr #[readRec 96 122, callRec 53 82]),
    setO "calls" (.arr #[callRec 53 9999]),
    setO "calls" (.arr #[Json.mkObj [("start", toJson (53 : Nat)), ("stop", toJson (82 : Nat)),
      ("function", "_pyhard_read_dynamodb_ListTables_TableNames"), ("operation", "x"), ("kind", "call")]]),
    setO "calls" (.arr #[callRec 53 82 "nope"]),
    setO "modules" (.arr #[Json.mkObj [("name", "json"), ("file", "json.py")]]),
    (setO "modules" (.arr #[])),
    setO "entries" (Json.mkObj [("module", "other"), ("defaultProperty", "no-exception-escapes"),
      ("displayNames", Json.mkObj []), ("operations", Json.mkObj [])]) |>.map fun (k, v) => (k, if k == "calls" then .arr #[] else v),
    setO "entries" (ents [("f", Json.mkObj [("kind", "call"), ("access", "read-only"), ("level", "x"), ("raises", "E")])]),
    setO "entries" (ents [("f", Json.mkObj [("kind", "call"), ("access", "admin"), ("raises", "E")])]),
    setO "entries" (ents [("r", Json.mkObj [("kind", "read"), ("fact", "one-page"), ("outputToken", "T"), ("limitKey", "L")])]),
    setO "tree" "a/b",
    setO "admissionTree" "script.python.st.ion" |>.map fun (k, v) => (k, if k == "modules" then
      .arr #[Json.mkObj [("name", "_pyhard_aws"), ("file", "script.python.st.ion")]] else v)]
  for c in cases do IO.println (resultOf c)

-- With the manifest's read functions gone, a read record names none of them.
#guard
  let m := (Manifest.parse (bytesOf (setM "reads" (.arr #[])))).toOption.get!
  (CommandResult.parse { runtime with manifest := m } "test/1" src (Json.mkObj outputMembers).compress.toUTF8 |>.toOption).isNone

-- A script with no AWS call: no module, no record, and entries of empty display names and operations.
#guard resultOf (setO "modules" (.arr #[]) |>.map fun (k, v) => (k,
    if k == "calls" then .arr #[] else if k == "entries" then
      Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
        ("displayNames", Json.mkObj []), ("operations", Json.mkObj [])] else v)) ==
  "output script.python.st.ion script.admission.python.st.ion [] 0 0"

/-- A result.json with `n` call records, each of its own function, and a source that holds their
ranges. -/
def manyRecords (n : Nat) : Source × ByteArray :=
  let calls := (List.range n).map fun i => callRec (2 * i) (2 * i + 1) s!"f{i}"
  let ops := (List.range n).map fun i =>
    (s!"f{i}", Json.mkObj [("kind", "call"), ("access", "read-only"), ("raises", "Exception")])
  let ms := setO "calls" (.arr calls.toArray) |>.map fun (k, v) => (k, if k == "entries" then
    Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
      ("displayNames", Json.mkObj []), ("operations", Json.mkObj ops)] else v)
  (Source.ofText ("".pushn 'a' (2 * n + 2)), (Json.mkObj ms).compress.toUTF8)

-- Linear in the records: each record's entry is found in a map built once.
#eval scalesLinearly "result.json's records" 2000 (fourfold manyRecords) fun (src, b) =>
  match CommandResult.parse runtime "test/1" src b with
  | .ok (.output o) => o.records.size == (o.entries.operations.length)
  | _ => false

/-! ## The command's standard error -/

-- The excerpt drops a character that its end cuts; bytes that aren't UTF-8 give no text.
#guard utf8Prefix "abé".toUTF8 == "abé"
#guard utf8Prefix ("abé".toUTF8.extract 0 3) == "ab"
#guard utf8Prefix ⟨#[0xff, 0x41]⟩ == ""
#guard utf8Prefix .empty == ""

-- Only a file's first bytes are read: the number of bytes read of 300000, with 2000 and with
-- 1000000 to read.
/--
info: 2000
300000
-/
#guard_msgs in
#eval IO.FS.withTempFile fun h path => do
  h.write ("".pushn 'x' 300000).toUTF8
  h.flush
  for n in [2000, 1000000] do
    IO.println (← readPrefix path n).size

/-! ## PySpec's folders -/

-- The run's private folder holds only the command's folders `in/`, `out/` and `work/` (no bytecode
-- cache). PySpec's folders are made fresh and empty, in a folder of their own, which isn't under the
-- run's private folder: whether any of them is under it, and how many entries each holds.
/--
info: [in, out, work]
false
[0, 0, 0]
-/
#guard_msgs in
#eval do
  let root ← IO.FS.createTempDir
  let _ ← CommandFolders.create root "x".toUTF8
  IO.println ((← root.readDir).map (·.fileName) |>.qsort (· < ·)).toList
  let ps ← PySpecFolders.create
  let under (p : System.FilePath) : Bool := p.toString.startsWith (root.toString ++ "/") || p == root
  IO.println ([ps.root, ps.models, ps.forms, ps.scratch, ps.python].any under)
  IO.println (← [ps.models, ps.forms, ps.scratch].mapM fun (d : System.FilePath) => return (← d.readDir).size)
  IO.FS.removeDirAll ps.root
  IO.FS.removeDirAll root

-- A tool's text names the run's folders by fixed tokens.
#guard scrubPaths "/tmp/r" "/tmp/p" "/tmp/p/models/a.py:8: x; /tmp/r/out/t.ion; /tmp/rx/y" ==
  "<pyspec>/models/a.py:8: x; <run>/out/t.ion; /tmp/rx/y"

/-! ## Lines and columns back to bytes -/

/-- The line table of "ab\ncé\n": `é` takes 2 bytes. -/
def lt : LineTable := LineTable.ofBytes "ab\ncé\n".toUTF8

#guard [(1, 1), (1, 3), (2, 2), (2, 3), (3, 1)].map (fun (l, c) => lt.offsetOf l c) ==
  [some 0, some 2, some 4, some 6, some 7]
-- Past a line's end, at line or column 0, or past the last line: none.
#guard [(1, 4), (0, 1), (1, 0), (2, 4), (4, 1)].map (fun (l, c) => lt.offsetOf l c) == [none, none, none, none, none]
-- Each offset that starts a character goes back to itself.
#guard [0, 1, 2, 3, 4, 6, 7].all fun o => (lt.lineCol o).bind (fun (l, c) => lt.offsetOf l c) == some o

/-! ## The name check, and the reasons of a wrong input -/

#guard nameClash ["__main__", "_pyhard_aws", "demo_task"] == none
#guard nameClash ["__main__", "demo_task", "_pyhard_aws", "demo_task"] == some "demo_task"

/-- `n` distinct module names, and the same with the first repeated at the end. -/
def names (n : Nat) : List String := (List.range n).map (s!"m{·}")

#eval scalesLinearly "name check" 20000 (fourfold names) (nameClash · |>.isNone)
#eval scalesLinearly "name check, a clash at the end" 20000
  (fourfold fun n => names n ++ ["m0"]) (nameClash · == some "m0")

-- A stage that the runtime gave a wrong input is "runtime-invalid", one that the command gave one is
-- "internal"; both with the stage.
#guard reasonOf (.incomplete { stage := "runtime", why := .invalidSetup "x" }) == "runtime-invalid"
#guard reasonOf (.incomplete { stage := "runtime", why := .internal "x" }) == "internal"
#guard stageOf (.incomplete { stage := "runtime", why := .internal "x" }) == some "runtime"
#guard (Outcome.of (stopped "runtime" (.internal "x"))).decision == .noVerdict

/-! ## Merging the loads of the models -/

/-- A loaded model `m` of origin `o` whose signatures have the bytes `b`. -/
def loaded (m : String) (o : ModuleOrigin) (b : List UInt8) : LoadedModel :=
  { input := { module := (StrataPython.ModuleName.ofString? m).get!, version := some 2, sigs := #[] },
    origin := o, bytes := ⟨b.toArray⟩ }

/-- What merging the loads `ls` gives: the modules kept, in order, or why the run stops. -/
def mergeOf (ls : Array LoadedModel) : String :=
  match mergeLoads ls with
  | .ok ms => s!"{ms.toList.map fun l => toString l.input.module}"
  | .error (.invalidSetup m) => s!"runtime-invalid: {m}"
  | .error (.internal m) => s!"internal: {m}"
  | .error _ => "other"

-- One module with the same signatures twice is kept once; with different signatures, the run stops,
-- "runtime-invalid" when both copies come from task models and "internal" when a generated module
-- brought either.
#guard mergeOf #[loaded "a" .task [1], loaded "b" .generated [2], loaded "a" .generated [1]] == "[a, b]"
#guard mergeOf #[loaded "a" .task [1], loaded "a" .task [2]] ==
  "runtime-invalid: two loads of models give the module 'a' with different signatures"
#guard mergeOf #[loaded "a" .task [1], loaded "a" .generated [2]] ==
  "internal: two loads of models give the module 'a' with different signatures"
#guard mergeOf #[loaded "a" .generated [1], loaded "a" .task [2]] ==
  "internal: two loads of models give the module 'a' with different signatures"

/-- A verdict whose facts for the script are `f`. -/
def verdictWith (f : Facts) : Admission.Verdict := { rejections := #[], unchecked := #[], facts := #[("__main__", f)] }

/-- Facts with an entry for a class. -/
def classFacts : Facts := { classes := ({} : Std.HashMap (Nat × Nat) (Array Attr)).insert (0, 1) #[] }

/-- Facts with an entry for an expression. -/
def exprFacts : Facts := { exprs := ({} : Std.HashMap (Nat × Nat × String) (Array Attr)).insert (0, 1, "Call") #[] }

-- Admission's facts: all of them when the verified tree is the admitted tree; otherwise only the
-- module's attributes.
/-- The counts of the module's, the classes' and the expressions' facts in `f`. -/
def factCounts (f : Facts) : Nat × Nat × Nat := (f.module.size, f.classes.size, f.exprs.size)

/-- Facts with a module attribute and an entry for a class and for an expression. -/
def allFacts : Facts := { module := #[(Facts.key ["admission"], .list #[])], classes := classFacts.classes, exprs := exprFacts.exprs }

#guard factCounts (translatorFacts { rejections := #[], unchecked := #[] } true) == (0, 0, 0)
#guard factCounts (translatorFacts (verdictWith allFacts) true) == (1, 1, 1)
#guard factCounts (translatorFacts (verdictWith allFacts) false) == (1, 0, 0)
#guard factCounts (translatorFacts (verdictWith classFacts) false) == (0, 0, 0)

-- `sameTree` compares node for node and range for range.
/-- The statement `pass` at bytes `a` to `b`. -/
def passAt (a b : Nat) : StrataPython.stmt StrataDDM.SourceRange := .Pass ⟨⟨a⟩, ⟨b⟩⟩

#guard sameTree #[passAt 0 4] #[passAt 0 4]
#guard !sameTree #[passAt 0 4] #[passAt 1 5]
#guard !sameTree #[passAt 0 4] #[passAt 0 4, passAt 5 9]
#guard sameTree #[] #[]

/-! ## The environment of the Python children -/

-- Every Python child gets the same whole environment, whatever the caller's is: the system's PATH,
-- a HOME below /dev/null, and PyHard's five variables.
#guard childEnv ["/a", "/b"] ==
  #[("PATH", some "/usr/bin:/bin"), ("HOME", some "/dev/null/no-home"), ("PYTHONPATH", some "/a:/b"), ("PYTHONDONTWRITEBYTECODE", some "1"),
    ("PYTHONPYCACHEPREFIX", some "/dev/null/no-bytecode"), ("PYTHONSAFEPATH", some "1"),
    ("PYTHONNOUSERSITE", some "1")]
-- PySpec's interpreter wrapper adds the children's options and -S, and holds no variable.
#guard pythonScript "/py" == some "#!/bin/sh\nexec '/py' '-P' '-X' 'pycache_prefix=/dev/null/no-bytecode' -S \"$@\"\n"
-- A quote in the interpreter's path gives no wrapper.
#guard pythonScript "/p'y" == none
-- The import path's entries must be absolute paths without ':': an empty or relative entry would
-- put the working folder back on the import path.
#guard importPathError? ["/a", "/b/c"] == none
#guard importPathError? ["/a", ""] == some ""
#guard importPathError? ["rel/dir"] == some "rel/dir"
#guard importPathError? ["."] == some "."
#guard importPathError? ["/a:b"] == some "/a:b"
-- The kernel's folders, whose files the kernel makes, and may make differently for each process.
#guard kernelPath "/proc"
#guard kernelPath "/proc/self/cwd"
#guard kernelPath "/dev"
#guard kernelPath "/dev/fd/3"
#guard !kernelPath "/procs/a"
#guard !kernelPath "/devices"
#guard !kernelPath "/home/u/lib"

-- `checkedConfig`: the interpreter's path must be absolute, and its resolution must stay outside
-- /proc and /dev; the checked configuration keeps that path. Each entry of the import path must be
-- an absolute path without ':' that resolves to a path outside /proc and /dev and other than the
-- working folder; the checked configuration holds the entries' real paths (a link gives its target).
/--
info: the interpreter's path 'python3.12' isn't absolute
the interpreter's path '<tmp>/missing' can't be followed: '<tmp>/missing' can't be read
the interpreter's path '<tmp>/null' leads through /proc or /dev
the interpreter's path '<tmp>/viadev' leads through /proc or /dev
ok <tmp>/rel []
ok <tmp>/sublink/../py []
the interpreter's path '<tmp>/climb' leads through /proc or /dev
the interpreter's path '<tmp>/loopa' can't be followed: '<tmp>/loopa' has more than 40 links
the interpreter's path '<tmp>/lproc/../py' leads through /proc or /dev
the interpreter's path '<tmp>/lbad' can't be followed: '<tmp>/lbad' can't be read
the import path's entry '' isn't an absolute path without ':'
the import path's entry '<tmp>/missing' can't be resolved
the import path's entry '<tmp>/dev' leads to '/dev', which a child can't use
the import path's entry '<tmp>/colon' leads to '<tmp>/a:b', which a child can't use
the import path's entry '.../cwd' leads to the working folder of PySpec's children
ok <tmp>/pylink [<tmp>/lib, <tmp>/lib]
-/
#guard_msgs in
#eval do
  let dir ← IO.FS.realPath (← IO.FS.createTempDir)
  IO.FS.createDir (dir / "lib")
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev", (dir / "dev").toString] }
  -- A link to a folder whose name holds ':', which would split the entry in PYTHONPATH.
  IO.FS.createDir (dir / "a:b")
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "a:b").toString, (dir / "colon").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "lib").toString, (dir / "link").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev/null", (dir / "null").toString] }
  IO.FS.writeFile (dir / "py") ""
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "py").toString, (dir / "pylink").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "/dev/../" ++ (dir / "py").toString, (dir / "viadev").toString] }
  -- A relative link; a `..` after a linked folder, which goes up from the folder that the link leads
  -- to; a relative link whose `..` steps reach /dev; two links that lead to each other; a link into
  -- /proc followed by `..`, which is followed before the `..` (so `<tmp>/py` isn't what it reaches).
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "py", (dir / "rel").toString] }
  IO.FS.createDirAll (dir / "real" / "sub")
  IO.FS.writeFile (dir / "real" / "py") ""
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "real" / "sub").toString, (dir / "sublink").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", String.join (List.replicate 40 "../") ++ "dev/null", (dir / "climb").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "loopb").toString, (dir / "loopa").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "loopa").toString, (dir / "loopb").toString] }
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "/proc/self/cwd", (dir / "lproc").toString] }
  -- A link whose target isn't UTF-8 (on a file system that allows such a name), which PyHard can't read.
  discard <| IO.Process.output { cmd := "/bin/sh", args := #["-c", "ln -s \"$(printf '\\377')\" \"$0\"", (dir / "lbad").toString] }
  let cfg : Config := { runtimes := "/r", python := (dir / "pylink").toString, pythonPath := [], deadline := 0 }
  let tmp (s : String) : String := s.replace dir.toString "<tmp>"
  -- The messages without the system's error texts.
  let short (e : String) : String :=
    let e := match e.splitOn "can't be read: " with | a :: _ :: _ => a ++ "can't be read" | _ => e
    match e.splitOn "can't be resolved: " with | a :: _ :: _ => a ++ "can't be resolved" | _ => e
  for c in [{ cfg with python := "python3.12" }, { cfg with python := (dir / "missing").toString },
            { cfg with python := (dir / "null").toString }, { cfg with python := (dir / "viadev").toString },
            { cfg with python := (dir / "rel").toString }, { cfg with python := (dir / "sublink").toString ++ "/../py" },
            { cfg with python := (dir / "climb").toString }, { cfg with python := (dir / "loopa").toString },
            { cfg with python := (dir / "lproc").toString ++ "/../py" }, { cfg with python := (dir / "lbad").toString },
            { cfg with pythonPath := [""] },
            { cfg with pythonPath := [(dir / "missing").toString] }, { cfg with pythonPath := [(dir / "dev").toString] },
            { cfg with pythonPath := [(dir / "colon").toString] },
            { cfg with pythonPath := [(← IO.currentDir).toString] },
            { cfg with pythonPath := [(dir / "lib").toString, (dir / "link").toString] }] do
    match ← checkedConfig c with
    | .ok c => IO.println s!"ok {tmp c.config.python} {c.config.pythonPath.map tmp}"
    | .error e => IO.println ((tmp (short e)).replace (← IO.currentDir).toString ".../cwd")
  IO.FS.removeDirAll dir

/-! ## The modules that reach the lowering -/

/-- A function with a loop invariant at the head of its loop. -/
def invariantText : String := "module m {
  func @m.f(%c.0 : base.Bool) -> base.Bool {
    entry.0(%c.0 : base.Bool):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          ret(true)
      }
      branch(%c.0) ^latch.0() ^done.0()
    latch.0():
      jump ^head.0()
    done.0():
      ret(%c.0)
  }
}
"

/-- A module that declares a ghost. -/
def ghostText : String := "module m {
  ghost @m.g : base.Bool
}
"

/-- A module with neither. -/
def plainText : String := "module m {
  func @m.f(%c.0 : base.Bool) -> base.Bool {
    entry.0(%c.0 : base.Bool):
      ret(%c.0)
  }
}
"

-- `loweringSetProblem`: a ghost is refused by the module's origin (the script's module is the run's
-- own, so "internal"); a loop invariant in the script or in a model doesn't stop the run, and
-- neither does a module with neither.
/--
info: script with an invariant: none
task model with an invariant: none
script with a ghost: some { stage := "runtime",
  why := Strata.Dyn.Verify.Incomplete.Why.internal "the script's module names the ghost m.g",
  detail := none }
task model with a ghost: some { stage := "runtime",
  why := Strata.Dyn.Verify.Incomplete.Why.invalidSetup "the module 'm' declares or names the ghost m.g",
  detail := none }
generated module with a ghost: some { stage := "runtime",
  why := Strata.Dyn.Verify.Incomplete.Why.internal "the module 'm' declares or names the ghost m.g",
  detail := none }
task model with a ghost, script with an invariant: some { stage := "runtime",
  why := Strata.Dyn.Verify.Incomplete.Why.invalidSetup "the module 'm' declares or names the ghost m.g",
  detail := none }
plain: none
-/
#guard_msgs in
#eval show IO Unit from do
  let read (t : String) : IO (Module Py.env Info) := do
    match ← Module.read Py.env t "t.dyn" with
    | .ok m => pure m
    | .error e => throw <| .userError s!"{e}"
  let inv ← read invariantText
  let gh ← read ghostText
  let plain ← read plainText
  let mm (m : Module Py.env Info) (o : ModuleOrigin) : ModelModule := { name := "m", module := m, origin := o }
  for (what, r) in [("script with an invariant", loweringSetProblem (some inv) #[]),
      ("task model with an invariant", loweringSetProblem none #[mm inv .task]),
      ("script with a ghost", loweringSetProblem (some gh) #[]),
      ("task model with a ghost", loweringSetProblem none #[mm gh .task]),
      ("generated module with a ghost", loweringSetProblem none #[mm gh .generated]),
      ("task model with a ghost, script with an invariant", loweringSetProblem (some inv) #[mm gh .task]),
      ("plain", loweringSetProblem (some plain) #[mm plain .task])] do
    IO.println s!"{what}: {repr r}"

end StrataPython.Dyn.VerifyRuntimeTest
