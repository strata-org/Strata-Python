/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Report
meta import StrataPython.Dyn.Verify.Report

set_option autoImplicit false

/-! # The claim rules of a manifest, and the verification report

The claim rules: the demo's, and each kind of rules that `parseClaimRules` and `mergeProfile`
refuse, among them rules that would claim complete listings for a script that reads one page. The
report: its JSON for the demo's first draft and its repair, for each other decision and for a stage
that gives its tool's text as its detail, and the decision, reason and stage of each reason code;
the order of the findings; PyHard's trusted entries and their order; the order of its keys; the
fields that a caller reads before it runs the script; and the decision, claims and trusted entries
of reports whose fields for the reader are erased. -/

namespace StrataPython.Dyn.VerifyReportTest

open Lean Strata.Dyn.Verify StrataPython.Dyn.Verify

/-! ## The claim rules -/

def manifestText : String := r#"{"name": "pyhard-demo/1",
 "claims": {"properties": [
  {"tag": "no-exception-escapes", "id": "no-exception-escapes", "shape": "escape"},
  {"tag": "RO", "id": "read-only", "shape": "deny", "trustedEntry": "aws-reads", "checkName": "write"},
  {"tag": "complete-listings", "id": "complete-listings", "shape": "requires", "trustedEntry": "listing-reads",
   "forms": "def _pyhard_read_dynamodb_ListTables_TableNames(page):\n    assert \"LastEvaluatedTableName\" not in page, \"complete-listings: one whole page\"\n"}]},
 "trusted": [
  {"id": "aws-answers", "text": "AWS answers as the pinned models say."},
  {"id": "model-frames", "text": "A call of a model function rebinds no name that an admitted script's code can name, and changes no object that existed before the call and that the script's code can read. Such names are every name of the script's own module and of the builtins, and the members that it reads as M.n through a module it imports. Such objects are every object that the script made or that an earlier call returned, every element, key and value inside these at any depth, and every object that such a name holds."},
  {"id": "aws-raises", "text": "An AWS call raises only Exception subclasses."},
  {"id": "aws-fresh", "text": "Every dict and list in an AWS answer is new."},
  {"id": "aws-json", "text": "Every value in an AWS answer has an exact built-in type: dict, list, str, int, float, bool or None, because the runtime decodes each answer with json.loads, with no hooks."},
  {"id": "aws-reads", "text": "Every operation that the access-level rule doesn't find read-only has a model that requires False. The rule finds an operation read-only only when the pinned Service Authorization Reference lists at least one action for it, every listed action is a List or Read action, the rule can read every field of those entries, and the pinned denylist names neither the operation nor its actions. An operation that lists at least one action, all of them List or Read actions, changes no resource or setting in the account (AWS may still log, meter and bill the call, and update IAM's last-accessed data, such as the calling role's RoleLastUsed), unless the pinned denylist names the operation or one of its actions."},
  {"id": "mediator-pages", "text": "With its limit key at most the pinned maximum, a call_boto3 call returns one raw page."},
  {"id": "listing-reads", "text": "Every dynamodb ListTables call passes params exactly {\"Limit\": n}, and its model requires that n is an int, not a bool, from 1 to 100. The script reads a ListTables answer's TableNames only through a requires that the answer has no LastEvaluatedTableName, and it changes no answer and no list read from one. An answer of a ListTables call whose Limit is an int from 1 to 100 lists every table of its Region when it has no LastEvaluatedTableName."},
  {"id": "runtime-pinned", "text": "The runtime loads exactly its pinned files."},
  {"id": "task-code", "text": "The code of demo_task does what its model says."},
  {"id": "run-env", "text": "Nothing interrupts the run, and printing works."},
  {"id": "cpython", "text": "CPython 3.12 runs the script."},
  {"id": "no-hooks", "text": "No trace or profile hook is set."},
  {"id": "use-rules", "text": "The use rules and the call rewrite are correct. The rewrite replaces every read of a ListTables answer's TableNames, and only those, and the use rules let a list read from an answer only be iterated."},
  {"id": "model-generator", "text": "The generated models match the pinned data."},
  {"id": "main-start", "text": "The script runs once, in a new CPython 3.12 process, as the module __main__: compiled once from exactly the verified bytes, without the launcher's future flags and without -O, and run in a new namespace that holds only __name__, __builtins__ and call_boto3. For a script that admission admits, this start behaves as the import of a program module named __main__: the two differ only in the module dunders, sys.modules[\"__main__\"], the file name \"<script>\" and when demo_task's module code runs, and admission rejects every read of a module dunder, of sys and of frames, while demo_task's module code has no effect that the script can see."}],
 "reads": [{"function": "_pyhard_read_dynamodb_ListTables_TableNames", "key": "TableNames"}]}"#

def forms : String :=
  "def _pyhard_read_dynamodb_ListTables_TableNames(page):\n    assert \"LastEvaluatedTableName\" not in page, \"complete-listings: one whole page\"\n"

def escapes : Property := { tag := "no-exception-escapes", id := "no-exception-escapes", shape := .escape }
def readOnly : Property := { tag := "RO", id := "read-only", shape := .deny "aws-reads" (some "write") }
def listings : Property :=
  { tag := "complete-listings", id := "complete-listings", shape := .requires "listing-reads" forms }

/-- The demo runtime's trusted entries, in the manifest's order. -/
def runtimeTrusted : List TrustedEntry := [
  .text "aws-answers" "AWS answers as the pinned models say.",
  .text "model-frames" "A call of a model function rebinds no name that an admitted script's code can name, and changes no object that existed before the call and that the script's code can read. Such names are every name of the script's own module and of the builtins, and the members that it reads as M.n through a module it imports. Such objects are every object that the script made or that an earlier call returned, every element, key and value inside these at any depth, and every object that such a name holds.",
  .text "aws-raises" "An AWS call raises only Exception subclasses.",
  .text "aws-fresh" "Every dict and list in an AWS answer is new.",
  .text "aws-json" "Every value in an AWS answer has an exact built-in type: dict, list, str, int, float, bool or None, because the runtime decodes each answer with json.loads, with no hooks.",
  .text "aws-reads" "Every operation that the access-level rule doesn't find read-only has a model that requires False. The rule finds an operation read-only only when the pinned Service Authorization Reference lists at least one action for it, every listed action is a List or Read action, the rule can read every field of those entries, and the pinned denylist names neither the operation nor its actions. An operation that lists at least one action, all of them List or Read actions, changes no resource or setting in the account (AWS may still log, meter and bill the call, and update IAM's last-accessed data, such as the calling role's RoleLastUsed), unless the pinned denylist names the operation or one of its actions.",
  .text "mediator-pages" "With its limit key at most the pinned maximum, a call_boto3 call returns one raw page.",
  .text "listing-reads" "Every dynamodb ListTables call passes params exactly {\"Limit\": n}, and its model requires that n is an int, not a bool, from 1 to 100. The script reads a ListTables answer's TableNames only through a requires that the answer has no LastEvaluatedTableName, and it changes no answer and no list read from one. An answer of a ListTables call whose Limit is an int from 1 to 100 lists every table of its Region when it has no LastEvaluatedTableName.",
  .text "runtime-pinned" "The runtime loads exactly its pinned files.",
  .text "task-code" "The code of demo_task does what its model says.",
  .text "run-env" "Nothing interrupts the run, and printing works.",
  .text "cpython" "CPython 3.12 runs the script.",
  .text "no-hooks" "No trace or profile hook is set.",
  .text "use-rules" "The use rules and the call rewrite are correct. The rewrite replaces every read of a ListTables answer's TableNames, and only those, and the use rules let a list read from an answer only be iterated.",
  .text "model-generator" "The generated models match the pinned data.",
  .text "main-start" "The script runs once, in a new CPython 3.12 process, as the module __main__: compiled once from exactly the verified bytes, without the launcher's future flags and without -O, and run in a new namespace that holds only __name__, __builtins__ and call_boto3. For a script that admission admits, this start behaves as the import of a program module named __main__: the two differ only in the module dunders, sys.modules[\"__main__\"], the file name \"<script>\" and when demo_task's module code runs, and admission rejects every read of a module dunder, of sys and of frames, while demo_task's module code has no effect that the script can see."]

def rules : ClaimRules :=
  { properties := [escapes, readOnly, listings], trusted := runtimeTrusted,
    reads := [{ function := "_pyhard_read_dynamodb_ListTables_TableNames", key := "TableNames" }] }

/-- The claim rules of the manifest text `s`. -/
def rulesOf (s : String) : Except String ClaimRules := do
  parseClaimRules (← Json.parse s)

/-- Why `rulesOf` refuses `s`, if it does. -/
def problemOf (s : String) : Option String :=
  match rulesOf s with
  | .ok _ => none
  | .error e => some e

/-- The forms field of `manifestText`, as JSON text. -/
def formsField : String :=
  "\"forms\": \"def _pyhard_read_dynamodb_ListTables_TableNames(page):\\n    assert \\\"LastEvaluatedTableName\\\" not in page, \\\"complete-listings: one whole page\\\"\\n\""

/-- `manifestText` with `a` replaced by `b`; `a` must occur in it once. -/
def edit (a b : String) : String :=
  if (manifestText.splitOn a).length == 2 then manifestText.replace a b else "edit: no match"

/-- `manifestText` with each `a` of `abs` replaced by its `b`, in order; each `a` must occur once. -/
def edits (abs : List (String × String)) : String :=
  abs.foldl (fun t (a, b) => if (t.splitOn a).length == 2 then t.replace a b else "edit: no match") manifestText

#guard (rulesOf manifestText).toOption == some rules
-- A deny property's checkName is optional.
#guard (rulesOf (edit ", \"checkName\": \"write\"" "")).toOption.map (·.properties) ==
  some [escapes, { readOnly with shape := .deny "aws-reads" none }, listings]
-- A field that must be an object and isn't is refused.
#guard (match fieldsExactly "the claims of the manifest" (Json.arr #[]) ["properties"] with
  | .error e => e | .ok _ => "") == "the claims of the manifest is not an object"

-- Every object has exactly its fields: a misspelled or extra field is refused, not ignored, and so
-- is a missing one.
#guard problemOf (edit "\"claims\": {\"properties\": [" "\"claims\": {\"needs\": [], \"properties\": [") ==
  some "the claims of the manifest has an unknown field 'needs'"
#guard problemOf (edit "\"trustedEntry\": \"aws-reads\", " "") ==
  some "the property 'RO' has no field 'trustedEntry'"
#guard problemOf (edit "\"trustedEntry\": \"aws-reads\"" "\"trustedentry\": \"aws-reads\"") ==
  some "the property 'RO' has an unknown field 'trustedentry'"
#guard problemOf (edit "\"checkName\": \"write\"" "\"checkName\": 1") ==
  some "the field 'checkName' of the property 'RO' is not a string"
#guard problemOf (edit "\"id\": \"no-exception-escapes\", \"shape\": \"escape\"}"
    "\"id\": \"no-exception-escapes\", \"shape\": \"escape\", \"trustedEntry\": \"aws-reads\"}") ==
  some "the property 'no-exception-escapes' has an unknown field 'trustedEntry'"
#guard problemOf (edit "\"id\": \"no-exception-escapes\", \"shape\": \"escape\"}"
    "\"id\": 7, \"shape\": \"escape\"}") ==
  some "the field 'id' of the property 'no-exception-escapes' is not a string"
#guard problemOf (edit "{\"tag\": \"no-exception-escapes\", " "{") ==
  some "a property has no field 'tag'"
#guard problemOf (edit "\"shape\": \"escape\"" "\"shape\": [\"escape\"]") ==
  some "the field 'shape' of the property 'no-exception-escapes' is not a string"
-- The forms are on a `requires` property, always, and on no other.
#guard problemOf (edit (",\n   " ++ formsField) "") ==
  some "the property 'complete-listings' has no field 'forms'"
#guard problemOf (edit "\"checkName\": \"write\"" "\"forms\": \"def f(): pass\"") ==
  some "the property 'RO' has an unknown field 'forms'"
#guard problemOf (edit "\"trustedEntry\": \"listing-reads\"," "\"trustedEntry\": \"listing-reads\", \"checkName\": \"read\",") ==
  some "the property 'complete-listings' has an unknown field 'checkName'"
-- A trusted entry has an id and a text; the manifest can't name a stage instead.
#guard problemOf (edit "{\"id\": \"cpython\", \"text\": \"CPython 3.12 runs the script.\"}"
    "{\"id\": \"cpython\", \"from\": \"admission\"}") ==
  some "a trusted entry has an unknown field 'from'"
#guard problemOf (edit "\"key\": \"TableNames\"" "\"key\": \"TableNames\", \"kind\": \"read\"") ==
  some "a read function has an unknown field 'kind'"
#guard problemOf (edit "\"trusted\": [" "\"trusted\": 3, \"x\": [") == some "the field 'trusted' of the manifest is not an array"
#guard problemOf (edit "\"reads\": [" "\"read\": [") == some "the manifest has no field 'reads'"
#guard problemOf "[]" == some "the manifest has no field 'claims'"

-- A shape other than the three doesn't parse, e.g. `main-ensures`. Nor does any of the four rules
-- below, each of which would claim complete listings for a script that reads one page.
#guard problemOf (edit "\"shape\": \"requires\"" "\"shape\": \"main-ensures\"") ==
  some "the property 'complete-listings' has the shape 'main-ensures', which is none of escape, deny and requires"
-- A "needs" rule on ListTables' limit requires.
#guard problemOf (edit "\"shape\": \"requires\", \"trustedEntry\": \"listing-reads\","
    "\"shape\": \"needs\", \"needs\": [{\"kind\": \"precondition\", \"function\": \"_pyhard_aws.ListTables\"}],") ==
  some "the property 'complete-listings' has the shape 'needs', which is none of escape, deny and requires"
-- The property denied by default and claimed per site.
#guard problemOf (edit "\"trustedEntry\": \"listing-reads\"," "\"trustedEntry\": \"listing-reads\", \"denyByDefault\": true,") ==
  some "the property 'complete-listings' has an unknown field 'denyByDefault'"
-- A second property with the report id complete-listings.
#guard problemOf (edit "\"tag\": \"RO\", \"id\": \"read-only\"" "\"tag\": \"RO\", \"id\": \"complete-listings\"") ==
  some "the profile names the report id 'complete-listings' twice"
-- A "needs" rule on an invariant of main.
#guard problemOf (edit "\"shape\": \"requires\", \"trustedEntry\": \"listing-reads\","
    "\"shape\": \"needs\", \"needs\": [{\"kind\": \"invariant\", \"function\": \"__main__.main\"}],") ==
  some "the property 'complete-listings' has the shape 'needs', which is none of escape, deny and requires"

-- `Profile.problem`'s refusals, through the manifest.
#guard problemOf (edits [("\"tag\": \"RO\"", "\"tag\": \"read-only\""),
    ("\"tag\": \"complete-listings\"", "\"tag\": \"read-only-x\"")]) ==
  some "the tag 'read-only-x' starts with the tag 'read-only'"
#guard problemOf (edit "\"tag\": \"complete-listings\"" "\"tag\": \"RO\"") ==
  some "the profile names the tag 'RO' twice"
#guard problemOf (edit "\"tag\": \"complete-listings\"" "\"tag\": \"F3a: x\"") ==
  some "the tag 'F3a: x' is empty or holds ':', so no clause can have it"
#guard problemOf (edit "\"shape\": \"deny\", \"trustedEntry\": \"aws-reads\", \"checkName\": \"write\"" "\"shape\": \"escape\"") ==
  some "the properties 'no-exception-escapes', 'RO' all have the shape escape"
#guard problemOf (edit "{\"tag\": \"no-exception-escapes\", \"id\": \"no-exception-escapes\", \"shape\": \"escape\"},\n" "") ==
  some "no property has the shape escape"
#guard problemOf (edit "\"trustedEntry\": \"aws-reads\"" "\"trustedEntry\": \"aws-writes\"") ==
  some "the property 'RO' rests on the trusted entry 'aws-writes', which the profile doesn't have"
#guard problemOf (edit "{\"id\": \"aws-reads\"" "{\"id\": \"aws-read\"") ==
  some "the property 'RO' rests on the trusted entry 'aws-reads', which the profile doesn't have"
#guard problemOf (edit "{\"id\": \"cpython\"" "{\"id\": \"aws-fresh\"") ==
  some "the profile names the trusted entry 'aws-fresh' twice"
#guard problemOf (edit formsField "\"forms\": \"\\n\"") ==
  some "the property 'complete-listings' has the shape requires but no clause forms"
-- The runtime can't use PyHard's own ids, and names each read function once.
#guard problemOf (edit "{\"id\": \"cpython\"" "{\"id\": \"runtime-trees\"") ==
  some "the manifest's trusted entry 'runtime-trees' has the id of one of PyHard's own trusted entries"
#guard problemOf (edit "{\"id\": \"cpython\"" "{\"id\": \"runtime-models\"") ==
  some "the manifest's trusted entry 'runtime-models' has the id of one of PyHard's own trusted entries"
-- Nor the id of one of admission's trust kinds, which a report lists after the runtime's entries.
#guard problemOf (edit "{\"id\": \"cpython\"" "{\"id\": \"faithful-models\"") ==
  some "the manifest's trusted entry 'faithful-models' has the id of one of admission's trust kinds"
#guard problemOf (edit "\"reads\": [" "\"reads\": [{\"function\": \"_pyhard_read_dynamodb_ListTables_TableNames\", \"key\": \"Other\"}, ") ==
  some "the manifest names the read function '_pyhard_read_dynamodb_ListTables_TableNames' twice"

/-- `manifestText` with a `derivedFrom` on the trusted entry aws-json, whose JSON text is `ds`. -/
def derivedAs (ds : String) : String :=
  edit "{\"id\": \"aws-json\", " s!"\{\"id\": \"aws-json\", \"derivedFrom\": {ds}, "

-- A trusted entry may name the other entries of the manifest that the runtime derives it from.
#guard (rulesOf (derivedAs "[\"aws-answers\", \"cpython\"]")).toOption.map (·.derivedFrom) ==
  some [("aws-json", ["aws-answers", "cpython"])]
-- At least one, none twice, not the entry itself, none of PyHard's own, and each one that the
-- manifest lists, in an array of strings.
#guard problemOf (derivedAs "[]") == some "the trusted entry 'aws-json' is derived from no entry"
#guard problemOf (derivedAs "[\"cpython\", \"cpython\"]") ==
  some "the trusted entry 'aws-json' names 'cpython' twice in its derivedFrom"
#guard problemOf (derivedAs "[\"aws-json\"]") == some "the trusted entry 'aws-json' is derived from itself"
#guard problemOf (derivedAs "[\"cpython\", \"runtime-trees\"]") ==
  some "the trusted entry 'aws-json' is derived from 'runtime-trees', one of PyHard's own trusted entries"
#guard problemOf (derivedAs "[\"aws-nope\"]") ==
  some "the trusted entry 'aws-json' is derived from 'aws-nope', which the manifest doesn't list"
#guard problemOf (derivedAs "\"cpython\"") ==
  some "the field 'derivedFrom' of the trusted entry 'aws-json' is not an array of strings"

/-! ## The merged profile -/

/-- The module entry of the generated module. -/
def generated : ModuleEntry :=
  { module := "_pyhard_aws", defaultProperty := "no-exception-escapes",
    displayNames := [("call_dynamodb_ListTables", "dynamodb ListTables"),
                     ("_pyhard_read_dynamodb_ListTables_TableNames", "dynamodb ListTables answer")] }

def profile : Profile := rules.profile [generated]

#guard (mergeProfile rules [generated]).toOption == some profile
#guard (match mergeProfile rules [{ generated with defaultProperty := "read-only" }] with
    | .error e => some e | .ok _ => none) ==
  some "the default property 'read-only' of the module '_pyhard_aws' is not the escape property"
#guard (match mergeProfile rules [generated, generated] with | .error e => some e | .ok _ => none) ==
  some "the profile names the module '_pyhard_aws' twice"
-- The tag rule on the merged profile: an untagged clause of a model module, PySpec's own message
-- with a ":" included, gets the escape property; a model of the task gets its tags without a module
-- entry; the script's own text names no property.
#guard profile.clauseProperty (some .generated) "complete-listings: one whole page" == some "complete-listings"
#guard profile.clauseProperty (some .generated) "schema of return type of 'f': []" == some "no-exception-escapes"
#guard profile.clauseProperty (some .task) "RO: this operation writes" == some "RO"
#guard profile.clauseProperty (some .task) "read-only: this operation writes" == some "no-exception-escapes"
#guard profile.clauseProperty none "RO: x" == none

/-! ## Runs -/

/-- A site of the script, from line `l`, column `c` to line `el`, column `ec`. -/
def at_ (l c el ec : Nat) : Site := { module := "__main__", start := l * 1000 + c, stop := el * 1000 + ec }

/-- The position of a site of the script that `at_` made; a model module's sites have none. -/
def locate (s : Site) : Option Verify.Position :=
  if s.module == "__main__" then
    some { line := s.start / 1000, col := s.start % 1000, endLine := s.stop / 1000, endCol := s.stop % 1000 }
  else none

def admissionTrusted : List TrustedEntry :=
  [.fromStage "library-runs-no-program-code" "admission", .fromStage "faithful-models" "admission",
   .fromStage "library-finalizers" "admission", .fromStage "model-element-types" "admission"]

-- They are the ids of admission's trust kinds.
#guard admissionTrusted.map (·.id) == Admission.modelTrustKinds.map (·.1)

/-- The solver's settings. -/
def solver : Solver := { name := "z3", version := "4.12.6", timeoutSeconds := 5, incremental := false }

def ctx : Context :=
  { profile, filename := "task.py",
    sourceSha256 := "1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af",
    runtimeName := "pyhard-demo/1", runtimeSha256 := "manifest-sha256", pyhard := "build-sha256", solver,
    stageTrusted := admissionTrusted, locate }

/-- An obligation `id` of kind `k` at `s` with verdict `v`. -/
def ob (id : String) (k : Kind) (s : Site) (v : Verdict := .unknown) (property : Option String := none) :
    Obligation :=
  { id, kind := k, verdict := v, property, site := some s }

/-- `n` proved obligations of the script and its models, with labels `pre.0`, `pre.1`, ... -/
def provedObs (pre : String) (n : Nat) : Array Obligation :=
  (Array.range n).map fun i => { id := s!"{pre}.{i}", kind := .escape, verdict := .proved }

/-- `n` of PyHard's own checks, proved. -/
def ownObs (n : Nat) : Array Obligation :=
  (Array.range n).map fun i => { id := s!"fault.{i}", kind := .fault, verdict := .proved }

def passedChecks : Array ShapeCheck :=
  #[{ tag := "RO", result := .passed }, { tag := "complete-listings", result := .passed }]

/-- The demo's first draft: the twelve obligations that aren't proved, out of order (the may-raise
check at 19:8 before the gap at the same range), each with the verdict "unknown"; 16 proved
obligations of the script and 3 of PyHard's own checks. Every obligation here is set by hand. -/
def draftRun : RunResult :=
  { obligations := #[
      ob "key.2" .escape (at_ 29 41 29 56),
      ob "key.1" .escape (at_ 29 16 29 31),
      ob "call.1" .escape (at_ 27 12 28 47),
      ob "raise.1" .escape (at_ 23 60 23 77),
      ob "requires.0" .precondition (at_ 20 9 23 79) (property := "no-exception-escapes"),
      ob "write.0" .precondition (at_ 20 9 23 79) (property := "RO"),
      ob "call.0" .escape (at_ 20 9 23 79),
      ob "gap.1" .gap (at_ 19 8 19 56),
      ob "raise.0" .escape (at_ 19 8 19 37),
      ob "gap.0" .gap (at_ 19 8 19 37),
      ob "key.0" .escape (at_ 18 12 18 55),
      ob "read.0" .precondition (at_ 9 30 9 56) (property := "complete-listings")] ++
      provedObs "proved" 16 ++ ownObs 3,
    shapeChecks := passedChecks }

/-- The descriptions of the first draft's findings, by label: the rank of the check, the id's prefix
and the fields. -/
def draftDetails : List (String × Nat × String × List (String × Json)) := [
  ("read.0", 4, "complete-listings/table_names/dynamodb ListTables answer",
    [("check", "requires"), ("function", "dynamodb ListTables answer"),
     ("clause", "'LastEvaluatedTableName' not in page"),
     ("hint", Json.mkObj [("fact", "one-page"), ("outputToken", "LastEvaluatedTableName"),
       ("limitKey", "Limit"), ("limitMax", 100)])]),
  ("key.0", 3, "no-exception-escapes/streams/d[\"KinesisStreamingDestinationDescription\"]",
    [("check", "key-read"), ("key", "KinesisStreamingDestinationDescription"),
     ("hint", Json.mkObj [("fact", "not-declared"), ("operation", "dynamodb DescribeKinesisStreamingDestination"),
       ("declared", Json.arr #["TableName", "KinesisDataStreamDestinations"])])]),
  ("gap.0", 0, "gap/streams/dest.get(\"DestinationStatus\")", [("check", "gap")]),
  ("raise.0", 2, "no-exception-escapes/streams/dest.get(\"DestinationStatus\")", [("check", "may-raise")]),
  ("gap.1", 0, "gap/streams/dest.get(\"DestinationStatus\") == \"ENABLE_FAILED\"", [("check", "gap")]),
  ("call.0", 1, "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination",
    [("check", "call-may-raise"), ("operation", "dynamodb DisableKinesisStreamingDestination"),
     ("hint", Json.mkObj [("fact", "may-raise"), ("operation", "dynamodb DisableKinesisStreamingDestination"),
       ("raises", "Exception")])]),
  ("requires.0", 4, "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination",
    [("check", "requires"), ("operation", "dynamodb DisableKinesisStreamingDestination"),
     ("clause", "'StreamArn': Required[str]")]),
  ("write.0", 5, "read-only/streams/dynamodb DisableKinesisStreamingDestination",
    [("check", "write"), ("operation", "dynamodb DisableKinesisStreamingDestination"),
     ("hint", Json.mkObj [("fact", "access-level"), ("action", "dynamodb:DisableKinesisStreamingDestination"),
       ("level", "Write")])]),
  ("raise.1", 2, "no-exception-escapes/streams/dest[\"StreamArn\"]", [("check", "may-raise")]),
  ("call.1", 1, "no-exception-escapes/main/ec2 DescribeRegions",
    [("check", "call-may-raise"), ("operation", "ec2 DescribeRegions"),
     ("hint", Json.mkObj [("fact", "may-raise"), ("operation", "ec2 DescribeRegions"), ("raises", "Exception")])]),
  ("key.1", 3, "no-exception-escapes/main/r[\"RegionName\"]",
    [("check", "key-read"), ("key", "RegionName"),
     ("hint", Json.mkObj [("fact", "optional"), ("operation", "ec2 DescribeRegions"),
       ("member", "Regions[].RegionName")])]),
  ("key.2", 3, "no-exception-escapes/main/resp[\"Regions\"]",
    [("check", "key-read"), ("key", "Regions"),
     ("hint", Json.mkObj [("fact", "optional"), ("operation", "ec2 DescribeRegions"), ("member", "Regions")])])]

/-- The first draft's report context: the findings' descriptions by label. -/
def draftCtx : Context :=
  { ctx with
    describe := fun o => match draftDetails.find? (·.1 == o.id) with
      | some (_, rank, idPrefix, fields) => { rank, idPrefix, fields }
      | none => ctx.describe o }

/-- The demo's repair: every obligation proved. -/
def repairRun : RunResult :=
  { obligations := provedObs "proved" 26 ++ ownObs 3, shapeChecks := passedChecks }

def repairCtx : Context :=
  { ctx with sourceSha256 := "e2d57415791035c9203fe98273e0ad9e9d24f02c24cf5e5d7cd333c8c25f57a0" }

/-! ## Reports: the demo's first draft and repair -/

/-- The keys of the outermost object of the JSON text `s`, in the order of the text. -/
def topKeys (s : String) : List String := Id.run do
  let mut depth := 0
  let mut inStr := false
  let mut esc := false
  let mut cur := ""
  let mut last : Option String := none
  let mut keys : Array String := #[]
  for c in s.toList do
    if inStr then
      if esc then
        cur := cur.push c
        esc := false
      else if c == '\\' then esc := true
      else if c == '"' then
        inStr := false
        last := some cur
      else cur := cur.push c
    else if c == '"' then
      inStr := true
      cur := ""
    else
      if c == ':' && depth == 1 then
        if let some k := last then keys := keys.push k
      if c == '{' || c == '[' then depth := depth + 1
      else if c == '}' || c == ']' then depth := depth - 1
      last := none
  return keys.toList

/-- The report `j` for reading: each key of the outermost object with its value as one line of JSON,
in the order of the report's text, and each finding and each trusted entry on a line of its own. -/
def showReport (j : Json) : String :=
  let kvs := (j.getObj?.toOption.map (·.toList)).getD []
  "\n".intercalate (kvs.map fun (k, v) =>
    match (v : Json) with
    | .arr xs => if (k == "findings" || k == "trusted") && !xs.isEmpty then
        s!"{k}: [\n" ++ ",\n".intercalate (xs.toList.map fun x => "  " ++ x.compress) ++ "]"
      else s!"{k}: {v.compress}"
    | _ => s!"{k}: {v.compress}")

/--
info: approximations: []
claims: []
counts: {"pyhard":{"notProved":0,"proved":3},"script":{"cannotVerify":0,"failed":0,"gaps":2,"proved":16,"unknown":10}}
decision: "unproved"
findings: [
  {"check":"requires","clause":"'LastEvaluatedTableName' not in page","col":30,"endCol":56,"endLine":9,"function":"dynamodb ListTables answer","hint":{"fact":"one-page","limitKey":"Limit","limitMax":100,"outputToken":"LastEvaluatedTableName"},"id":"complete-listings/table_names/dynamodb ListTables answer/1","line":9,"property":"complete-listings","verdict":"unknown"},
  {"check":"key-read","col":12,"endCol":55,"endLine":18,"hint":{"declared":["TableName","KinesisDataStreamDestinations"],"fact":"not-declared","operation":"dynamodb DescribeKinesisStreamingDestination"},"id":"no-exception-escapes/streams/d[\"KinesisStreamingDestinationDescription\"]/1","key":"KinesisStreamingDestinationDescription","line":18,"property":"no-exception-escapes","verdict":"unknown"},
  {"check":"gap","col":8,"endCol":37,"endLine":19,"id":"gap/streams/dest.get(\"DestinationStatus\")/1","line":19,"property":null,"verdict":"unknown"},
  {"check":"may-raise","col":8,"endCol":37,"endLine":19,"id":"no-exception-escapes/streams/dest.get(\"DestinationStatus\")/1","line":19,"property":"no-exception-escapes","verdict":"unknown"},
  {"check":"gap","col":8,"endCol":56,"endLine":19,"id":"gap/streams/dest.get(\"DestinationStatus\") == \"ENABLE_FAILED\"/1","line":19,"property":null,"verdict":"unknown"},
  {"check":"call-may-raise","col":9,"endCol":79,"endLine":23,"hint":{"fact":"may-raise","operation":"dynamodb DisableKinesisStreamingDestination","raises":"Exception"},"id":"no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/1","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"no-exception-escapes","verdict":"unknown"},
  {"check":"requires","clause":"'StreamArn': Required[str]","col":9,"endCol":79,"endLine":23,"id":"no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/2","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"no-exception-escapes","verdict":"unknown"},
  {"check":"write","col":9,"endCol":79,"endLine":23,"hint":{"action":"dynamodb:DisableKinesisStreamingDestination","fact":"access-level","level":"Write"},"id":"read-only/streams/dynamodb DisableKinesisStreamingDestination/1","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"read-only","verdict":"unknown"},
  {"check":"may-raise","col":60,"endCol":77,"endLine":23,"id":"no-exception-escapes/streams/dest[\"StreamArn\"]/1","line":23,"property":"no-exception-escapes","verdict":"unknown"},
  {"check":"call-may-raise","col":12,"endCol":47,"endLine":28,"hint":{"fact":"may-raise","operation":"ec2 DescribeRegions","raises":"Exception"},"id":"no-exception-escapes/main/ec2 DescribeRegions/1","line":27,"operation":"ec2 DescribeRegions","property":"no-exception-escapes","verdict":"unknown"},
  {"check":"key-read","col":16,"endCol":31,"endLine":29,"hint":{"fact":"optional","member":"Regions[].RegionName","operation":"ec2 DescribeRegions"},"id":"no-exception-escapes/main/r[\"RegionName\"]/1","key":"RegionName","line":29,"property":"no-exception-escapes","verdict":"unknown"},
  {"check":"key-read","col":41,"endCol":56,"endLine":29,"hint":{"fact":"optional","member":"Regions","operation":"ec2 DescribeRegions"},"id":"no-exception-escapes/main/resp[\"Regions\"]/1","key":"Regions","line":29,"property":"no-exception-escapes","verdict":"unknown"}]
pyhard: "build-sha256"
reason: "cannot-verify"
refusals: []
runtime: {"name":"pyhard-demo/1","sha256":"manifest-sha256"}
schema: "pyhard-report/1"
solver: {"incremental":false,"name":"z3","timeoutSeconds":5,"version":"4.12.6"}
source: {"filename":"task.py","sha256":"1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"}
stage: null
stageDetail: null
trusted: []
uncheckedAdmissionRules: []
-/
#guard_msgs in
#eval IO.println (showReport (report draftCtx draftRun))
/--
info: approximations: []
claims: [{"holds":"every run","property":"no-exception-escapes"},{"holds":"every run","property":"read-only"},{"holds":"every run","property":"complete-listings"}]
counts: {"pyhard":{"notProved":0,"proved":3},"script":{"cannotVerify":0,"failed":0,"gaps":0,"proved":26,"unknown":0}}
decision: "proved"
findings: []
pyhard: "build-sha256"
reason: "proved"
refusals: []
runtime: {"name":"pyhard-demo/1","sha256":"manifest-sha256"}
schema: "pyhard-report/1"
solver: {"incremental":false,"name":"z3","timeoutSeconds":5,"version":"4.12.6"}
source: {"filename":"task.py","sha256":"e2d57415791035c9203fe98273e0ad9e9d24f02c24cf5e5d7cd333c8c25f57a0"}
stage: null
stageDetail: null
trusted: [
  {"id":"aws-answers","text":"AWS answers as the pinned models say."},
  {"id":"model-frames","text":"A call of a model function rebinds no name that an admitted script's code can name, and changes no object that existed before the call and that the script's code can read. Such names are every name of the script's own module and of the builtins, and the members that it reads as M.n through a module it imports. Such objects are every object that the script made or that an earlier call returned, every element, key and value inside these at any depth, and every object that such a name holds."},
  {"id":"aws-raises","text":"An AWS call raises only Exception subclasses."},
  {"id":"aws-fresh","text":"Every dict and list in an AWS answer is new."},
  {"id":"aws-json","text":"Every value in an AWS answer has an exact built-in type: dict, list, str, int, float, bool or None, because the runtime decodes each answer with json.loads, with no hooks."},
  {"id":"aws-reads","text":"Every operation that the access-level rule doesn't find read-only has a model that requires False. The rule finds an operation read-only only when the pinned Service Authorization Reference lists at least one action for it, every listed action is a List or Read action, the rule can read every field of those entries, and the pinned denylist names neither the operation nor its actions. An operation that lists at least one action, all of them List or Read actions, changes no resource or setting in the account (AWS may still log, meter and bill the call, and update IAM's last-accessed data, such as the calling role's RoleLastUsed), unless the pinned denylist names the operation or one of its actions."},
  {"id":"mediator-pages","text":"With its limit key at most the pinned maximum, a call_boto3 call returns one raw page."},
  {"id":"listing-reads","text":"Every dynamodb ListTables call passes params exactly {\"Limit\": n}, and its model requires that n is an int, not a bool, from 1 to 100. The script reads a ListTables answer's TableNames only through a requires that the answer has no LastEvaluatedTableName, and it changes no answer and no list read from one. An answer of a ListTables call whose Limit is an int from 1 to 100 lists every table of its Region when it has no LastEvaluatedTableName."},
  {"id":"runtime-pinned","text":"The runtime loads exactly its pinned files."},
  {"id":"task-code","text":"The code of demo_task does what its model says."},
  {"id":"run-env","text":"Nothing interrupts the run, and printing works."},
  {"id":"cpython","text":"CPython 3.12 runs the script."},
  {"id":"no-hooks","text":"No trace or profile hook is set."},
  {"id":"use-rules","text":"The use rules and the call rewrite are correct. The rewrite replaces every read of a ListTables answer's TableNames, and only those, and the use rules let a list read from an answer only be iterated."},
  {"id":"model-generator","text":"The generated models match the pinned data."},
  {"id":"main-start","text":"The script runs once, in a new CPython 3.12 process, as the module __main__: compiled once from exactly the verified bytes, without the launcher's future flags and without -O, and run in a new namespace that holds only __name__, __builtins__ and call_boto3. For a script that admission admits, this start behaves as the import of a program module named __main__: the two differ only in the module dunders, sys.modules[\"__main__\"], the file name \"<script>\" and when demo_task's module code runs, and admission rejects every read of a module dunder, of sys and of frames, while demo_task's module code has no effect that the script can see."},
  {"id":"runtime-trees","text":"The runtime's command writes two Ion files for the script. One holds the admitted tree, which admission checks. The admitted tree is the parse of exactly the script's bytes by the CPython 3.12 version that runs the script, with every node, field, constant and range, changed only by the runtime's call rewrite. The call rewrite replaces code of the script with calls of the generated modules' functions, and adds imports of these functions. The other file holds the verified tree, which the translator reads. The verified tree is the admitted tree after the runtime's read rewrite, which replaces some reads of the admitted tree with calls of the generated modules' functions. When each import of a generated module only binds the names that it imports, and each call of one of the module's functions runs the code that the call stands for (see \"runtime-models\"), the admitted tree and the verified tree each run as the script's bytes run."},
  {"id":"runtime-models","text":"Every model that the run loads, from the runtime's task models and from the modules that the runtime's command generates, is right about the code that the model stands for when the script runs. A task model stands for the module of the same name that the script imports, and each function of the model stands for that module's function of the same name. A generated module stands only for code that the call rewrite and the read rewrite replaced. Each call of one of the generated module's functions in the two trees stands for the code that these rewrites replaced with that call, apart from the evaluation of the call's own arguments. That code is code of the script or a read of the admitted tree. In this list of trusted entries, a model's library is the code that the model stands for, an import of a generated module only binds the names that it imports, and a call of a model function is a run of the code that the call stands for. Being right means two things. First, each import of a task model's module raises nothing, and it changes nothing that the script's code can name or read, other than the names that the import binds. Second, take a call of a model function whose arguments bind to the function's parameters, have their declared types, and meet the function's asserts and @requires decorators. If the code of such a call returns, the returned value has the function's declared return type and meets the function's @admit decorators. If that code raises, the exception meets the function's @admit_raise decorators. Each declared type, assert and decorator here means what PySpec reads it to mean."},
  {"from":"admission","id":"library-runs-no-program-code"},
  {"from":"admission","id":"faithful-models"},
  {"from":"admission","id":"library-finalizers"},
  {"from":"admission","id":"model-element-types"}]
uncheckedAdmissionRules: []
-/
#guard_msgs in
#eval IO.println (showReport (report repairCtx repairRun))
-- `showReport` shows the keys in the order of the report's text, which is the text of `report`.
#guard [(draftCtx, draftRun), (repairCtx, repairRun)].all fun (c, r) =>
  reportText c r == (report c r).compress &&
  topKeys (reportText c r) == ((report c r).getObj?.toOption.map (·.toList.map (·.1))).getD []

/-! ## Reports of the other decisions -/

def refusedRun : RunResult :=
  { refusals := #[
      { stage := "use-rules", rule := some "listing-use", message := "page.pop changes a ListTables answer",
        site := some (at_ 21 9 21 50) },
      { stage := "translate", message := "this construct isn't supported" }] }
def missingRun : RunResult :=
  { draftRun with obligations := #[], incomplete := some { stage := "inline", why := .missing } }

/--
info: {"approximations":[],"claims":[],"counts":{"pyhard":{"notProved":0,"proved":0},"script":{"cannotVerify":0,"failed":0,"gaps":0,"proved":0,"unknown":0}},"decision":"refused","findings":[],"pyhard":"build-sha256","reason":"refused","refusals":[{"col":9,"endCol":50,"endLine":21,"line":21,"message":"page.pop changes a ListTables answer","rule":"listing-use","stage":"use-rules"},{"col":null,"endCol":null,"endLine":null,"line":null,"message":"this construct isn't supported","rule":null,"stage":"translate"}],"runtime":{"name":"pyhard-demo/1","sha256":"manifest-sha256"},"schema":"pyhard-report/1","solver":{"incremental":false,"name":"z3","timeoutSeconds":5,"version":"4.12.6"},"source":{"filename":"task.py","sha256":"1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"},"stage":null,"stageDetail":null,"trusted":[],"uncheckedAdmissionRules":[]}
-/
#guard_msgs in
#eval IO.println (reportText ctx refusedRun)
/--
info: {"approximations":[],"claims":[],"counts":{"pyhard":{"notProved":0,"proved":0},"script":{"cannotVerify":0,"failed":0,"gaps":0,"proved":0,"unknown":0}},"decision":"no-verdict","findings":[],"pyhard":"build-sha256","reason":"stage-missing","refusals":[],"runtime":{"name":"pyhard-demo/1","sha256":"manifest-sha256"},"schema":"pyhard-report/1","solver":{"incremental":false,"name":"z3","timeoutSeconds":5,"version":"4.12.6"},"source":{"filename":"task.py","sha256":"1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"},"stage":"inline","stageDetail":null,"trusted":[],"uncheckedAdmissionRules":[]}
-/
#guard_msgs in
#eval IO.println (reportText ctx missingRun)

-- A stage that stopped because a tool refused its input gives the tool's own text, unchanged.
def pyspecStop : Incomplete :=
  { stage := "pyspec", why := .internal "PySpec can't read the model of '_pyhard_aws'"
    detail := some "Translation errors:\n_pyhard_aws.py:8:2-13: Unknown identifier admit_raise." }
def pyspecRun : RunResult := { incomplete := some pyspecStop }
/--
info: {"approximations":[],"claims":[],"counts":{"pyhard":{"notProved":0,"proved":0},"script":{"cannotVerify":0,"failed":0,"gaps":0,"proved":0,"unknown":0}},"decision":"no-verdict","findings":[],"pyhard":"build-sha256","reason":"internal","refusals":[],"runtime":{"name":"pyhard-demo/1","sha256":"manifest-sha256"},"schema":"pyhard-report/1","solver":{"incremental":false,"name":"z3","timeoutSeconds":5,"version":"4.12.6"},"source":{"filename":"task.py","sha256":"1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"},"stage":"pyspec","stageDetail":"Translation errors:\n_pyhard_aws.py:8:2-13: Unknown identifier admit_raise.","trusted":[],"uncheckedAdmissionRules":[]}
-/
#guard_msgs in
#eval IO.println (reportText ctx pyspecRun)

/-! ## Each reason code -/

/-- A rule that admission left unchecked in the module `__main__`. -/
def nanKey : UncoveredRule := { module := "__main__", rule := "nan-key" }

def reasonRuns : List RunResult := [
  repairRun,
  refusedRun,
  draftRun,
  { repairRun with approximations := #[{ description := "a havoc of a call's result", site := at_ 7 3 7 20 }] },
  { repairRun with uncoveredRules := #[nanKey] },
  missingRun,
  { repairRun with incomplete := some { stage := "ref-to-reg", why := .failed "boom" } },
  { repairRun with incomplete := some { stage := "verifier", why := .budget } },
  { repairRun with shapeChecks := #[{ tag := "complete-listings", result := .failed .generated "no form" }] },
  { repairRun with shapeChecks := #[{ tag := "RO", result := .failed .task "not a requires" }] },
  { repairRun with obligations := #[] },
  pyspecRun]

/--
info: "proved" "proved" null
"refused" "refused" null
"unproved" "cannot-verify" null
"unproved" "approximation" null
"unproved" "unchecked-admission-rule" null
"no-verdict" "stage-missing" "inline"
"no-verdict" "stage-failed" "ref-to-reg"
"no-verdict" "budget" "verifier"
"no-verdict" "internal" "runtime"
"no-verdict" "runtime-invalid" "runtime"
"no-verdict" "no-obligation" null
"no-verdict" "internal" "pyspec"
-/
#guard_msgs in
#eval for r in reasonRuns do
  let j := report repairCtx r
  IO.println s!"{(j.getObjValD "decision").compress} {(j.getObjValD "reason").compress} {(j.getObjValD "stage").compress}"
-- Only the run whose stage gave a detail has one.
#guard reasonRuns.all fun r =>
  ((report repairCtx r).getObjValD "stageDetail" == Json.null) == (r.incomplete.bind (·.detail)).isNone

-- A profile that `Profile.problem` refuses gives no verdict, reason "runtime-invalid", at the stage
-- "profile", and claims nothing, even for a run that is proved.
#guard (let j := report { repairCtx with profile := { repairCtx.profile with trusted := [] } } repairRun
  [j.getObjValD "decision", j.getObjValD "reason", j.getObjValD "stage", j.getObjValD "claims",
    j.getObjValD "trusted"]) ==
  [Json.str "no-verdict", Json.str "runtime-invalid", Json.str "profile", Json.arr #[], Json.arr #[]]

-- No report but a proved one claims anything or lists a trusted entry.
#guard reasonRuns.all fun r =>
  let j := report repairCtx r
  j.getObjValD "decision" == "proved" ||
    (j.getObjValD "claims" == Json.arr #[] && j.getObjValD "trusted" == Json.arr #[])

/-! ## Findings, counts and causes -/

/-- The findings of report `j`, each as the values of the keys `ks`. -/
def findingsOf (j : Json) (ks : List String) : Array (List Json) :=
  ((j.getObjValD "findings").getArr?.toOption.getD #[]).map fun f => ks.map f.getObjValD

-- Without a description of the findings, they come by range, then by kind, then by label, each id
-- the label numbered among equal ones: at 19:8-19:37 the gap comes before the may-raise check, and
-- at the Disable call the escape comes before the two requires, by their labels.
def draftOrder : List Json :=
  ["read.0", "key.0", "gap.0", "raise.0", "gap.1", "call.0", "requires.0", "write.0", "raise.1", "call.1",
   "key.1", "key.2"].map (Json.str s!"{·}/1")
#guard (findingsOf (report ctx draftRun) ["id"]).toList.map (·.head!) == draftOrder
-- With the run's order reversed, the order is the same.
#guard (findingsOf (report ctx { draftRun with obligations := draftRun.obligations.reverse }) ["id"]).toList.map (·.head!) ==
  draftOrder
-- So is the first draft's report with the findings described, whatever the run's order.
#guard reportText draftCtx { draftRun with obligations := draftRun.obligations.reverse } == reportText draftCtx draftRun

-- A run with several causes lists each one, in its own field; the reason is the first that applies.
def manyCauses : RunResult :=
  { draftRun with approximations := #[{ description := "a havoc of a call's result", site := at_ 7 3 7 20 }],
                  uncoveredRules := #[nanKey] }
#guard (report ctx manyCauses).getObjValD "reason" == "cannot-verify"
#guard ((report ctx manyCauses).getObjValD "findings").getArr?.toOption.map (·.size) == some 12
#guard (report ctx manyCauses).getObjValD "approximations" == Json.arr #[Json.mkObj [
  ("description", "a havoc of a call's result"), ("line", 7), ("col", 3), ("endLine", 7), ("endCol", 20)]]
-- An unchecked admission rule names its module and its rule.
#guard (report ctx manyCauses).getObjValD "uncheckedAdmissionRules" ==
  Json.arr #[Json.mkObj [("module", "__main__"), ("rule", "nan-key"), ("reason", "unchecked-admission-rule")]]
#guard (report ctx { repairRun with uncoveredRules := #[nanKey, { module := "helpers", rule := "starred-source" }] }).getObjValD
    "uncheckedAdmissionRules" ==
  Json.arr #[Json.mkObj [("module", "__main__"), ("rule", "nan-key"), ("reason", "unchecked-admission-rule")],
             Json.mkObj [("module", "helpers"), ("rule", "starred-source"), ("reason", "unchecked-admission-rule")]]

-- A gap counts as a gap whatever its verdict; an unknown verdict counts as unknown; PyHard's own
-- check counts apart, and its finding is listed too. A finding without a position comes last, and
-- a tag that isn't the manifest's gives no property.
def countsRun : RunResult :=
  { repairRun with obligations := #[
      { id := "model.0", kind := .postcondition, verdict := .cannotVerify,
        property := some "F3a", site := some { module := "_pyhard_aws", start := 10, stop := 20 } },
      { id := "gap.0", kind := .gap, verdict := .unknown, site := at_ 12 5 12 9 },
      { id := "gap.1", kind := .gap, verdict := .proved, site := at_ 13 5 13 9 },
      ob "escape.0" .escape (at_ 2 1 2 4),
      { id := "fault.0", kind := .fault, verdict := .cannotVerify, site := at_ 3 1 3 9 }] }
#guard (report ctx countsRun).getObjValD "counts" == Json.mkObj [
  ("script", Json.mkObj [("proved", 0), ("cannotVerify", 1), ("unknown", 1), ("failed", 0), ("gaps", 2)]),
  ("pyhard", Json.mkObj [("proved", 0), ("notProved", 1)])]
#guard findingsOf (report ctx countsRun) ["id", "property", "line", "verdict"] == #[
  [Json.str "escape.0/1", Json.str "no-exception-escapes", (2 : Json), Json.str "unknown"],
  [Json.str "fault.0/1", Json.null, (3 : Json), Json.str "cannot-verify"],
  [Json.str "gap.0/1", Json.null, (12 : Json), Json.str "unknown"],
  [Json.str "model.0/1", Json.null, Json.null, Json.str "cannot-verify"]]
-- Two findings without a position keep the order of their kinds.
#guard findingsOf (report ctx { repairRun with obligations := #[
    { id := "f", kind := .fault, verdict := .unknown }, { id := "g", kind := .gap, verdict := .unknown }] }) ["id"] ==
  #[[Json.str "g/1"], [Json.str "f/1"]]

-- A property's report id differs from its tag: the claim and the finding name the id "read-only",
-- and only the clause check of the tag "RO" backs the claim.
#guard findingsOf (report ctx draftRun) ["id", "property"] |>.any (· == [Json.str "write.0/1", Json.str "read-only"])
#guard (report repairCtx { repairRun with
    shapeChecks := #[{ tag := "read-only", result := .passed }, { tag := "complete-listings", result := .passed }] }).getObjValD "claims" ==
  Json.arr #[Json.mkObj [("property", "no-exception-escapes"), ("holds", "every run")],
             Json.mkObj [("property", "complete-listings"), ("holds", "every run")]]

-- What a finding's description adds goes beside its own fields, and never replaces them.
def overrideCtx : Context :=
  { ctx with describe := fun o => { rank := 0, idPrefix := o.id, fields := [("id", "x"),
      ("verdict", "proved"), ("property", "read-only"), ("line", 1), ("clause", "True"), ("check", "requires")] } }
#guard (((report overrideCtx draftRun).getObjValD "findings").getArrVal? 0).toOption == some (Json.mkObj [
  ("id", "read.0/1"), ("verdict", "unknown"), ("property", "complete-listings"), ("line", 9),
  ("col", 30), ("endLine", 9), ("endCol", 56), ("clause", "True"), ("check", "requires")])

/-! ## The trusted entries -/

/-- The ids of a report's trusted entries. -/
def trustedIds (j : Json) : List Json :=
  ((j.getObjValD "trusted").getArr?.toOption.getD #[]).toList.map (·.getObjValD "id")

-- A proved run lists the runtime's entries in the manifest's order, then PyHard's own, then
-- admission's trust kinds.
#guard trustedIds (report repairCtx repairRun) == ([
  "aws-answers", "model-frames", "aws-raises", "aws-fresh", "aws-json", "aws-reads", "mediator-pages",
  "listing-reads", "runtime-pinned", "task-code", "run-env", "cpython", "no-hooks", "use-rules",
  "model-generator", "main-start",
  "runtime-trees", "runtime-models",
  "library-runs-no-program-code", "faithful-models", "library-finalizers", "model-element-types"].map Json.str)
/-- `repairCtx` that says that aws-json is derived from aws-answers and cpython. -/
def derivedCtx : Context :=
  { repairCtx with derivedFrom := [("aws-json", ["aws-answers", "cpython"])] }

-- The report prints the entries that aws-json is derived from, with it.
#guard (((report derivedCtx repairRun).getObjValD "trusted").getArr?.toOption.bind
    (·.find? (·.getObjValD "id" == Json.str "aws-json"))).map (·.compress) ==
  some ("{\"derivedFrom\":[\"aws-answers\",\"cpython\"],\"id\":\"aws-json\",\"text\":\"Every value in an AWS " ++
    "answer has an exact built-in type: dict, list, str, int, float, bool or None, because the runtime " ++
    "decodes each answer with json.loads, with no hooks.\"}")
-- Nothing else reads it: the decision, the reason, the stage, the claims and the trusted entries'
-- ids are the same with and without it, on these runs.
#guard (repairRun :: reasonRuns).all fun r =>
  ["decision", "reason", "stage", "claims"].all (fun k =>
    (report derivedCtx r).getObjValD k == (report repairCtx r).getObjValD k) &&
  trustedIds (report derivedCtx r) == trustedIds (report repairCtx r)
-- PyHard's own entries: their ids, their order and their fixed texts.
#guard pyhardTrusted == [
  .text "runtime-trees"
    "The runtime's command writes two Ion files for the script. One holds the admitted tree, which admission checks. The admitted tree is the parse of exactly the script's bytes by the CPython 3.12 version that runs the script, with every node, field, constant and range, changed only by the runtime's call rewrite. The call rewrite replaces code of the script with calls of the generated modules' functions, and adds imports of these functions. The other file holds the verified tree, which the translator reads. The verified tree is the admitted tree after the runtime's read rewrite, which replaces some reads of the admitted tree with calls of the generated modules' functions. When each import of a generated module only binds the names that it imports, and each call of one of the module's functions runs the code that the call stands for (see \"runtime-models\"), the admitted tree and the verified tree each run as the script's bytes run.",
  .text "runtime-models"
    "Every model that the run loads, from the runtime's task models and from the modules that the runtime's command generates, is right about the code that the model stands for when the script runs. A task model stands for the module of the same name that the script imports, and each function of the model stands for that module's function of the same name. A generated module stands only for code that the call rewrite and the read rewrite replaced. Each call of one of the generated module's functions in the two trees stands for the code that these rewrites replaced with that call, apart from the evaluation of the call's own arguments. That code is code of the script or a read of the admitted tree. In this list of trusted entries, a model's library is the code that the model stands for, an import of a generated module only binds the names that it imports, and a call of a model function is a run of the code that the call stands for. Being right means two things. First, each import of a task model's module raises nothing, and it changes nothing that the script's code can name or read, other than the names that the import binds. Second, take a call of a model function whose arguments bind to the function's parameters, have their declared types, and meet the function's asserts and @requires decorators. If the code of such a call returns, the returned value has the function's declared return type and meets the function's @admit decorators. If that code raises, the exception meets the function's @admit_raise decorators. Each declared type, assert and decorator here means what PySpec reads it to mean."]
-- PyHard lists no entry about its own stages, Strata's verifier, the solver, the host or the
-- environment.
#guard ["ion-reader", "admission", "cleared-rules", "pyspec", "translator", "ref-to-reg",
  "dyn-inline-helpers", "comprehension-effects", "lowering", "module-body", "no-stuck-runs",
  "verifier", "z3-sat", "host", "environment", "call-resolution", "canonicalize",
  "inlining"].all fun i => !pyhardTrustedIds.contains i

/-! ## The text: key order, round trip, and the fields that a caller reads -/

#guard topKeys "{\"b\":{\"a\":1},\"c\":\"x:y\",\"a\":[\"d\"]}" == ["b", "c", "a"]
def reportKeys : List String :=
  ["approximations", "claims", "counts", "decision", "findings", "pyhard", "reason", "refusals",
   "runtime", "schema", "solver", "source", "stage", "stageDetail", "trusted", "uncheckedAdmissionRules"]
#guard reportKeys.mergeSort (fun a b => decide (a ≤ b)) == reportKeys
#guard reasonRuns.all fun r => topKeys (reportText repairCtx r) == reportKeys
-- Every report reads back as JSON that prints as the same text.
#guard (reasonRuns ++ [manyCauses, countsRun]).all fun r =>
  [ctx, draftCtx].all fun c => ((Json.parse (reportText c r)).map (·.compress)).toOption == some (reportText c r)

/-- The fields that a caller reads before it runs the script, from the report's text: decision, claims, source.sha256,
runtime.name and runtime.sha256. -/
def gate (c : Context) (r : RunResult) : Option (List Json) := do
  let j ← (Json.parse (reportText c r)).toOption
  pure [j.getObjValD "decision", j.getObjValD "claims", (j.getObjValD "source").getObjValD "sha256",
    (j.getObjValD "runtime").getObjValD "name", (j.getObjValD "runtime").getObjValD "sha256"]

#guard gate repairCtx repairRun == some [Json.str "proved",
  Json.arr #[Json.mkObj [("property", "no-exception-escapes"), ("holds", "every run")],
             Json.mkObj [("property", "read-only"), ("holds", "every run")],
             Json.mkObj [("property", "complete-listings"), ("holds", "every run")]],
  "e2d57415791035c9203fe98273e0ad9e9d24f02c24cf5e5d7cd333c8c25f57a0", "pyhard-demo/1", "manifest-sha256"]
#guard gate draftCtx draftRun ==
  some [Json.str "unproved", Json.arr #[], Json.str "1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af",
    Json.str "pyhard-demo/1", Json.str "manifest-sha256"]

/-! ## The decision and the claims don't depend on what is only for the reader -/

-- The findings' descriptions, the positions and the split of the counts are only for the reader:
-- with all of them changed, every report has the same decision, reason, stage, stage detail, claims
-- and trusted entries.
def readerCtx : Context :=
  { repairCtx with
    locate := fun _ => none, ownCheck := fun _ => true,
    describe := fun _ => { rank := 0, idPrefix := "x", fields := [("hint", "h")] } }
#guard (reasonRuns ++ [manyCauses, countsRun]).all fun r =>
  ["decision", "reason", "stage", "stageDetail", "claims", "trusted"].all fun k =>
    (report readerCtx r).getObjValD k == (report repairCtx r).getObjValD k

end StrataPython.Dyn.VerifyReportTest
