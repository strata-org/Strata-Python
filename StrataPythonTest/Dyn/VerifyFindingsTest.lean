/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Findings
meta import StrataPython.Dyn.Verify.Findings
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # A report's findings: their checks, ids and hints

The check of each kind of provenance, and of an obligation without one or with one of another kind;
"write" only for a `deny` property whose check name is "write". The order and the ids: the tie rule
at the demo's Disable call (call-may-raise /1, then requires /2), the count of equal prefixes at
different ranges, the order of equal ranges and checks by the clause's position, then by label, and
the same ids and the same report from the run in another order. The enclosing function, on a tree
of the script's defs: a def, the module's body, the innermost of nested defs, a range across two
defs; and the sweep agrees with a scan of every interval on nested, adjacent and shared-end
intervals. The fields: the operation or the function, the key, the clause's text in its model, and
each hint: may-raise, one-page (only for the listing property's clause of a read function),
access-level (none for a denied operation), and the key-read hints of the models' TypedDicts
(optional with the member path, not-declared with the declared keys in the model's order, none for a
required key). A gap has no property and counts only as a gap. The decision, the claims and the
counts are the same with the provenance and the hints empty and full, on a proved run, unproved runs
and runs without a verdict. Two obligations with one label get the label's provenance and the
enclosing def of the last of them. `StrataPythonTestExtra/VerifyFindingsTest.lean` checks the demo's first draft end to end, on a tree
that CPython parses and models that PySpec reads. -/

namespace StrataPython.Dyn.VerifyFindingsTest

open Lean Strata.Dyn.Verify StrataPython.Dyn.Verify StrataPython.Dyn.Verify.Findings
open StrataPython.Specs (SpecType)
open StrataPython (PythonIdent)
open StrataDDM (SourceRange)
open Strata.Dyn.ScaleTiming (scalesLinearly fourfold)

/-! ## The profile, the entries and the script -/

def escapes : Property := { tag := "no-exception-escapes", id := "no-exception-escapes", shape := .escape }
def readOnly : Property := { tag := "RO", id := "read-only", shape := .deny "aws-reads" (some "write") }
/-- A `deny` property whose check name isn't "write", and one without a check name. -/
def denyChange : Property := { tag := "DC", id := "deny-change", shape := .deny "aws-reads" (some "change") }
def denyPlain : Property := { tag := "DP", id := "deny-plain", shape := .deny "aws-reads" none }
def listings : Property :=
  { tag := "complete-listings", id := "complete-listings", shape := .requires "listing-reads" "def f(page):\n    pass\n" }

def generated : ModuleEntry :=
  { module := "_pyhard_aws", defaultProperty := "no-exception-escapes",
    displayNames := [("_pyhard_call_ec2_DescribeRegions", "ec2 DescribeRegions"),
      ("_pyhard_call_dynamodb_DisableKinesisStreamingDestination", "dynamodb DisableKinesisStreamingDestination"),
      ("_pyhard_call_dynamodb_DeleteTable", "dynamodb DeleteTable"),
      ("_pyhard_read_dynamodb_ListTables_TableNames", "dynamodb ListTables answer")] }

def profile : Profile :=
  { properties := [escapes, readOnly, denyChange, denyPlain, listings], modules := [generated],
    trusted := [.text "aws-reads" "Denied operations change nothing.", .text "listing-reads" "One page."] }

def entries : Entries :=
  { module := "_pyhard_aws", defaultProperty := "no-exception-escapes", displayNames := generated.displayNames,
    operations := [("_pyhard_call_ec2_DescribeRegions", .readOnly "Exception"),
      ("_pyhard_call_dynamodb_DisableKinesisStreamingDestination",
        .write "dynamodb:DisableKinesisStreamingDestination" "Write" "Exception"),
      ("_pyhard_call_dynamodb_DeleteTable", .denied "the denylist names it" "Exception"),
      ("_pyhard_read_dynamodb_ListTables_TableNames", .onePage "LastEvaluatedTableName" "Limit" 100)] }

/-- The demo's first draft. -/
def script : String :=
  "from demo_task import report\n\ndef table_names(region):\n    try:\n" ++
  "        page = call_boto3(service_name=\"dynamodb\", operation_name=\"ListTables\",\n" ++
  "                          region_name=region, params={\"Limit\": 10})\n" ++
  "    except Exception:\n        return []\n" ++
  "    return [name for name in page.get(\"TableNames\", [])]\n\n" ++
  "def streams(region, name):\n    try:\n        d = call_boto3(service_name=\"dynamodb\",\n" ++
  "                       operation_name=\"DescribeKinesisStreamingDestination\",\n" ++
  "                       region_name=region, params={\"TableName\": name})\n" ++
  "    except Exception:\n        return False\n" ++
  "    dest = d[\"KinesisStreamingDestinationDescription\"]\n" ++
  "    if dest.get(\"DestinationStatus\") == \"ENABLE_FAILED\":\n" ++
  "        call_boto3(service_name=\"dynamodb\",\n" ++
  "                   operation_name=\"DisableKinesisStreamingDestination\",\n" ++
  "                   region_name=region,\n" ++
  "                   params={\"TableName\": name, \"StreamArn\": dest[\"StreamArn\"]})\n" ++
  "    return dest.get(\"StreamArn\") is not None\n\n" ++
  "def main():\n    resp = call_boto3(service_name=\"ec2\", operation_name=\"DescribeRegions\",\n" ++
  "                      region_name=\"us-east-1\")\n" ++
  "    regions = [r[\"RegionName\"] for r in resp[\"Regions\"]]\n" ++
  "    listings = [(region, table_names(region)) for region in regions]\n" ++
  "    read_tables = {region + \"/\" + name: True\n" ++
  "                   for region, names in listings for name in names}\n" ++
  "    failed = {}\n" ++
  "    streaming = {region + \"/\" + name: True\n" ++
  "                 for region, names in listings for name in names\n" ++
  "                 if streams(region, name)}\n" ++
  "    report(read_tables, failed, streaming)\n\nmain()\n"

def src : Source := Source.ofText script

-- It is the demo's script, byte for byte.
#guard src.sha256 == "1a63ed2ee68c6c55dfbcc2d10b3642cbab09aa1e9dba9dfbbaabad43fc02d8af"

/-- The site of the script from line `l`, column `c` to line `el`, column `ec`, 1-based. -/
def at_ (l c el ec : Nat) : Site := scriptSite ((src.offsetOf l c).getD 0) ((src.offsetOf el ec).getD 0)

/-- A text of the generated module that holds the clauses' texts. -/
def model : String :=
  "_pyhard_shape_X = TypedDict('_pyhard_shape_X', {\n    'StreamArn': Required[str],\n})\n" ++
  "def _pyhard_read_dynamodb_ListTables_TableNames(page: X) -> List[str]:\n" ++
  "    assert 'LastEvaluatedTableName' not in page, \"complete-listings: one page\"\n"

/-- The site of the first occurrence of `part` in `model`. -/
def inModel (part : String) : Site :=
  let start := ((model.splitOn part).headD "").utf8ByteSize
  { module := "_pyhard_aws", start, stop := start + part.utf8ByteSize }

def aws (f : String) : Callee := { module := "_pyhard_aws", function := f }
def disable : Callee := aws "_pyhard_call_dynamodb_DisableKinesisStreamingDestination"
def regions : Callee := aws "_pyhard_call_ec2_DescribeRegions"
def readTableNames : Callee := aws "_pyhard_read_dynamodb_ListTables_TableNames"

/-- An obligation `id` of kind `k` at `s` that can't be verified. -/
def ob (id : String) (k : Kind) (s : Site) (property : Option String := none) : Obligation :=
  { id, kind := k, verdict := .cannotVerify, property, site := some s }

/-! ## The checks -/

/-- The check of an obligation of kind `k` with the property `t` and the provenance `p`. -/
def checkFor (k : Kind) (p : Option Provenance) (t : Option String := none) : Check :=
  checkOf profile { id := "x", kind := k, verdict := .unknown, property := t } p

-- Each kind of provenance gives its check.
#guard checkFor .escape (some (.callRaise disable)) == .callMayRaise
#guard checkFor .escape (some .raise) == .mayRaise
#guard checkFor .escape (some (.keyRead "K")) == .keyRead
#guard checkFor .precondition (some (.requires disable { position := 0 })) "no-exception-escapes" == .requires
#guard checkFor .postcondition (some (.ensures disable { position := 0 })) == .ensures
#guard checkFor .fault (some .fault) == .fault
#guard checkFor .gap (some .gap) == .gap
-- Without a provenance, the kind gives the check.
#guard [Kind.gap, .escape, .precondition, .postcondition, .fault].map (checkFor · none) ==
  [.gap, .mayRaise, .requires, .ensures, .fault]
-- "write" only for a `deny` property whose check name is "write"; other `deny` properties, the
-- other shapes and an unknown tag give "requires".
#guard checkFor .precondition (some (.requires disable { position := 0 })) "RO" == .write
#guard ["DC", "DP", "complete-listings", "no-exception-escapes", "unknown"].all fun t =>
  checkFor .precondition (some (.requires disable { position := 0 })) t == .requires
-- A provenance of another kind than the obligation's is ignored: a key read's provenance on a gap
-- or a requires, a gap's on an escape goal.
#guard checkFor .gap (some (.keyRead "K")) == .gap
#guard provenanceOf (({} : Provenances).insert "x" (.keyRead "K")) { id := "x", kind := .precondition, verdict := .unknown } == none
#guard checkFor .escape (some .gap) == .mayRaise
-- The order of the checks, and their names.
#guard [Check.gap, .callMayRaise, .mayRaise, .keyRead, .requires, .write, .ensures, .fault].map (·.rank) ==
  List.range 8
#guard [Check.gap, .callMayRaise, .mayRaise, .keyRead, .requires, .write, .ensures, .fault].map (·.text) ==
  ["gap", "call-may-raise", "may-raise", "key-read", "requires", "write", "ensures", "fault"]

/-! ## The order and the ids -/

def solver : Solver := { name := "z3", version := "4.12.6", timeoutSeconds := 5, incremental := false }

/-- A report context whose findings `d` describes. -/
def ctxWith (d : Obligation → FindingDesc) : Context :=
  { profile, filename := "task.py", sourceSha256 := some src.sha256, runtimeName := "pyhard-demo/1",
    runtimeSha256 := "manifest-sha256", pyhard := "build-sha256", solver,
    locate := fun s => src.locate scriptModule s, describe := d }

/-- The byte offset of the first occurrence of `part` in the script. -/
def offsetIn (part : String) : Nat := ((script.splitOn part).headD "").utf8ByteSize

/-- A def named `name` from its `def` to the start of `next`, with no parameters and no body: the
enclosing functions read only the defs' names and ranges. -/
def defAt (name next : String) : StrataPython.stmt SourceRange :=
  let r : SourceRange := ⟨⟨offsetIn s!"def {name}("⟩, ⟨offsetIn next⟩⟩
  .FunctionDef r ⟨.none, name⟩
    (.mk_arguments .none ⟨.none, #[]⟩ ⟨.none, #[]⟩ ⟨.none, none⟩ ⟨.none, #[]⟩ ⟨.none, #[]⟩ ⟨.none, none⟩ ⟨.none, #[]⟩)
    ⟨.none, #[]⟩ ⟨.none, #[]⟩ ⟨.none, none⟩ ⟨.none, none⟩ ⟨.none, #[]⟩

/-- The tree of the script's three defs, by their ranges. -/
def defs : Findings.TreeInputs :=
  { tree := #[defAt "table_names" "\n\ndef streams", defAt "streams" "\n\ndef main", defAt "main" "\n\nmain()"],
    records := #[], models := { module := "_pyhard_aws", typeDefs := {}, returns := {}, readKeys := {} } }

/-- The model modules' bytes. -/
def modelBytes : Std.HashMap String ByteArray := Std.HashMap.ofList [("_pyhard_aws", model.toUTF8)]

/-- The inputs of the findings of run `r` with the provenance `p`, on the tree of the defs. -/
def inputsFor (p : Provenances) (r : RunResult) : Inputs :=
  Inputs.make profile entries p src.bytes modelBytes defs r.obligations

/-- The report of run `r` with the provenance `p`. -/
def reportOf (p : Provenances) (r : RunResult) : Json := report (ctxWith (inputsFor p r).describe) r

/-- The findings of run `r` with the provenance `p`, each as the values of the keys `ks`. -/
def findingsOf (p : Provenances) (r : RunResult) (ks : List String) : List (List Json) :=
  (((reportOf p r).getObjValD "findings").getArr?.toOption.getD #[]).toList.map fun f => ks.map f.getObjValD

/-- The ids of the findings of run `r` with the provenance `p`. -/
def idsOf (p : Provenances) (r : RunResult) : List Json := (findingsOf p r ["id"]).map (·.headD .null)

/-- The provenance of the obligations at the first draft's Disable call. -/
def disableProvenance : Provenances := Std.HashMap.ofList [
  ("call.0", .callRaise disable), ("requires.0", .requires disable { position := 3, site := inModel "'StreamArn': Required[str]" }),
  ("write.0", .requires disable { position := 0 })]

/-- The three obligations at the first draft's Disable call, out of order. -/
def disableRun : RunResult :=
  { obligations := #[ob "write.0" .precondition (at_ 20 9 23 79) "RO",
      ob "requires.0" .precondition (at_ 20 9 23 79) "no-exception-escapes",
      ob "call.0" .escape (at_ 20 9 23 79)] }

-- The tie rule: the two findings with one prefix and one range are numbered by their checks, so
-- the call that may raise is /1 and its params requires /2; the write check has a prefix of its own.
-- The Disable call is in `streams`.
#guard idsOf disableProvenance disableRun == [
  "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/1",
  "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/2",
  "read-only/streams/dynamodb DisableKinesisStreamingDestination/1"].map Json.str
-- The same from the run in another order: the ids, and the whole report.
#guard idsOf disableProvenance { disableRun with obligations := disableRun.obligations.reverse } ==
  idsOf disableProvenance disableRun
#guard (reportOf disableProvenance disableRun).compress ==
  (reportOf disableProvenance { disableRun with obligations := disableRun.obligations.reverse }).compress
-- Their fields: the operation, the clause's text in its model for the requires, and the hints:
-- may-raise at the call, access-level at the write check.
/--
info: [{"check":"call-may-raise","col":9,"endCol":79,"endLine":23,"hint":{"fact":"may-raise","operation":"dynamodb DisableKinesisStreamingDestination","raises":"Exception"},"id":"no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/1","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"no-exception-escapes","verdict":"cannot-verify"},{"check":"requires","clause":"'StreamArn': Required[str]","col":9,"endCol":79,"endLine":23,"id":"no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/2","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"no-exception-escapes","verdict":"cannot-verify"},{"check":"write","col":9,"endCol":79,"endLine":23,"hint":{"action":"dynamodb:DisableKinesisStreamingDestination","fact":"access-level","level":"Write"},"id":"read-only/streams/dynamodb DisableKinesisStreamingDestination/1","line":20,"operation":"dynamodb DisableKinesisStreamingDestination","property":"read-only","verdict":"cannot-verify"}]
-/
#guard_msgs in
#eval IO.println ((reportOf disableProvenance disableRun).getObjValD "findings").compress

-- One label on two calls, one in `streams` and one in `main`: the maps by label give both findings
-- the label's provenance, the Disable call, and the enclosing def of the last obligation, main.
def sharedLabelRun : RunResult :=
  { obligations := #[ob "call.0" .escape (at_ 20 9 23 79), ob "call.0" .escape (at_ 27 12 28 47)] }
#guard idsOf disableProvenance sharedLabelRun ==
  [Json.str "no-exception-escapes/main/dynamodb DisableKinesisStreamingDestination/1",
   Json.str "no-exception-escapes/main/dynamodb DisableKinesisStreamingDestination/2"]

-- n counts equal prefixes at different ranges, in the order of the ranges: two calls of one
-- operation in main (hand-made at the ranges of the DescribeRegions call and of the report call),
-- and the two may-raise checks of `region + "/" + name` in main, which have one text.
def twiceRun : RunResult :=
  { obligations := #[ob "call.2" .escape (at_ 37 5 37 43), ob "call.1" .escape (at_ 27 12 28 47),
      ob "raise.2" .escape (at_ 34 18 34 37), ob "raise.1" .escape (at_ 31 20 31 39)] }
def twiceProvenance : Provenances :=
  Std.HashMap.ofList [("call.1", .callRaise regions), ("call.2", .callRaise regions), ("raise.1", .raise),
    ("raise.2", .raise)]
#guard idsOf twiceProvenance twiceRun == [
  "no-exception-escapes/main/ec2 DescribeRegions/1", "no-exception-escapes/main/region + \"/\" + name/1",
  "no-exception-escapes/main/region + \"/\" + name/2", "no-exception-escapes/main/ec2 DescribeRegions/2"].map Json.str
-- Two findings with one range and one check come by the clause's position in its model, then by
-- label: the clause at position 1 before the one at position 2, whatever their labels.
def clausesRun : RunResult :=
  { obligations := #[ob "a" .precondition (at_ 20 9 23 79) "no-exception-escapes",
      ob "b" .precondition (at_ 20 9 23 79) "no-exception-escapes",
      ob "c" .precondition (at_ 20 9 23 79) "no-exception-escapes"] }
def clausesProvenance (pa pb : Nat) : Provenances :=
  Std.HashMap.ofList [("a", .requires disable { position := pa }), ("b", .requires disable { position := pb }),
    ("c", .requires disable { position := 1 })]
#guard idsOf (clausesProvenance 2 1) clausesRun == [
  "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/1",
  "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/2",
  "no-exception-escapes/streams/dynamodb DisableKinesisStreamingDestination/3"].map Json.str
/-- The labels of the findings of run `r` with the provenance `p`, in the report's order. -/
def orderOf (p : Provenances) (r : RunResult) : List String :=
  ((ctxWith (inputsFor p r).describe).notProved r).map (·.obligation.id)
-- The obligations in the order of the findings: b and c at position 1 (by label), then a at 2,
-- whatever the run's order.
#guard orderOf (clausesProvenance 2 1) clausesRun == ["b", "c", "a"]
#guard orderOf (clausesProvenance 2 1) { clausesRun with obligations := clausesRun.obligations.reverse } == ["b", "c", "a"]
#guard orderOf (clausesProvenance 0 1) clausesRun == ["a", "b", "c"]

/-! ## The sites, the functions and the fields -/

/-- The description of obligation `o` with the provenance `p`. -/
def describeWith (p : Provenances) (o : Obligation) : FindingDesc :=
  (inputsFor p { obligations := #[o] }).describe o

-- A key read's site is its source text, with its key; a call of a read function names the function
-- and its one-page hint, and its clause's text in the model.
#guard (describeWith (Std.HashMap.ofList [("k", .keyRead "Regions")]) (ob "k" .escape (at_ 29 41 29 56))).idPrefix ==
  "no-exception-escapes/main/resp[\"Regions\"]"
#guard (describeWith (Std.HashMap.ofList [("k", .keyRead "Regions")]) (ob "k" .escape (at_ 29 41 29 56))).fields ==
  [("check", Json.str "key-read"), ("key", Json.str "Regions")]
def readProvenance : Provenances :=
  Std.HashMap.ofList [("r", .requires readTableNames { position := 4, site := inModel "'LastEvaluatedTableName' not in page" })]
#guard (describeWith readProvenance (ob "r" .precondition (at_ 9 30 9 56) "complete-listings")).idPrefix ==
  "complete-listings/table_names/dynamodb ListTables answer"
#guard (describeWith readProvenance (ob "r" .precondition (at_ 9 30 9 56) "complete-listings")).fields ==
  [("check", Json.str "requires"), ("function", Json.str "dynamodb ListTables answer"),
   ("clause", Json.str "'LastEvaluatedTableName' not in page"),
   ("hint", Json.mkObj [("fact", "one-page"), ("outputToken", "LastEvaluatedTableName"), ("limitKey", "Limit"),
     ("limitMax", 100)])]
-- A clause of the read function whose property isn't the listing property, e.g. the schema of its
-- parameter `page`, gives no one-page hint.
#guard (describeWith (Std.HashMap.ofList [("s", .requires readTableNames { position := 2 })])
    (ob "s" .precondition (at_ 9 30 9 56) "no-exception-escapes")).fields ==
  [("check", Json.str "requires"), ("function", Json.str "dynamodb ListTables answer")]
-- A denied operation gives no access-level hint, and a read-only one no hint at a write check.
#guard (describeWith (Std.HashMap.ofList [("w", .requires (aws "_pyhard_call_dynamodb_DeleteTable") { position := 0 })])
    (ob "w" .precondition (at_ 20 9 23 79) "RO")).fields ==
  [("check", Json.str "write"), ("operation", Json.str "dynamodb DeleteTable")]
#guard (describeWith (Std.HashMap.ofList [("w", .requires regions { position := 0 })])
    (ob "w" .precondition (at_ 27 12 28 47) "RO")).fields ==
  [("check", Json.str "write"), ("operation", Json.str "ec2 DescribeRegions")]
-- A denied operation that may raise gives its may-raise hint.
#guard (describeWith (Std.HashMap.ofList [("c", .callRaise (aws "_pyhard_call_dynamodb_DeleteTable"))])
    (ob "c" .escape (at_ 20 9 23 79))).fields ==
  [("check", Json.str "call-may-raise"), ("operation", Json.str "dynamodb DeleteTable"),
   ("hint", Json.mkObj [("fact", "may-raise"), ("operation", "dynamodb DeleteTable"), ("raises", "Exception")])]
-- A requires or an ensures of a function of the script names it, with the site "requires" or
-- "ensures"; a call of a task model function names the function by its name.
#guard (describeWith (Std.HashMap.ofList [("r", .requires { module := scriptModule, function := "streams" } { position := 0 })])
    (ob "r" .precondition (at_ 36 21 36 42))).idPrefix == "requires/main/requires"
#guard (describeWith (Std.HashMap.ofList [("e", .ensures { module := scriptModule, function := "streams" } { position := 0 })])
    (ob "e" .postcondition (at_ 24 5 24 45))).idPrefix == "ensures/streams/ensures"
#guard (describeWith (Std.HashMap.ofList [("e", .ensures { module := scriptModule, function := "streams" } { position := 0 })])
    (ob "e" .postcondition (at_ 24 5 24 45))).fields == [("check", Json.str "ensures"), ("function", Json.str "streams")]
#guard (describeWith (Std.HashMap.ofList [("c", .callRaise { module := "demo_task", function := "report" })])
    (ob "c" .escape (at_ 37 5 37 43))).idPrefix == "no-exception-escapes/main/report"
-- A gap and a fault without a property are named by their check, at their source text.
#guard (describeWith {} (ob "g" .gap (at_ 19 8 19 37) "no-exception-escapes")).idPrefix ==
  "gap/streams/dest.get(\"DestinationStatus\")"
#guard (describeWith {} (ob "f" .fault (at_ 19 8 19 37))).idPrefix == "fault/streams/dest.get(\"DestinationStatus\")"
-- A finding in the module's body, and one without a site, which is named by its label.
#guard (describeWith {} (ob "m" .fault (at_ 39 1 39 7))).idPrefix == "fault/<module>/main()"
#guard (describeWith {} { id := "lost.0", kind := .fault, verdict := .unknown }).idPrefix == "fault/<module>/lost.0"

/-! ## Gaps and counts -/

-- A gap has no property, even with a tag, and counts only as a gap.
def gapRun : RunResult :=
  { obligations := #[ob "g" .gap (at_ 19 8 19 37) "no-exception-escapes", ob "k" .escape (at_ 18 12 18 55)] }
#guard findingsOf {} gapRun ["id", "property", "check"] == [
  [Json.str "no-exception-escapes/streams/d[\"KinesisStreamingDestinationDescription\"]/1",
   Json.str "no-exception-escapes", Json.str "may-raise"],
  [Json.str "gap/streams/dest.get(\"DestinationStatus\")/1", Json.null, Json.str "gap"]]
#guard ((reportOf {} gapRun).getObjValD "counts").getObjValD "script" ==
  Json.mkObj [("proved", 0), ("cannotVerify", 1), ("unknown", 0), ("failed", 0), ("gaps", 1)]

/-! ## The enclosing function -/

-- The innermost def that holds a range: `outer` holds `inner`, which holds 20-30; a range in
-- `outer` but not in `inner`, a range in no def (the module's body), a range across two defs, and
-- a range equal to a def's.
def nested : Array (Nat × Nat × String) := #[(10, 50, "outer"), (15, 35, "inner"), (60, 80, "other")]
#guard enclosingFunctions nested #[(20, 30), (40, 45), (5, 8), (30, 65), (15, 35), (60, 80), (90, 95)] ==
  #["inner", "outer", "<module>", "<module>", "inner", "other", "<module>"]
-- The order of the defs doesn't matter.
#guard enclosingFunctions nested.reverse #[(20, 30), (40, 45), (5, 8)] == #["inner", "outer", "<module>"]

/-- The innermost interval of `ivs` that holds the range `q`, by a scan of all of them: the one
that holds it with the largest start, and of those the smallest end. -/
def naiveInnermost (ivs : Array (Nat × Nat × String)) (q : Nat × Nat) : Option String :=
  let holds := ivs.filter fun (s, e, _) => s ≤ q.1 && q.2 ≤ e
  (holds.toList.mergeSort fun x y => x.1 > y.1 || (x.1 == y.1 && x.2.1 ≤ y.2.1)).head?.map (·.2.2)

-- `innermostOf` agrees with the scan on nested intervals, adjacent ones, ones that share an end or
-- a start, and empty ranges, at every range of a grid.
def laminar : Array (Nat × Nat × String) :=
  #[(0, 40, "a"), (2, 20, "b"), (2, 10, "c"), (10, 20, "d"), (12, 20, "e"), (20, 30, "f"), (25, 30, "g"),
    (30, 40, "h"), (45, 50, "i")]
def grid : Array (Nat × Nat) :=
  (Array.range 52).flatMap fun a => (Array.range (52 - a)).map fun d => (a, a + d)
#guard Findings.innermostOf laminar grid == grid.map (naiveInnermost laminar)
#guard Findings.innermostOf laminar.reverse grid == grid.map (naiveInnermost laminar)

/-! ## The key-read hints of the models -/

def str : SpecType := .ident .none PythonIdent.builtinsStr
/-- The generated module's types: an answer with a not-required list of regions, each with a
not-required name and a required endpoint. -/
def region : SpecType := .typedDict .none #["RegionName", "Endpoint"] #[str, str] #[false, true]
def answer : SpecType := .typedDict .none #["Regions", "NextToken"]
  #[.ident .none PythonIdent.typingList #[.ident .none (PythonIdent.ofComponent "_pyhard_aws" "Region")], str]
  #[false, false]
def models : Models :=
  { module := "_pyhard_aws", typeDefs := Std.HashMap.ofList [("Region", region)],
    returns := Std.HashMap.ofList [("_pyhard_call_ec2_DescribeRegions", answer)], readKeys := {} }
def resp : Findings.Shape := { operation := "ec2 DescribeRegions", path := [], type := answer }

-- An optional member, with its path through a list's elements and a type definition.
#guard (models.keyHint resp "Regions").map (·.compress) ==
  some "{\"fact\":\"optional\",\"member\":\"Regions\",\"operation\":\"ec2 DescribeRegions\"}"
#guard (((models.member resp "Regions").bind models.element).bind (models.keyHint · "RegionName")).map (·.compress) ==
  some "{\"fact\":\"optional\",\"member\":\"Regions[].RegionName\",\"operation\":\"ec2 DescribeRegions\"}"
-- A key that the TypedDict doesn't declare, with the declared keys in the model's order; a required
-- key gives none, and so does a type that isn't a TypedDict.
#guard (models.keyHint resp "Region").map (·.compress) ==
  some "{\"declared\":[\"Regions\",\"NextToken\"],\"fact\":\"not-declared\",\"operation\":\"ec2 DescribeRegions\"}"
#guard ((models.member resp "Regions").bind models.element).bind (models.keyHint · "Endpoint") == none
#guard (models.member resp "Regions").bind (models.keyHint · "RegionName") == none
-- A record's shape: an answer from its call, a read function's member from the answer.
def regionsRecord : CallRecord :=
  { start := 0, stop := 1, function := "_pyhard_call_ec2_DescribeRegions", operation := "ec2 DescribeRegions",
    kind := .call }
#guard (models.ofRecord regionsRecord).map (pathText ·.path) == some ""
#guard pathText [.member "RegionName", .element, .member "Regions"] == "Regions[].RegionName"

/-! ## The decision doesn't read the findings' inputs -/

/-- The labels of the obligations of the runs below. -/
def labels : List String :=
  ["call.0", "requires.0", "write.0", "call.1", "call.2", "raise.1", "raise.2", "g", "k", "a", "b", "c", "p"]

/-- A provenance for every label, of each kind. -/
def fullProvenance : Provenances :=
  labels.zipIdx.foldl (fun m (l, i) => m.insert l (match i % 3 with
    | 0 => .keyRead l
    | 1 => .requires disable { position := i, site := inModel "'StreamArn': Required[str]" }
    | _ => .callRaise regions)) {}

/-- A context whose findings have no provenance, no tree and no hint; one with the provenance of
every label and the defs' tree; and one that gives every finding a hint and a field of each
kind. -/
def emptyCtx (r : RunResult) : Context :=
  ctxWith (Inputs.make profile entries {} src.bytes {} { defs with tree := #[] } r.obligations).describe
def fullCtx (r : RunResult) : Context := ctxWith (inputsFor fullProvenance r).describe
def hintsCtx : Context :=
  ctxWith fun o => { rank := 0, idPrefix := o.id, fields := [("check", "requires"), ("operation", "x"),
    ("key", "K"), ("clause", "True"), ("hint", Json.mkObj [("fact", "one-page")])] }

/-- A proved run: every obligation proved, and every clause check passed. -/
def provedRun : RunResult :=
  { obligations := #[{ (ob "p" .escape (at_ 27 12 28 47)) with verdict := .proved }],
    shapeChecks := #["RO", "DC", "DP", "complete-listings"].map ({ tag := ·, result := .passed }) }

-- The decision, the reason, the stage, the claims, the trusted entries and the counts are the
-- same with the provenance and the hints empty and full, on a proved run, on unproved runs, and on
-- runs without a verdict.
def decisionRuns : List RunResult :=
  [provedRun, disableRun, twiceRun, { clausesRun with shapeChecks := provedRun.shapeChecks },
   gapRun, {}, { gapRun with incomplete := some { stage := "inline", why := .missing } }]
#guard decisionRuns.map (fun r => ((report (emptyCtx r) r).getObjValD "decision").compress) ==
  ["\"proved\"", "\"unproved\"", "\"unproved\"", "\"unproved\"", "\"unproved\"", "\"no-verdict\"", "\"no-verdict\""]
#guard ((report (emptyCtx provedRun) provedRun).getObjValD "claims").getArr?.toOption.map (·.size) == some 5
#guard decisionRuns.all fun r =>
  ["decision", "reason", "stage", "stageDetail", "claims", "trusted", "counts"].all fun k =>
    let e := (report (emptyCtx r) r).getObjValD k
    e == (report (fullCtx r) r).getObjValD k && e == (report hintsCtx r).getObjValD k

/-! ## Scale -/

/-- A run of `m` calls that may raise, one per line of a script of `m` lines, each of another
function of the generated module, with the profile and the entries of these `m` functions. -/
def manyCalls (m : Nat) : Profile × Entries × Source × RunResult × Provenances :=
  let fns := (List.range m).map (s!"f{·}")
  let names := fns.map fun f => (f, s!"op {f}")
  let p : Profile := { profile with modules := [{ generated with displayNames := names }] }
  let e : Entries := { entries with displayNames := names, operations := fns.map (·, .readOnly "Exception") }
  let text := String.join (fns.map (s!"{·}()\n"))
  let src := Source.ofText text
  let (os, _) := fns.foldl (fun (os, off) f =>
    (os.push (ob f .escape (scriptSite off (off + f.length + 2))), off + f.length + 3)) ((#[] : Array Obligation), 0)
  (p, e, src, { obligations := os }, fns.foldl (fun m f => m.insert f (.callRaise (aws f))) {})

-- The findings of a report are linear in the findings and the display names: `n` and `4n` of
-- each, the tables of the names and the entries built once, and the findings sorted once.
#eval scalesLinearly "the report's findings" 2000 (fourfold manyCalls) fun (p, e, src, r, prov) =>
  let i := Inputs.make p e prov src.bytes {} { defs with tree := #[] } r.obligations
  let ctx : Context := { ctxWith i.describe with profile := p, locate := fun s => src.locate scriptModule s }
  ((report ctx r).getObjValD "findings").getArr?.toOption.map (·.size) == some r.obligations.size

end StrataPython.Dyn.VerifyFindingsTest
