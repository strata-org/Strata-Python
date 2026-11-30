/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.ClaimRules
public import StrataDyn.Verify.SolverSettings
public import Lean.Data.Json

set_option autoImplicit false

/-!
# The verification report

`report` writes what a verify run gave as one JSON object, with the schema "pyhard-report/1" and the
keys of each object in alphabetical order:
- `decision`, and `reason`, one code of a fixed list; `stage`, the stage that is missing or failed,
  for a run without a verdict, and `stageDetail`, the diagnostic text of the tool that the stage
  ran (e.g. PySpec's message about a model that it can't read), with the paths of the run's folders
  written as `<run>/` and `<pyspec>/`, or null;
- `source` (the script's file name, and the sha256 of its bytes or null when it has none),
  `runtime` (its name and the sha256 of its manifest.json, or null when the run read none),
  `pyhard` (PyHard's identity of its build, or null when it couldn't be computed) and `solver`;
- `counts` of the obligations of the script and its models by verdict, and of PyHard's own checks;
- `claims`, each with `holds`, and `trusted`, the trusted entries: both empty unless the decision is
  "proved"; a runtime's entry that the runtime derives from others lists them as `derivedFrom`;
- `findings`, one per obligation that wasn't proved, by range and check, each with the id and the
  fields of its description (`Context.describe`); `uncheckedAdmissionRules`, each with its module and
  rule, `approximations` and `refusals`, so that a run with several causes lists each one.

The report holds data only, and no sentence: its only texts are the fixed texts of the trusted
entries, the stages' own messages and the tools' texts in `stageDetail`. The decision, the claims and the trusted entries come from
`Summary.of` (`StrataDyn/Verify/Claims.lean` in the StrataDyn package), which takes the run, the profile, PyHard's own
trusted entries and those of the stages that ran (`Context.stageTrusted`), and nothing else; nothing
that this file computes for the reader goes back into it. The entries that a runtime's trusted entry
is derived from (`Context.derivedFrom`) aren't part of the profile, so `Summary.of` can't read them;
only `trustedJson` prints them. `reportAndDecision` gives the report with its decision, which the
command's exit status reads.
-/

namespace StrataPython.Dyn.Verify

open Lean Strata.Dyn.Verify

public section

@[expose] section

/-- A range of the script's source, as the reader sees it: 1-based lines, and 1-based columns
counted in Unicode characters. -/
structure Position where
  line : Nat
  col : Nat
  endLine : Nat
  endCol : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether position `p` comes before `q` or is `q`: by line, then column, then end. -/
def Position.le (p q : Position) : Bool :=
  p.line < q.line || (p.line == q.line && (p.col < q.col || (p.col == q.col &&
    (p.endLine < q.endLine || (p.endLine == q.endLine && p.endCol ≤ q.endCol)))))

/-- What a report says about a finding besides its verdict, property and range. -/
structure FindingDesc where
  /-- The rank of the finding's check: findings at one range come in the order of their ranks. -/
  rank : Nat
  /-- The position of the obligation's clause in its model, which orders findings with one range
  and one rank. -/
  clausePos : Nat := 0
  /-- The finding's id without its count; the report numbers equal prefixes in its order. -/
  idPrefix : String
  /-- The fields beyond the id, the verdict, the property and the range, e.g. the check, the
  operation or function, the key, the clause and the hint. -/
  fields : List (String × Json) := []
  deriving Inhabited

/-- The rank of an obligation's kind in the order of a report's findings at one range, when no
later stage describes it: gaps, then escapes, then `requires`, then `ensures`, then PyHard's own
checks. -/
def findingRank : Kind → Nat
  | .gap => 0
  | .escape => 1
  | .precondition => 2
  | .postcondition => 3
  | .fault => 4

/-- What a report needs besides the run's result. Only `profile` reaches the decision (a profile
that `Profile.problem` refuses gives a proved run no verdict) and the claims, and only `profile` and
`stageTrusted` reach the trusted entries; the rest is for the reader. -/
structure Context where
  profile : Profile
  filename : String
  /-- The sha256 of the script's bytes; none when the script has no UTF-8 bytes (its text holds a
  lone surrogate), and the report then gives null. A verify run's report takes it from the run
  (`Run.reportText`). -/
  sourceSha256 : Option String
  runtimeName : String
  /-- The sha256 of the runtime's manifest.json; none when the run read no manifest, and the report
  then gives null. -/
  runtimeSha256 : Option String
  /-- PyHard's identity of its build; none when it couldn't be computed, and the report then gives
  null. -/
  pyhard : Option String
  /-- The solver and its settings (`StrataDyn/Verify/SolverSettings.lean` in the StrataDyn package). -/
  solver : Solver
  /-- The trusted entries of the stages that ran, besides PyHard's own and the runtime's, e.g. the
  trust kinds of an admission pass. -/
  stageTrusted : List TrustedEntry := []
  /-- For some of the runtime's trusted entries, by id, the other entries that the runtime derives
  each one from (`ClaimRules.derivedFrom`), which the report prints with the entry. -/
  derivedFrom : List (String × List String) := []
  /-- The position of a site in the script's source. -/
  locate : Site → Option Position := fun _ => none
  /-- Whether an obligation is one of PyHard's own checks, not one of the script and its models. -/
  ownCheck : Obligation → Bool := (·.kind == .fault)
  /-- The description of an obligation's finding (`StrataPython/Dyn/Verify/Findings.lean`); by
  default, the rank of its kind, and the verifier's label as its id's prefix. -/
  describe : Obligation → FindingDesc := fun o => { rank := findingRank o.kind, idPrefix := o.id }

/-- The schema that a report names. -/
def reportSchema : String := "pyhard-report/1"

/-- A report's `reason`: the code of the first step of `Outcome.of` that applies. A failed clause
check is "runtime-invalid" when the clause is in a model of the task, which the runtime supplies, and
"internal" when it is in a module that the runtime's command generated. A stage that the runtime
or its command gave a wrong input has the same codes: "runtime-invalid" for the runtime's own files,
and "internal" for the command's output.
The reason "cannot-verify" says that an obligation isn't proved, whatever its verdict
("cannot-verify" or "unknown"). -/
def reasonOf : Outcome → String
  | .refused => "refused"
  | .shapeInvalid ⟨_, .task, _⟩ => "runtime-invalid"
  | .shapeInvalid ⟨_, .generated, _⟩ => "internal"
  | .incomplete { why := .missing, .. } => "stage-missing"
  | .incomplete { why := .budget, .. } => "budget"
  | .incomplete { why := .failed _, .. } => "stage-failed"
  | .incomplete { why := .internal _, .. } => "internal"
  | .incomplete { why := .invalidSetup _, .. } => "runtime-invalid"
  | .noObligation => "no-obligation"
  | .notProved => "cannot-verify"
  | .approximated => "approximation"
  | .uncheckedRule => "unchecked-admission-rule"
  | .proved => "proved"

/-- A report's `stage`: the stage that didn't finish, or "runtime" for a failed clause check, since
the clauses are the runtime's; none otherwise. -/
def stageOf : Outcome → Option String
  | .incomplete i => some i.stage
  | .shapeInvalid _ => some "runtime"
  | _ => none

/-- A report's `stageDetail`: the diagnostic text of the tool that the stage that didn't finish ran,
when it gave one; none otherwise. -/
def stageDetailOf : Outcome → Option String
  | .incomplete i => i.detail
  | _ => none

/-- The counts of the obligations of the script and its models. A gap counts as a gap, whatever its
verdict; every other obligation counts by its verdict. `failed` counts the failures that a replay
confirmed, which this report never has. -/
structure ScriptCounts where
  proved : Nat := 0
  cannotVerify : Nat := 0
  unknown : Nat := 0
  failed : Nat := 0
  gaps : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The counts of PyHard's own checks. -/
structure OwnCounts where
  proved : Nat := 0
  notProved : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The counts of the obligations of `os` that aren't PyHard's own checks, by verdict. -/
def scriptCounts (ownCheck : Obligation → Bool) (os : Array Obligation) : ScriptCounts :=
  os.foldl (fun c o =>
    if ownCheck o then c
    else if o.kind == .gap then { c with gaps := c.gaps + 1 }
    else match o.verdict with
      | .proved => { c with proved := c.proved + 1 }
      | .cannotVerify => { c with cannotVerify := c.cannotVerify + 1 }
      | .unknown => { c with unknown := c.unknown + 1 }) {}

/-- The counts of the obligations of `os` that are PyHard's own checks. -/
def ownCounts (ownCheck : Obligation → Bool) (os : Array Obligation) : OwnCounts :=
  os.foldl (fun c o =>
    if !ownCheck o then c
    else if o.verdict == .proved then { c with proved := c.proved + 1 }
    else { c with notProved := c.notProved + 1 }) {}

/-- The report id of the property of obligation `o` under profile `p`: the property of its tag, or
the escape property for an escape goal without one; none for a gap. -/
def findingPropertyOf (p : Profile) (o : Obligation) : Option String :=
  if o.kind == .gap then none
  else match o.property with
    | some t => p.reportId? t
    | none => if o.kind == .escape then p.escape?.map (·.id) else none

/-- The report id of the property of obligation `o` (`findingPropertyOf`). -/
def Context.findingProperty (ctx : Context) (o : Obligation) : Option String :=
  findingPropertyOf ctx.profile o

/-- `s`, or JSON null. -/
def optStr : Option String → Json
  | some s => .str s
  | none => .null

/-- `n`, or JSON null. -/
def optNat : Option Nat → Json
  | some n => toJson n
  | none => .null

/-- The range fields of a report entry, null without a position. -/
def rangeFields (pos : Option Position) : List (String × Json) :=
  [("line", optNat (pos.map (·.line))), ("col", optNat (pos.map (·.col))),
   ("endLine", optNat (pos.map (·.endLine))), ("endCol", optNat (pos.map (·.endCol)))]

/-- The position of `site`, if it has one. -/
def Context.position (ctx : Context) (site : Option Site) : Option Position :=
  site.bind ctx.locate

/-- A finding of a report: the obligation, its position, its description and its id. -/
structure Finding where
  obligation : Obligation
  position : Option Position
  desc : FindingDesc
  id : String

/-- Whether finding `x` comes before `y` among the findings with one range: by the rank of the
check, then by the clause's position in its model, then by the verifier's label. -/
def descLe (x y : Obligation × FindingDesc) : Bool :=
  x.2.rank < y.2.rank || (x.2.rank == y.2.rank && (x.2.clausePos < y.2.clausePos ||
    (x.2.clausePos == y.2.clausePos && !(y.1.id < x.1.id))))

/-- Whether the finding `x`, an obligation with its position and description, may come before the
finding `y`: by range, then by `descLe`. Those without a position come last. -/
def findingLe (x y : Obligation × Option Position × FindingDesc) : Bool :=
  match x.2.1, y.2.1 with
  | some p, some q => if p == q then descLe (x.1, x.2.2) (y.1, y.2.2) else p.le q
  | some _, none => true
  | none, some _ => false
  | none, none => descLe (x.1, x.2.2) (y.1, y.2.2)

/-- The findings `fs`, in order, each with its id: its prefix and `/n`, where `n` counts the
findings up to it with the same prefix. -/
def numberFindings (fs : List (Obligation × Option Position × FindingDesc)) : List Finding :=
  let (out, _) := fs.foldl (fun (out, seen) (o, pos, d) =>
    let n := seen.getD d.idPrefix 0 + 1
    (out.push { obligation := o, position := pos, desc := d, id := s!"{d.idPrefix}/{n}" },
      seen.insert d.idPrefix n)) ((#[] : Array Finding), ({} : Std.HashMap String Nat))
  out.toList

/-- The findings of the obligations of `r` that weren't proved: by range, then by the rank of the
check, by the clause's position in its model and by the verifier's label (`findingLe`), those
without a position last, each numbered among those with its prefix (`numberFindings`). -/
def Context.notProved (ctx : Context) (r : RunResult) : List Finding :=
  let os := (r.obligations.filter (·.verdict != .proved)).toList.map fun o =>
    (o, ctx.position o.site, ctx.describe o)
  numberFindings (os.mergeSort findingLe)

/-- A finding as a report lists it. The fields of its description come first, so that a key that
they share with the finding's own fields (its id, verdict, property and range) has the finding's
own value. -/
def Context.finding (ctx : Context) (f : Finding) : Json :=
  Json.mkObj (f.desc.fields ++ [("id", .str f.id),
      ("verdict", .str f.obligation.verdict.text),
      ("property", optStr (ctx.findingProperty f.obligation))] ++ rangeFields f.position)

/-- A trusted entry as a report lists it, with the entries that `derivedFrom` says it is derived
from, if it says. -/
def trustedJson (derivedFrom : List (String × List String)) : TrustedEntry → Json
  | .text id text => match derivedFrom.lookup id with
    | some ds => Json.mkObj [("id", .str id), ("text", .str text),
        ("derivedFrom", .arr (ds.map Json.str).toArray)]
    | none => Json.mkObj [("id", .str id), ("text", .str text)]
  | .fromStage id stage => Json.mkObj [("id", .str id), ("from", .str stage)]

/-- A claim as a report lists it: the property's report id, and the runs on which it holds. -/
def claimJson (q : Property) : Json :=
  Json.mkObj [("property", .str q.id), ("holds", .str q.shape.holds)]

/-- The settings of the solver as a report lists them. -/
def solverJson (s : Solver) : Json :=
  Json.mkObj [("name", .str s.name), ("version", .str s.version),
    ("timeoutSeconds", toJson s.timeoutSeconds), ("incremental", .bool s.incremental)]

/-- The report of run `r`, and its decision. Its decision, claims and trusted entries are those of
`Summary.of`: the runtime's trusted entries, then PyHard's own, then those of the stages that ran.
`Summary.of` runs only here, so a caller that acts on the decision, such as the command's exit
status, acts on the reported one. -/
def reportAndDecision (ctx : Context) (r : RunResult) : Json × Decision :=
  let own := pyhardTrusted
  let s := Summary.of ctx.profile (own ++ ctx.stageTrusted) r
  let sc := scriptCounts ctx.ownCheck r.obligations
  let oc := ownCounts ctx.ownCheck r.obligations
  (Json.mkObj [
    ("schema", .str reportSchema),
    ("decision", .str s.decision.text),
    ("reason", .str (reasonOf s.outcome)),
    ("stage", optStr (stageOf s.outcome)),
    ("stageDetail", optStr (stageDetailOf s.outcome)),
    ("source", Json.mkObj [("filename", .str ctx.filename), ("sha256", optStr ctx.sourceSha256)]),
    ("runtime", Json.mkObj [("name", .str ctx.runtimeName), ("sha256", optStr ctx.runtimeSha256)]),
    ("pyhard", optStr ctx.pyhard),
    ("solver", solverJson ctx.solver),
    ("counts", Json.mkObj [
      ("script", Json.mkObj [("proved", toJson sc.proved), ("cannotVerify", toJson sc.cannotVerify),
        ("unknown", toJson sc.unknown), ("failed", toJson sc.failed), ("gaps", toJson sc.gaps)]),
      ("pyhard", Json.mkObj [("proved", toJson oc.proved), ("notProved", toJson oc.notProved)])]),
    ("claims", .arr (s.claims.map claimJson).toArray),
    ("trusted", .arr (s.trusted.map (trustedJson ctx.derivedFrom)).toArray),
    ("findings", .arr ((ctx.notProved r).map ctx.finding).toArray),
    ("uncheckedAdmissionRules", .arr (r.uncoveredRules.map fun u =>
      Json.mkObj [("module", .str u.module), ("rule", .str u.rule),
        ("reason", .str "unchecked-admission-rule")])),
    ("approximations", .arr (r.approximations.map fun a =>
      Json.mkObj ([("description", .str a.description)] ++ rangeFields (ctx.position a.site)))),
    ("refusals", .arr (r.refusals.map fun f =>
      Json.mkObj ([("stage", .str f.stage), ("rule", optStr f.rule)] ++
        rangeFields (ctx.position f.site) ++ [("message", .str f.message)])))], s.decision)

/-- The report of run `r` (`reportAndDecision`). -/
def report (ctx : Context) (r : RunResult) : Json :=
  (reportAndDecision ctx r).1

/-- The report of run `r` as one line of JSON text, with the keys of each object in alphabetical
order. -/
def reportText (ctx : Context) (r : RunResult) : String :=
  (report ctx r).compress

end

end -- public section

end StrataPython.Dyn.Verify
