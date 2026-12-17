/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPythonTest.Util.VerifyRuntime
meta import StrataPythonTest.Util.Python
meta import StrataPython.Dyn.Verify.Cli
import StrataDDM.Integration.Lean.HashCommands

/-! # The verify command, end to end

With the test runtime (`StrataPythonTest/Util/VerifyRuntime.lean`) and stand-ins for the lowering,
which give hand-made Core programs for small scripts, since the build's lowering is `noLowering`:

- The real comprehension-effects check refuses a comprehension that calls a method, at the call.
- The verifier side, through the real stages (ref-to-reg, the inlining pass and the
  comprehension-effects check) and Strata's symbolic execution: a stand-in run that is proved, with
  its claims and its report's trusted entries (none for the two stages, and the entries that a
  runtime's entry is derived from); one with a check that fails ("unproved", "cannot-verify"); one
  whose denial, lowered as `false`, fails ("unproved"); one with an `assume false` before every
  check, which is proved; one whose model call is inlined into a comprehension; a lowering that
  fails ("stage-failed"), and a lowering and a stage that run past the deadline ("budget").
- With fake solvers: a solver of another version than z3 4.12.6 never runs ("stage-failed",
  "verifier"), while a proved run runs z3 4.12.6.
- A lowering that refuses a construct (stage "lowering"), stages without the comprehension-effects
  check (no clearance: "internal"), and a deadline that comes after the lowering ("budget",
  "verifier").
- The lowering's input: the cleared module holds admission's attributes, no module that the
  lowering gets holds one, the script's included, and a module with more such attributes gives the
  lowering the same modules as one without them.
- The command in process (`verifyRequest`) and the built `pydyn verify`: a refused script, a runtime
  whose pinned file changed, a run that stops at the lowering, a proved run with a stand-in (exit
  0), the same run when the build's identity can't be computed ("no-verdict", "internal"), a
  budget that the runtime's command overruns, a request that can't be read, missing flags,
  `--help`, a flag without a value, an unknown option and an extra argument (each exit 2 without a
  report), two runs of one request that give the same bytes and the same identity of the build
  on the real import path, around their PySpec runs, and a run whose runtime's command leaves a
  process running in a session of its own, with the command's standard error open, which the
  built command doesn't wait for before it exits. Each report is consistent with itself and with
  the exit status: exit 0 exactly for "proved", and when proved, no finding and the build's
  identity in the field "pyhard"; at most one claim per property. A solver whose `--version`
  doesn't end, itself or in a child that it forks, stops the run at its budget's deadline
  ("budget"), in process and in the built command, which then exits; the sleeping process is
  stopped, and so is one that a solver leaves in its group when it exits after its version; one
  that it starts in a session of its own keeps the version's output open, and the version is ""
  at the deadline (on Linux). The proved run and the two checks of the field "pyhard" above run only on
  Linux, since they need PyHard's identity of its build.
- PyHard's identity of its build, only on Linux: the same twice; a folder that links back to its parent is walked
  once; a second link to a walked folder, a changed file, a changed order of the entries, a file
  whose name holds a tab, and a symlinked file's target each change it; a `__pycache__` folder doesn't; a file that can't be read
  fails it; and the cache keeps a digest only for a file whose status-change time, in whole seconds,
  is at least 2 below the hash's start time in whole seconds, and reads it back. A request whose deadline comes before the hash ends adds the digests
  computed so far to the cache, which keeps its other digests; and with a warm cache, the time of a
  hash in a task of its own grows linearly with the number of files. -/

namespace StrataPython.VerifyCommandExtraTest

open Lean StrataDDM
open StrataPython (withPython)
open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify
open StrataPython.VerifyTestRuntime

meta section

/-! ## Stand-ins for the lowering -/

/-- The Core program that the stand-ins are made from: an abstract procedure with one `requires` that
is `true` and one whose `requires` is `false`, and `main`, whose blocks hold the commands that the
stand-ins copy. Its check `check` holds, and only the solver, not Strata's evaluator, proves it. -/
def template : StrataDDM.Program :=
#strata
program Core;
procedure ext(out r : int)
spec { requires [ext_pre]: true; };
procedure denied(out r : int)
spec { requires [denied_pre]: false; };
procedure main(out y : int)
cfg entry {
  entry: { assume [vac]: false; call ext(out y); branch (false) goto goal else goto done; }
  goal: { check [goal]: false; return; }
  done: { check [check]: int.gt(int.mul(y, y), int.sub(0, 1)); check [fails]: false; return; }
};
#end

/-- The Core program of `template`. -/
def templateProgram : IO Core.Program := do
  let (prog, errs) := Strata.Core.getProgram template
  unless errs.isEmpty do throw <| .userError s!"translation: {errs}"
  return prog

/-- The procedure `name` of program `p`. -/
def procOf (p : Core.Program) (name : String) : IO Core.Procedure := do
  match p.decls.findSome? fun | .proc pr _ => if pr.header.name.name == name then some pr else none | _ => none with
  | some pr => return pr
  | none => throw <| .userError s!"no procedure {name}"

/-- The block `l` of procedure `pr`'s body. -/
def blockOf (pr : Core.Procedure) (l : String) : IO (Imperative.BasicBlock String Core.Command Core.Expression) := do
  match pr.body with
  | .cfg g _ => match g.blocks.lookup l with
    | some b => return b
    | none => throw <| .userError s!"no block {l}"
  | _ => throw <| .userError "no graph"

/-- The metadata of the script's byte range `r`. -/
def siteMd (r : Nat × Nat) : Imperative.MetaData Core.Expression :=
  Imperative.MetaData.ofSourceRange (.file scriptModule) { start := ⟨r.1⟩, stop := ⟨r.2⟩ }

/-- The assertion `c` with the label `l` and the metadata `md`. -/
def relabel (c : Core.Command) (l : String) (md : Imperative.MetaData Core.Expression) : Core.Command :=
  match c with
  | .cmd (.assert _ e _) => .cmd (.assert l e md)
  | .cmd (.check _ e _) => .cmd (.check l e md)
  | c => c

/-- The call `c` of the procedure `f`, with the metadata `md`. -/
def callOf (c : Core.Command) (f : String) (md : Imperative.MetaData Core.Expression) : Core.Command :=
  match c with
  | .call _ t a _ => .call f t a md
  | c => c

/-- The procedure `tru`, named `name`, with the checked `requires` `pres`, each by its label: the
first `requires` of `tru` (`true`) or, when it is a denial, that of `fls` (`false`). -/
def withPres (tru fls : Core.Procedure) (name : String) (pres : List (String × Bool)) : Core.Procedure :=
  let t := tru.spec.preconditions.toList.head!.2
  let f := fls.spec.preconditions.toList.head!.2
  { tru with header := { tru.header with name := { tru.header.name with name } },
             spec := { tru.spec with preconditions := ListMap.ofList (pres.map fun (l, d) => (l, if d then f else t)) } }

/-- How a stand-in lowers a script: its calls of model functions (each call's source text and
callee), and what it gets wrong on purpose. -/
structure Plan where
  calls : List (String × Callee)
  /-- `main`'s last check fails. -/
  unproved : Bool := false
  /-- `main` starts with `assume false`. -/
  vacuous : Bool := false

/-- Whether the property with tag `tag` of profile `p` has the shape `deny`. -/
def isDenyTag (p : Profile) (tag : String) : Bool :=
  match p.property? tag with
  | some { shape := .deny .., .. } => true
  | _ => false

/-- A stand-in lowering of the script `script` by the plan `plan`: one abstract Core procedure per
callee, with one checked `requires` per checked `requires` of the Dyn function: `true`, or `false`
when the clause's tag in the test runtime's profile is a denial's; in `main`, one Core call per
call of the script; one `assert false` in a dead branch, as an escape goal; and one more check. It
states `checksTags` without checking any tag, so that rule U's entries clear. -/
def standIn (script : String) (plan : Plan) : Lowering := { checksTags := true, run := some fun input => do
  let t ← templateProgram
  let ext ← procOf t "ext"
  let denied ← procOf t "denied"
  let main ← procOf t "main"
  let entry ← blockOf main "entry"
  let goal ← blockOf main "goal"
  let done ← blockOf main "done"
  let some vac := entry.cmds[0]? | throw <| .userError "no assume"
  let some extCall := entry.cmds[1]? | throw <| .userError "no call"
  let some goalAssert := goal.cmds[0]? | throw <| .userError "no goal"
  let some (check, fails) := (done.cmds[0]?).bind fun c => (done.cmds[1]?).map (c, ·) | throw <| .userError "no check"
  let mods := input.modules
  let mut procs : Array Core.Decl := #[]
  let mut procedures : Std.HashMap Callee CoreProc := {}
  for (_, c) in plan.calls do
    if procedures.contains c then continue
    let some fn := findFunc (funcTable mods) c | throw <| .userError s!"no function {c.function}"
    let clauses := (fn.contract.requires.filter (!·.free)).toList.zipIdx.map fun (cl, i) =>
      let tag := (cl.message.getD "") |> profile.tagOf?
      (s!"{c.function}_pre_{i}", tag.any (isDenyTag profile ·))
    procs := procs.push (.proc (withPres ext denied c.function clauses) #[])
    procedures := procedures.insert c { requires := clauses.toArray.map fun (l, _) => { label := l } }
  let pre : List Core.Command := if plan.vacuous then [vac] else []
  let mut cmds := pre
  for (text, c) in plan.calls do
    let some r := (rangesOf script text).head? | throw <| .userError s!"no call {text}"
    cmds := cmds ++ [callOf extCall c.function (siteMd r)]
  let goalCmds := [relabel goalAssert "goal_0" (siteMd (0, 0))]
  let last := if plan.unproved then relabel fails "last" (siteMd (0, 0)) else relabel check "last" (siteMd (0, 0))
  let asserts : Std.HashMap String AssertRecord :=
    Std.HashMap.ofList [("goal_0", { provenance := .raise }), ("last", { provenance := .raise })]
  let .cfg g o := main.body | throw <| .userError "main has no graph"
  let body := { g with blocks := [("entry", { entry with cmds }), ("goal", { goal with cmds := goalCmds }),
    ("done", { done with cmds := [last] })] }
  let mainProc : Core.Procedure := { main with body := .cfg body o }
  let program : Core.Program := { t with decls := (procs ++ #[Core.Decl.proc mainProc #[]]).toList }
  return .ok { program, asserts, procedures } }

/-! ## Scripts and runtimes -/

/-- The callee `f` of the generated module. -/
def aws (f : String) : Callee := { module := "_pyhard_aws", function := f }

/-- The callee `f` of the task model. -/
def task (f : String) : Callee := { module := "demo_task", function := f }

/-- The calls of `awsScript`. -/
def awsCalls : List (String × Callee) :=
  [("_pyhard_call_ec2_DescribeRegions(region_name=\"us-east-1\", params={})", aws "_pyhard_call_ec2_DescribeRegions"),
   ("report_unavailable()", task "report_unavailable"), ("report({}, {}, {})", task "report")]

/-- A script whose helper calls DescribeRegions, inlined into a comprehension of `main`. -/
def compScript : String :=
  "# scenario: comp\nfrom _pyhard_aws import _pyhard_call_ec2_DescribeRegions\nfrom demo_task import report\n\n" ++
  "def regions_of(region):\n    try:\n        resp = _pyhard_call_ec2_DescribeRegions(region_name=region, params={})\n" ++
  "    except Exception:\n        return None\n" ++
  "    return [r[\"RegionName\"] for r in resp.get(\"Regions\", []) if \"RegionName\" in r]\n\n" ++
  "def main():\n    found = [(region, regions_of(region)) for region in [\"us-east-1\", \"us-west-2\"]]\n" ++
  "    report({}, {}, {})\n\nmain()\n"

/-- The text of `compScript`'s call of DescribeRegions. -/
def compCall : String := "_pyhard_call_ec2_DescribeRegions(region_name=region, params={})"

/-- The calls of `compScript`. -/
def compCalls : List (String × Callee) :=
  [(compCall, aws "_pyhard_call_ec2_DescribeRegions"), ("report({}, {}, {})", task "report")]

/-- The text of `delScript`'s call of DeleteTable, which the property read-only denies. -/
def delCall : String :=
  "_pyhard_call_dynamodb_DeleteTable(region_name=\"us-east-1\", params={\"TableName\": \"t\"})"

/-- A script that calls DeleteTable, then reports. -/
def delScript : String :=
  "# scenario: del\nfrom _pyhard_aws import _pyhard_call_dynamodb_DeleteTable\nfrom demo_task import report\n\n" ++
  "def main():\n    " ++ delCall ++ "\n    report({}, {}, {})\n\nmain()\n"

/-- The calls of `delScript`. -/
def delCalls : List (String × Callee) :=
  [(delCall, aws "_pyhard_call_dynamodb_DeleteTable"), ("report({}, {}, {})", task "report")]

/-- The entries of a run that calls DeleteTable. -/
def delEntries : Json := Json.mkObj [("module", "_pyhard_aws"), ("defaultProperty", "no-exception-escapes"),
  ("displayNames", Json.mkObj [("_pyhard_call_dynamodb_DeleteTable", "dynamodb DeleteTable")]),
  ("operations", Json.mkObj [("_pyhard_call_dynamodb_DeleteTable",
    Json.mkObj [("kind", "call"), ("access", "write"), ("action", "dynamodb:DeleteTable"), ("level", "Write"),
      ("raises", "Exception")])])]

/-- The scenarios of the test command, with `compScript`'s and `delScript`'s. -/
def commandScenarios : Json :=
  (scenarios.setObjVal! "comp" (Json.mkObj [("modules", awsModule), ("entries", awsEntries),
    ("calls", .arr #[callRecord compScript compCall "_pyhard_call_ec2_DescribeRegions" "ec2 DescribeRegions"])])).setObjVal!
  "del" (Json.mkObj [("modules", awsModule), ("entries", delEntries),
    ("calls", .arr #[callRecord delScript delCall "_pyhard_call_dynamodb_DeleteTable" "dynamodb DeleteTable"])])

/-- A test runtime under `dir`, with the scenarios of `commandScenarios`. -/
def runtimeIn (dir : System.FilePath) : IO System.FilePath := do
  let files := runtimeFiles (← IO.FS.readFile demoTaskPath) (generated) commandScenarios
  writeRuntime dir files (manifestOf "test/1" files)

/-- The decision, reason and stage of run `r`. -/
def outcomeOf (r : Run) : String :=
  let o := Outcome.of r.result
  s!"{o.decision.text} {reasonOf o} {(stageOf o).getD "-"}"

/-! ## The verifier side, with stand-ins -/

-- A proved run: every obligation proved, no rule left unchecked; it claims the three properties of
-- the test runtime.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes awsScript (lowering := standIn awsScript { calls := awsCalls })
  expect "proved" (outcomeOf r) "proved proved -"
  expect "proved: obligations" (r.result.obligations.all (·.verdict == .proved)) true
  expect "proved: requires checked at calls" ((r.result.obligations.filter (·.kind == .precondition)).size) (6 + 1 + 10)
  expect "proved: no rule left" r.result.uncoveredRules.size 0
  let s := Summary.of r.profile.get! [] r.result
  expect "proved: claims" (s.claims.map (·.id)) ["no-exception-escapes", "read-only", "complete-listings"]
  -- The provenance of a call's requires names its callee and the clause's position, the ones that
  -- the result's label names.
  let some o := r.result.obligations.find? (·.kind == .precondition) | throw <| .userError "no requires"
  expect "proved: provenance" ((r.provenance[o.id]?).map fun
      | .requires c cl => (requiresLabelOf o.id == some s!"{c.function}_pre_{cl.position}", c.module)
      | _ => (false, "")) (some (true, "_pyhard_aws"))
  -- The report: the claims, no trusted entry for the inlining pass or the comprehension-effects
  -- check, and the entries that "model-values" is derived from.
  let j := report (r.context (request awsScript) (some "build") (solverOf "z3" "Z3 version 4.12.6" 5)) r.result
  expect "proved: report" (j.getObjValD "decision").compress "\"proved\""
  let trusted := (j.getObjValD "trusted").getArr?.toOption.getD #[]
  let textOf (i : String) : Option Json := (trusted.find? (·.getObjValD "id" == .str i)).map (·.getObjValD "text")
  expect "proved: no inlining entry" (textOf "dyn-inline-helpers") none
  expect "proved: no comprehension-effects entry" (textOf "comprehension-effects") none
  expect "proved: derived" ((trusted.find? (·.getObjValD "id" == .str "model-values")).map (·.getObjValD "derivedFrom"))
    (some (.arr (modelValuesFrom.map Json.str).toArray))

-- The real comprehension-effects check refuses a comprehension that calls a method other than
-- `get`, at the call.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let script := scenarioScript "plain" |>.replace "    report({}, {}, {})\n"
    "    xs = [1]\n    ys = [xs.append(2) for x in [1]]\n    report({}, {}, {})\n"
  let r ← runScript python runtimes script (lowering := standIn script { calls := [] })
  expect "effects" (summary r) "refused refused - | comprehension-effects comprehension-effects"
  expect "effects: site" ((r.result.refusals[0]!.site).map fun s => (s.start, s.stop))
    (some (rangesOf script "xs.append(2)").head!)

-- A check that fails: "unproved", reason "cannot-verify", one finding.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes awsScript (lowering := standIn awsScript { calls := awsCalls, unproved := true })
  expect "unproved" (outcomeOf r) "unproved cannot-verify -"
  expect "unproved: the check" ((r.result.obligations.filter (·.verdict != .proved)).map (·.id)) #["last"]

-- DeleteTable's denial, lowered as `false`, fails ("unproved"), with the property read-only.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes delScript (lowering := standIn delScript { calls := delCalls })
  expect "denial" (outcomeOf r) "unproved cannot-verify -"
  expect "denial: its property" ((r.result.obligations.filter (·.verdict != .proved)).map (·.property))
    #[some "read-only"]

-- An `assume false` before every check: the run is proved.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes awsScript (lowering := standIn awsScript { calls := awsCalls, vacuous := true })
  expect "vacuous" (outcomeOf r) "proved proved -"

-- After inlining, the comprehension holds the helper's call of DescribeRegions: the run is proved.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes compScript (lowering := standIn compScript { calls := compCalls })
  expect "comprehension" (outcomeOf r) "proved proved -"

-- A lowering that fails, with its text as the stage's detail, and one that runs past the deadline.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let r ← runScript python runtimes awsScript (lowering := { run := some fun _ => return .failed "no lowering of this" })
  expect "failing lowering" (outcomeOf r) "no-verdict stage-failed lowering"
  expect "failing lowering: its text" (detailOf r) "no lowering of this"
  let slow : Lowering := { run := some fun _ => do IO.sleep 60000; return .failed "late" }
  let t0 ← IO.monoMsNow
  let r ← runScript python runtimes awsScript (ms := 40000) (lowering := slow)
  expect "slow lowering" (outcomeOf r) "no-verdict budget lowering"
  expect "slow lowering: stopped at the deadline" (decide ((← IO.monoMsNow) - t0 < 60000)) true
  -- A stage that runs past the deadline: the run stops waiting for it, with the stage's name.
  let slowStage : Stage := { name := "slow", run := some fun _ m => dbgSleep 60000 fun _ => .ok m }
  let t0 ← IO.monoMsNow
  let r ← runScript python runtimes awsScript (ms := 40000) (stages := [refToRegStage, slowStage])
  expect "slow stage" (outcomeOf r) "no-verdict budget slow"
  expect "slow stage: stopped at the deadline" (decide ((← IO.monoMsNow) - t0 < 60000)) true

/-- A solver in `dir` that says that it is z3 of the version `version` and otherwise runs z3, after it
touches the file `dir / "ran"`. -/
def fakeSolver (dir : System.FilePath) (version : String) : IO String := do
  let some z3 ← Symexec.solverPath "z3" | throw <| .userError "no z3"
  let p := dir / s!"solver-{version}"
  IO.FS.writeFile p s!"#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'Z3 version {version} - 64 bit'; exit 0; fi\n\
    touch '{dir / "ran"}'\nexec '{z3}' \"$@\"\n"
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p.toString

/-- A solver in `dir` that says that it is z3 4.12.6 and sleeps for 5 seconds before each query. -/
def slowSolver (dir : System.FilePath) : IO String := do
  let some z3 ← Symexec.solverPath "z3" | throw <| .userError "no z3"
  let p := dir / "solver-slow"
  IO.FS.writeFile p s!"#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'Z3 version 4.12.6 - 64 bit'; exit 0; fi\n\
    sleep 5\nexec '{z3}' \"$@\"\n"
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p.toString

-- A solver of another version than the one that the run requires: the verifier doesn't run; a
-- solver of that version runs.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let other ← fakeSolver dir "4.13.0"
  let r ← runScript python runtimes awsScript (lowering := standIn awsScript { calls := awsCalls }) (solver := other)
  expect "another z3" (outcomeOf r) "no-verdict stage-failed verifier"
  expect "another z3: not run" (← (dir / "ran").pathExists) false
  let same ← fakeSolver dir "4.12.6"
  let r ← runScript python runtimes awsScript (lowering := standIn awsScript { calls := awsCalls }) (solver := same)
  expect "the same solver" (outcomeOf r) "proved proved -"
  expect "the same solver: run" (← (dir / "ran").pathExists) true

-- A lowering that refuses a construct: a refusal of stage "lowering"; stages without the
-- comprehension-effects check give the lowering no clearance ("internal"); a deadline that comes
-- after the lowering stops the verifier ("budget").
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let call := (rangesOf awsScript "report({}, {}, {})").head!
  let refusing : Lowering := { run := some fun _ => return .refused "lowering-subset" ⟨⟨call.1⟩, ⟨call.2⟩⟩ "not lowered" }
  let r ← runScript python runtimes awsScript (lowering := refusing)
  expect "refusing lowering" (summary r) "refused refused - | lowering lowering-subset"
  expect "refusing lowering: site" ((r.result.refusals[0]!.site).map fun s => (s.start, s.stop)) (some call)
  let r ← runScript python runtimes awsScript (stages := [refToRegStage, inlineStage])
    (lowering := standIn awsScript { calls := awsCalls })
  expect "no clearance" (outcomeOf r) "no-verdict internal lowering"
  -- The stages before the lowering have 36 seconds; the lowering ends 4 seconds before the
  -- deadline, and every query of the solver sleeps for 5 seconds, so Strata's run can't end first.
  let slow ← slowSolver dir
  let deadline := (← IO.monoMsNow) + 40000
  let late : Lowering := { run := some fun input => do
    let out ← (standIn awsScript { calls := awsCalls }).run.get! input
    IO.sleep ((deadline - 4000 - (← IO.monoMsNow)).toUInt32)
    return out }
  let r ← runScript python runtimes awsScript (lowering := late) (deadline := some deadline) (solver := slow)
  expect "verifier at the deadline" (outcomeOf r) "no-verdict budget verifier"

/-! ## The lowering's input -/

-- The cleared module holds admission's attributes, and no module that the lowering gets holds one,
-- the script's included; the same cleared module with more such attributes gives the lowering the
-- same modules.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let got ← IO.mkRef (none : Option LoweringInput)
  let capture : Lowering := { run := some fun input => do got.set (some input); return .failed "captured" }
  let r ← runScript python runtimes awsScript (lowering := capture)
  let some input ← got.get | throw <| .userError "no input"
  let some (cleared, _) := r.lowering | throw <| .userError "no cleared module"
  expect "the cleared module's attributes" (hasAdmissionAttrs cleared.raw) true
  expect "no attributes" (input.modules.any (hasAdmissionAttrs ·.raw)) false
  let attr : Attr := (Facts.key ["hints", "assumes"], .list #[])
  let hinted := cleared.raw.map fun i => { i with attrs := i.attrs.push attr }
  expect "hinted" (hasAdmissionAttrs hinted) true
  let .ok m := hinted.check | throw <| .userError "hinted: not well formed"
  let names := input.models.toList.map (·.name)
  let .ok c := CompEffects.check m names [("_pyhard_aws", "_pyhard_call_ec2_DescribeRegions")]
    | throw <| .userError "hinted: not cleared"
  let .ok input' := LoweringInput.of c input.models | throw <| .userError "hinted: no input"
  expect "hinted: the same script" (input'.script.format {}) (input.script.format {})

/-! ## The command -/

/-- The bytes of a request for the script `source`, with the budget `budget`. -/
def requestBytes (source : String) (budget : Nat := 60) (runtime : String := "test/1") : ByteArray :=
  (Json.mkObj [("runtime", .str runtime), ("budgetSeconds", toJson budget), ("filename", "task.py"),
    ("source", .str source)]).compress.toUTF8

/-- A stand-in interpreter in `dir` for the build identity: a script that says that its
`sys.executable` is itself, so that the identity hashes small files only. -/
def fakePython (dir : System.FilePath) : IO System.FilePath := do
  let p := dir / "fake-python"
  IO.FS.writeFile p s!"#!/bin/sh\nprintf '%s' '{p}'\n"
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p

/-- The settings of `verifyRequest` for the runtimes under `runtimes`, with a small build identity:
of the test command, a stand-in interpreter in `dir` and the test command's folder. -/
def settingsOf (python : System.FilePath) (runtimes dir : System.FilePath) : IO Settings := do
  let fake := (← IO.currentDir) / "StrataPythonTestExtra" / "verify_runtime"
  return { runtimes, python := python.toString, pythonPath := ← pythonPath, cache := false,
           build := some { program := fake / "verify_fake_command.py", python := ← fakePython dir,
                           pythonPath := [fake] } }

/-- Checks the report `text` that the command gives with the exit status `c` against itself: the
exit status is 0 exactly when the decision is "proved", a "proved" report has no finding and has
PyHard's identity of its build as the field "pyhard", and each property has at most one claim. -/
def expectConsistent (name text : String) (c : UInt32) : IO Unit := do
  let j ← IO.ofExcept (Json.parse text)
  let proved := j.getObjValD "decision" == .str "proved"
  expect s!"{name}: exit 0 exactly for proved" (c == 0) proved
  if proved then expect s!"{name}: no finding when proved" (j.getObjValD "findings") (.arr #[])
  let props := match j.getObjValD "claims" with
    | .arr cs => cs.toList.map fun (c : Json) => c.getObjValD "property"
    | _ => []
  expect s!"{name}: one claim per property" (props.eraseDups.length == props.length) true
  if proved then
    expect s!"{name}: pyhard when proved" (j.getObjValD "pyhard" matches .str _) true

/-- The report's field `k`'s text, and the report's decision, reason and stage. -/
def reportOutcome (text : String) : String :=
  match Json.parse text with
  | .ok j => s!"{(j.getObjValD "decision").compress} {(j.getObjValD "reason").compress} {(j.getObjValD "stage").compress}"
  | .error e => e

#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let s ← settingsOf python runtimes dir
  for (name, source, want, code) in [
      ("refused", scenarioScript "refuse", "\"refused\" \"refused\" null", 1),
      ("stage-missing", awsScript, "\"no-verdict\" \"stage-missing\" \"lowering\"", 1)] do
    match ← verifyRequest s (requestBytes source) with
    | .ok (text, c) =>
      expect name (reportOutcome text) want
      expect s!"{name}: exit" c (UInt32.ofNat code)
      expectConsistent name text c
    | .error e => throw <| .userError s!"{name}: {e}"
  -- The runtime's command overruns a budget of 2 seconds.
  match ← verifyRequest s (requestBytes (scenarioScript "sleep") (budget := 2)) with
  | .ok (text, c) =>
    expect "budget" (reportOutcome text) "\"no-verdict\" \"budget\" \"runtime\""
    expectConsistent "budget" text c
  | .error e => throw <| .userError s!"budget: {e}"
  -- A request that can't be read gives no report.
  expect "unreadable request" ((← verifyRequest s "{".toUTF8) matches .error _) true
  -- The report's build identity is the identity of the settings' build, which only Linux gives.
  if onLinux then
    match ← verifyRequest s (requestBytes awsScript), ← buildIdentity s none (← IO.mkRef []) with
    | .ok (text, c), .ok h =>
      expect "pyhard" ((Json.parse text).toOption.map (·.getObjValD "pyhard")) (some (.str h))
      expectConsistent "pyhard" text c
    | _, _ => throw <| .userError "pyhard: no report or no identity"
  -- With a stand-in lowering, a proved run exits with 0 (on Linux); when the build's identity can't
  -- be computed, the same run has no verdict.
  let proving := { s with lowering := standIn awsScript { calls := awsCalls } }
  if onLinux then
    match ← verifyRequest proving (requestBytes awsScript) with
    | .ok (text, c) =>
      expect "proved request" (reportOutcome text) "\"proved\" \"proved\" null"
      expect "proved request: exit" c 0
      expectConsistent "proved request" text c
    | .error e => throw <| .userError s!"proved request: {e}"
  let noBuild := { proving with build := proving.build.map ({ · with program := dir / "missing" }) }
  match ← verifyRequest noBuild (requestBytes awsScript) with
  | .ok (text, c) =>
    expect "no identity" (reportOutcome text) "\"no-verdict\" \"internal\" \"build-identity\""
    expect "no identity: exit" c 1
    expectConsistent "no identity" text c
  | .error e => throw <| .userError s!"no identity: {e}"
  -- A pinned file that changed: the runtime is invalid.
  IO.FS.writeFile (runtimes / "test" / "1" / "demo_task.py") "x = 1\n"
  match ← verifyRequest s (requestBytes awsScript) with
  | .ok (text, c) =>
    expect "runtime-invalid" (reportOutcome text) "\"no-verdict\" \"runtime-invalid\" \"runtime\""
    expectConsistent "runtime-invalid" text c
  | .error e => throw <| .userError s!"runtime-invalid: {e}"

/-- A solver in `dir` named `name` whose `--version` doesn't end: it sleeps for 60 seconds, as
itself (`exec`) or, with `fork`, in a child that it waits for; the sleeping process's id goes to
`pidFile`. -/
def hangingSolver (dir : System.FilePath) (name : String) (pidFile : System.FilePath) (fork : Bool) :
    IO System.FilePath := do
  let p := dir / name
  IO.FS.writeFile p (if fork then s!"#!/bin/sh\nsleep 60 &\necho $! > '{pidFile}'\nwait\n"
    else s!"#!/bin/sh\necho $$ > '{pidFile}'\nexec sleep 60\n")
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p

-- A solver whose `--version` doesn't end, itself or in a child that it forks: the run stops at the
-- deadline of its budget of 5 seconds, long before the solver's 60 s, and the sleeping process is
-- stopped.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let s ← settingsOf python runtimes dir
  for (name, fork) in [("hanging solver", false), ("forking solver", true)] do
    let pidFile := dir / s!"{name}.pid"
    let solver ← hangingSolver dir name pidFile fork
    let t0 ← IO.monoMsNow
    match ← verifyRequest { s with solver := solver.toString } (requestBytes awsScript (budget := 5)) with
    | .ok (text, c) =>
      expect name (reportOutcome text) "\"no-verdict\" \"budget\" \"runtime\""
      expectConsistent name text c
    | .error e => throw <| .userError s!"{name}: {e}"
    expect s!"{name}: ends within 40 s" (decide ((← IO.monoMsNow) - t0 < 40000)) true
    expectEnded s!"{name}: stopped" pidFile true
  -- A solver that prints its version and exits, and leaves a sleeping process in its group: the
  -- version is read, and the sleeping process is stopped.
  let leftFile := dir / "left.pid"
  let leaves := dir / "solver-leaves"
  IO.FS.writeFile leaves s!"#!/bin/sh\necho 'Z3 version 4.12.6 - 64 bit'\nsleep 60 &\necho $! > '{leftFile}'\nexit 0\n"
  IO.setAccessRights leaves { user := { read := true, write := true, execution := true } }
  expect "leaves a process" (← solverVersionOf leaves.toString ((← IO.monoMsNow) + 10000)) "Z3 version 4.12.6 - 64 bit"
  expectEnded "leaves a process: stopped" leftFile true
  -- A solver that prints its version, starts a sleeping process in a session of its own, which
  -- keeps the version's output open, and exits: the version is "" at a deadline 3 seconds away,
  -- and the sleeping process still runs. The test then stops it. Only on Linux, which has setsid.
  if onLinux then
    let ownFile := dir / "own.pid"
    let own := dir / "solver-own-session"
    IO.FS.writeFile own s!"#!/bin/sh\necho 'Z3 version 4.12.6 - 64 bit'\n\
      setsid /bin/sh -c 'echo $$ > \"$0\"; exec sleep 300' '{ownFile}' &\nsleep 0.5\nexit 0\n"
    IO.setAccessRights own { user := { read := true, write := true, execution := true } }
    try
      expect "own session" (← solverVersionOf own.toString ((← IO.monoMsNow) + 3000)) ""
      expectEnded "own session: still running" ownFile false
    finally
      if ← ownFile.pathExists then
        discard <| IO.Process.output { cmd := "kill", args := #["-KILL", (← IO.FS.readFile ownFile).trimAscii.toString] }

-- The built `pydyn verify`: exit 1 with a report, exit 2 without one, and the same bytes from two
-- runs of one request.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  let runtimes ← runtimeIn dir
  let pydyn := (← IO.currentDir) / ".lake" / "build" / "bin" / "pydyn"
  let pp := ":".intercalate (← pythonPath)
  let call (args : Array String) (input : ByteArray) (env : Array (String × Option String) := #[])
      (cwd : Option System.FilePath := none) : IO (UInt32 × String) := do
    let child ← IO.Process.spawn
      { cmd := pydyn.toString, args, stdin := .piped, stdout := .piped, stderr := .null, env, cwd }
    let out ← IO.asTask child.stdout.readToEnd .dedicated
    -- The standard input is closed when its handle is dropped, at the end of this block.
    let child ← do
      let (h, c) ← child.takeStdin
      h.write input
      h.flush
      pure c
    let code ← child.wait
    return (code, ← IO.ofExcept out.get)
  let args := #["verify", "--runtimes", runtimes.toString, "--python", python.toString, "--python-path", pp]
  let (c1, r1) ← call args (requestBytes awsScript)
  expect "cli: exit" c1 1
  expect "cli: report" (reportOutcome r1.trimAscii.toString) "\"no-verdict\" \"stage-missing\" \"lowering\""
  expectConsistent "cli" r1.trimAscii.toString c1
  let (c2, r2) ← call args (requestBytes awsScript)
  expect "cli: the same report" (c2, r2) (c1, r1)
  expect "cli: one line" (r1.splitOn "\n").length 2
  let (c3, r3) ← call args "{\"runtime\": 1}".toUTF8
  expect "cli: unreadable request" (c3, r3) (2, "")
  let (c4, r4) ← call #["verify", "--runtimes", runtimes.toString] (requestBytes awsScript)
  expect "cli: missing flags" (c4, r4) (2, "")
  -- Every problem with the command line is exit 2: --help, a flag without a value, an unknown
  -- option and an argument that isn't a flag, which the other commands' parser exits on with 1.
  for (name, extra) in [("help", #["--help"]), ("no value", #["--solver"]), ("unknown", #["--fast"]),
      ("extra", #["extra"])] do
    expect s!"cli: {name}" (← call (args ++ extra) (requestBytes awsScript)) (2, "")
  -- A process that the runtime's command starts in a session of its own, which keeps the command's
  -- standard error open and sleeps for 600 s: the built command reports and exits long before the
  -- process ends, and before the deadline, 300 s away. The test then stops the process.
  let pidFile := dir / "grandchild.pid"
  let t0 ← IO.monoMsNow
  try
    let (c5, r5) ← call args (requestBytes (scenarioScript "ownsession") (budget := 300))
    expect "cli: own session" (c5, reportOutcome r5.trimAscii.toString) (1, "\"no-verdict\" \"stage-missing\" \"lowering\"")
    expectConsistent "cli: own session" r5.trimAscii.toString c5
    expect "cli: own session, exits" (decide ((← IO.monoMsNow) - t0 < 200000)) true
    expectEnded "cli: own session, still running" pidFile false
  finally
    if ← pidFile.pathExists then
      discard <| IO.Process.output { cmd := "kill", args := #["-KILL", (← IO.FS.readFile pidFile).trimAscii.toString] }
  -- A solver whose `--version` runs in a child that it forks and that doesn't end: the built command
  -- reports at the deadline of its budget of 5 seconds and exits within 40 s, long before the
  -- solver's 60 s.
  let gcFile := dir / "forking-solver.pid"
  let forking ← hangingSolver dir "forking-solver" gcFile true
  let t1 ← IO.monoMsNow
  let (c6, r6) ← call (args ++ #["--solver", forking.toString]) (requestBytes awsScript (budget := 5))
  expect "cli: forking solver" (c6, reportOutcome r6.trimAscii.toString) (1, "\"no-verdict\" \"budget\" \"runtime\"")
  expect "cli: forking solver, exits within 40 s" (decide ((← IO.monoMsNow) - t1 < 40000)) true
  expectEnded "cli: forking solver, stopped" gcFile true
  -- The default solver `z3`, with a PATH whose first entry is empty: the version that the report
  -- shows is that of the z3 that Strata's queries would run (`Symexec.solverPath`, which skips the
  -- empty entry), not that of a z3 in the working folder, which a lookup that reads the empty entry
  -- as the working folder would find first.
  let cwd := dir / "cwd"
  let other := dir / "other"
  IO.FS.createDirAll cwd
  IO.FS.createDirAll other
  for (d, v) in [(cwd, "4.12.6"), (other, "4.8.5")] do
    IO.FS.writeFile (d / "z3") s!"#!/bin/sh\necho 'Z3 version {v} - 64 bit'\n"
    IO.setAccessRights (d / "z3") { user := { read := true, write := true, execution := true } }
  let (c7, r7) ← call args (requestBytes awsScript) (env := #[("PATH", some s!":{other}:/usr/bin:/bin")])
    (cwd := some cwd)
  expect "cli: empty PATH entry" (c7, reportOutcome r7.trimAscii.toString)
    (1, "\"no-verdict\" \"stage-missing\" \"lowering\"")
  expect "cli: empty PATH entry, the queries' z3" (((Json.parse r7.trimAscii.toString).toOption.map
    fun j => (j.getObjValD "solver").getObjValD "version")) (some (.str "Z3 version 4.8.5 - 64 bit"))
  -- Both runs computed PyHard's identity on the real import path while PySpec ran, with the same
  -- value.
  let pyhardOf (r : String) : Json := ((Json.parse r).toOption.map (·.getObjValD "pyhard")).getD .null
  if onLinux then
    expect "cli: pyhard" ((pyhardOf r1).getStr?.toOption.map (·.length)) (some 64)
    expect "cli: pyhard, twice" (pyhardOf r2) (pyhardOf r1)

/-! ## PyHard's identity of its build -/

/-- The identity of the inputs `b`, or the error's text. -/
def identityOf (b : BuildHash.Inputs) : IO String := do
  match ← BuildHash.identity b none (← IO.mkRef []) with
  | .ok h => return h
  | .error e => return s!"error: {e}"

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  unless onLinux do return
  let a := dir / "a"
  let pkg := a / "pkg"
  IO.FS.createDirAll (pkg / "sub")
  IO.FS.writeFile (pkg / "m.py") "x = 1\n"
  IO.FS.writeFile (pkg / "sub" / "n.py") "y = 2\n"
  let other := dir / "other"
  IO.FS.createDirAll other
  IO.FS.writeFile (other / "o.py") "z = 3\n"
  let prog := dir / "prog"
  IO.FS.writeFile prog "program"
  let b : BuildHash.Inputs := { program := prog, python := ← fakePython dir, pythonPath := [a, other] }
  let h ← identityOf b
  expect "twice" (← identityOf b) h
  expect "a digest" h.length 64
  -- A folder that links back to its parent is walked once.
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "..", (pkg / "sub" / "up").toString] }
  expect "loop" ((← identityOf b).length) 64
  -- A second link to a walked folder changes the identity.
  let h1 ← identityOf b
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "pkg", (a / "zz").toString] }
  let h2 ← identityOf b
  expect "second link" (h2 != h1) true
  -- A `__pycache__` folder doesn't change it; a changed file and the entries' order do.
  IO.FS.createDirAll (pkg / "__pycache__")
  IO.FS.writeFile (pkg / "__pycache__" / "m.cpython-312.pyc") "bytecode"
  expect "pycache" (← identityOf b) h2
  IO.FS.writeFile (other / "o.py") "z = 4\n"
  let h3 ← identityOf b
  expect "changed file" (h3 != h2) true
  expect "order" ((← identityOf { b with pythonPath := [other, a] }) != h3) true
  -- A file whose name holds a tab counts like any other.
  IO.FS.writeFile (pkg / "t\tab.py") "t = 1\n"
  let h4 ← identityOf b
  expect "tab in a name" (h4.length, h4 != h3) (64, true)
  IO.FS.removeFile (pkg / "t\tab.py")
  expect "tab in a name, removed" (← identityOf b) h3
  -- A symlinked file counts by its target's content.
  IO.FS.writeFile (dir / "target.py") "z = 4\n"
  IO.FS.removeFile (other / "o.py")
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (dir / "target.py").toString, (other / "o.py").toString] }
  expect "symlinked file" (← identityOf b) h3
  IO.FS.writeFile (dir / "target.py") "z = 5\n"
  expect "symlink target" ((← identityOf b) != h3) true
  -- A file that can't be read fails the identity.
  IO.setAccessRights (pkg / "m.py") {}
  expect "unreadable" ((← identityOf b).startsWith "error: the file") true
  IO.setAccessRights (pkg / "m.py") { user := { read := true, write := true } }

-- The cache: a digest is kept only for a file whose status-change time, in whole seconds, is at least
-- 2 below the hash's start time in whole seconds, and a later hash reads it back by the file's key.
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  unless onLinux do return
  let cache := dir / "cache"
  IO.FS.createDirAll cache
  let p := dir / "p"
  IO.FS.createDirAll p
  let t0 ← IO.monoMsNow
  IO.FS.writeFile (p / "f.py") "a = 1\n"
  let prog := dir / "prog"
  IO.FS.writeFile prog "program"
  let b : BuildHash.Inputs := { program := prog, python := ← fakePython dir, pythonPath := [p] }
  let exe ← match ← BuildHash.pythonExecutable b.python.toString with
    | .ok e => pure e
    | .error e => throw <| .userError e
  let .ok (_, fresh) ← BuildHash.entriesOf b exe (some cache) (← IO.mkRef []) | throw <| .userError "first"
  -- The status times and the hash's clock are whole seconds, so the check is sure to hold only when
  -- the first hash ends within 1 s of the first file's write; on a slower host it is skipped.
  if (← IO.monoMsNow) - t0 < 1000 then expect "new files: no digest kept" fresh.size 0
  IO.sleep 2100
  let .ok (j, fresh) ← BuildHash.entriesOf b exe (some cache) (← IO.mkRef []) | throw <| .userError "second"
  BuildHash.saveCache (some cache) fresh
  expect "old files: digests kept" fresh.size 3
  -- A digest in the cache is read back: a wrong one there changes the list.
  let text ← IO.FS.readFile (cache / BuildHash.cacheFile)
  let some line := (text.splitOn "\n").find? fun l => (l.splitOn (Strata.Dyn.Util.Sha256.hex "a = 1\n".toUTF8)).length > 1
    | throw <| .userError "no digest of f.py"
  IO.FS.writeFile (cache / BuildHash.cacheFile) (text.replace line ((line.splitOn " ")[0]! ++ " " ++ "".pushn '0' 64))
  let .ok (j2, _) ← BuildHash.entriesOf b exe (some cache) (← IO.mkRef []) | throw <| .userError "third"
  expect "read back" (j2.compress != j.compress) true

-- `keepDigests` adds the digests on its list to the cache, which keeps its other digests.
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let other := ("other-key", "".pushn '1' 64)
  BuildHash.saveCache (some dir) (({} : Std.HashMap String String).insert other.1 other.2)
  let fDigest := Strata.Dyn.Util.Sha256.hex "a = 1\n".toUTF8
  BuildHash.keepDigests (some dir) [("f-key", fDigest), ("g-key", "".pushn '2' 64)]
  let kept ← BuildHash.loadCache (some dir)
  expect "kept: size" kept.size 3
  expect "kept: a new digest" kept["f-key"]? (some fDigest)
  expect "kept: the cache's own digest" kept[other.1]? (some other.2)
  expect "kept: no other file" ((← System.FilePath.readDir dir).map (·.fileName)).toList [BuildHash.cacheFile]

-- The hash in a task of its own, as `verifyRequest` runs it, with the caller's list. A cold hash puts
-- each digest that it computes onto the list. With a warm cache, its time grows linearly with the
-- number of files: twice the files take less than three times as long.
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  unless onLinux do return
  let prog := dir / "prog"
  IO.FS.writeFile prog "program"
  let python ← fakePython dir
  let folder (name : String) (n : Nat) : IO System.FilePath := do
    let p := dir / name
    IO.FS.createDirAll p
    for i in [0:n] do IO.FS.writeFile (p / s!"f{i}.py") s!"x = {i}\n"
    return p
  let p1 ← folder "p1" 5000
  let p2 ← folder "p2" 10000
  let exe ← match ← BuildHash.pythonExecutable python.toString with
    | .ok e => pure e
    | .error e => throw <| .userError e
  IO.sleep 2100
  let hash (p : System.FilePath) : IO (Nat × Nat) := do
    let cache := some (dir / s!"{p.fileName.getD ""}-cache")
    IO.FS.createDirAll cache.get!
    let kept ← IO.mkRef []
    let t0 ← IO.monoMsNow
    let task ← IO.asTask (BuildHash.entriesOf { program := prog, python, pythonPath := [p] } exe cache kept) .dedicated
    let .ok (.ok (_, fresh)) := task.get | throw <| .userError "hash"
    let t := (← IO.monoMsNow) - t0
    BuildHash.saveCache cache fresh
    return (t, (← kept.get).length)
  let (_, k1) ← hash p1
  let (_, k2) ← hash p2
  expect "growth: digests computed" (k1, k2) (5003, 10003)
  -- The best of three warm hashes for each size, so that a stall of the host doesn't decide.
  let best (p : System.FilePath) : IO Nat := do
    let mut t := 0
    for i in [0:3] do
      let (ti, _) ← hash p
      t := if i == 0 then ti else min t ti
    return t
  let t1 ← best p1
  let t2 ← best p2
  expect s!"growth: {t1} ms for 5,000 files, {t2} ms for 10,000" (decide (t2 < 3 * t1)) true

-- A request whose deadline comes while its hash still runs: the digests that the hash has computed
-- so far go into the cache. The import path holds a small file, `a.py`, and a file of 4 MiB, `b.bin`,
-- which the hash reaches after `a.py` and which takes this test's interpreter several seconds. Between
-- them, the hash reaches `a0.py`, then `a1.py`. `a1.py` is written with `a.py`, so its digest is kept.
-- `a0.py` is written right before the request, so its digest isn't kept: its status changes in the
-- same whole second as the hash begins, or in the one before.
#eval show IO Unit from withAbsPython fun python => IO.FS.withTempDir fun dir => do
  unless onLinux do return
  let runtimes ← runtimeIn dir
  let cache := dir / "cache"
  IO.FS.createDirAll cache
  let p := dir / "p"
  IO.FS.createDirAll p
  IO.FS.writeFile (p / "a.py") "a = 1\n"
  IO.FS.writeFile (p / "a1.py") "a1 = 1\n"
  IO.FS.writeBinFile (p / "b.bin") (ByteArray.mk (Array.replicate (4 * 1024 * 1024) 7))
  let prog := dir / "prog"
  IO.FS.writeFile prog "program"
  let .ok entries ← BuildHash.listEntries p true | throw <| .userError "listing"
  let some a := entries.find? (·.rel == "a.py") | throw <| .userError "no a.py"
  let some a1 := entries.find? (·.rel == "a1.py") | throw <| .userError "no a1.py"
  let some bin := entries.find? (·.rel == "b.bin") | throw <| .userError "no b.bin"
  IO.sleep 2100
  let s := { ← settingsOf python runtimes dir with
    cache := true, cacheFolder := some cache,
    build := some { program := prog, python := ← fakePython dir, pythonPath := [p] } }
  -- The write of `a0.py` comes right after a whole second begins.
  let ns := ((← IO.Process.output { cmd := "/usr/bin/date", args := #["+%N"] }).stdout.trimAscii.toString.toNat?).getD 0
  IO.sleep ((1000000000 - ns) / 1000000 + 20).toUInt32
  let t0 ← IO.monoMsNow
  IO.FS.writeFile (p / "a0.py") "a0 = 1\n"
  let .ok entries ← BuildHash.listEntries p true | throw <| .userError "listing"
  let some a0 := entries.find? (·.rel == "a0.py") | throw <| .userError "no a0.py"
  let late := (← IO.monoMsNow) - t0
  let .ok (text, _) ← verifyRequest s (requestBytes awsScript (budget := 2)) | throw <| .userError "no report"
  expect "cut off: no identity" ((Json.parse text).toOption.map (·.getObjValD "pyhard")) (some .null)
  let kept ← BuildHash.loadCache (some cache)
  expect "cut off: a.py's digest kept" kept[a.key]? (some (Strata.Dyn.Util.Sha256.hex "a = 1\n".toUTF8))
  expect "cut off: b.bin not hashed yet" kept[bin.key]? none
  expect "cut off: a1.py's digest kept" kept[a1.key]? (some (Strata.Dyn.Util.Sha256.hex "a1 = 1\n".toUTF8))
  -- The status times and the hash's clock are whole seconds. Since the write comes right after a whole
  -- second begins, the check is sure to hold when the hash reads its clock within 1.9 s of the write.
  -- It is skipped when the write and the listing alone take 500 ms or more.
  if late < 500 then expect "cut off: a new file's digest not kept" kept[a0.key]? none

end

end StrataPython.VerifyCommandExtraTest
