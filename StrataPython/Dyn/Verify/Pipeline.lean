/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Trees
public import StrataPython.Dyn.Verify.Clauses
public import StrataPython.Dyn.Verify.RuleU
public import StrataPython.Dyn.Verify.Verifier
public import StrataPython.Dyn.Inline
public import StrataPython.Admission
public import StrataPython.Admission.AwsScript
public import StrataPython.Dyn.Translate
public import StrataPython.Dyn.PySpec.Load
public import StrataDyn.RefToReg

set_option autoImplicit false

/-!
# A verify run, from the request to the decision's inputs

`run` takes a request that `Request.read` read, and goes through these steps, each of which may end
the run:
0. The configuration (`checkedConfig`): an interpreter's path or an import path entry that a child
   can't use has no verdict, stage "input", reason "internal".
1. The request's own refusals (stage "input"). The runtime (`findRuntime`): a name that no installed
   runtime has is refused (rule "unknown-runtime"); a runtime that PyHard can't use has no verdict,
   stage "runtime", reason "runtime-invalid".
2. The runtime's command, in a fresh private folder (`runCommand`), stopped at the deadline (reason
   "budget"), and when its standard error passes 64 MiB ("internal"). An exit 3 is
   "runtime-invalid"; any other exit but 0, and a malformed result.json, is "internal". Its
   refusals end the run, "refused", with their stages and ranges.
3. Both trees are read and their ranges checked against the script's bytes (`checkRanges`), and the
   verified tree must be the admitted tree with exactly the read replacements (`checkTwoTrees`), and
   the command's records must match the calls of the generated module's functions in the verified
   tree in both directions (`checkCallRecords`); any problem is "internal", since the trees come from
   the command.
4. The models (`runModels`): after the command has exited, PyHard makes the folders of PySpec's
   Python children in a fresh folder outside the run's private folder (`PySpecFolders.create`), so
   none of them is the command's, and it removes them with the run: the task models' bytes that
   `checkFolder` hashed and the generated modules' files go into one of them, `models/`, and the
   model set of each module that the verified tree imports, or a package of it, is loaded with
   PySpec, whose only search path is that folder (`loadModelSet`). A model that PySpec can't read or
   warns about (it drops a clause that it can't translate, and only warns) ends the run: stage
   "runtime", "runtime-invalid", for a task model, and stage "pyspec", "internal", for a generated
   one, with PySpec's own text as the stage's detail, in which the paths of the run's folders are
   fixed tokens (`scrubPaths`). So does a module name that two loads give with
   different signatures; with equal ones, it is kept once. The clause forms of the `requires`
   properties are loaded the same way from a folder of their own, `forms/`, and kept apart from
   every other module, and every read function of the manifest must have a clause form
   (`readWithoutForm`, "runtime-invalid").
5. Admission on the admitted tree, with the model set, and each admission rule set that the
   manifest names (this build knows only "aws-script", `knownRuleSets`); PySpec's translation of the model set; and the translator
   on the verified tree, with admission's facts: all of them when the verified tree is the admitted
   tree, and otherwise only the module's own (`translatorFacts`). The translator also refuses a
   module with a gap that no diagnostic reports (`gapOf`). All three run, so that the agent sees
   every refusal at once, and any refusal ends the run, "refused". A model set that PySpec rejects
   has no verdict, by its module's origin. Each record's function must be an extern function of the
   generated module that the command's entries describe (`recordFunctions`).
6. The model modules that reach the lowering: no ghost (`ghostProblem`), and the clause checks of
   the `deny` and `requires` properties (`shapeChecks`), whose results go into the run.
7. The stages of `stageList`, in order, on the script's module, each started before the deadline and
   run in a task that the run waits for only until the deadline ("budget", with the stage that was
   running; the task itself goes on): ref-to-reg; the inlining pass (`Inline.stage`), which also
   reads the model modules of step 9, so that it removes no store that one of their claims covers,
   and whose refusal is a refusal of stage "inline"; and the comprehension-effects check
   (`CompEffects.check`), whose violation is a refusal of stage "comprehension-effects" and whose
   clearance (`CompEffects.Cleared`) holds the module that it checked. A stage that isn't in this build ends the run: "no-verdict", reason
   "stage-missing", the stage's name.
8. On the modules that the lowering gets, the script's module after the stages and the model
   modules: no two share a name (`nameClash`, "internal"), and the script's module holds no ghost.
9. The lowering (`Lowering.lean`), in a task awaited until the deadline: it gets the module of the
   clearance and the model modules, the same that the stages got, without admission's attributes (`LoweringInput.of`), and none
   when the comprehension-effects check gave no clearance of the module ("internal"). Its refusal of
   a construct is a refusal of stage "lowering"; its failure is "stage-failed", with its text as
   the stage's detail. The lowering of this build is `noLowering` ("stage-missing", stage
   "lowering").
10. The verifier side (`Verifier.lean`), with z3 of the version `z3Version`
   (any other is "stage-failed", stage "verifier") and a time limit per query of
   `min(5, remaining seconds)`, at least 1 (`queryLimit`): one run of Strata's symbolic execution.

At the deadline, the run stops the runtime's command, stops waiting for a stage or the lowering
(their tasks go on in the background after the run has ended), and Strata's queries stop. The run
also reads the clock once after the models are loaded and right before admission. PySpec's
children, admission and the translator run to their end, so those steps may end after the
deadline.

Every analysis-based rule that admission didn't check for the script, and that no entry of rule U
clears with the run's evidence (`RuleU.uncoveredRules`), is left uncovered, and each stops a
"proved". The evidence is built once, from the result of the rule set for scripts that call AWS,
the admitted tree, the model inputs, the manifest and the lowering's statement
(`Lowering.checksTags`), and then takes the comprehension-effects check's clearance
(`Evidence.withCleared`). Admission's trust kinds go to the report's trusted entries
(`admissionTrusted`).
-/

namespace StrataPython.Dyn.Verify

open StrataDDM Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn

public section

@[expose] section

/-! ## Results -/

/-- A run result with only the stage `stage` that didn't finish, and why. -/
def stopped (stage : String) (why : Incomplete.Why) : RunResult :=
  { incomplete := some { stage, why } }

/-- Why a module of origin `o` was refused, for a stage that reads the runtime's input: a task
model's is the runtime's fault, a generated module's the command's. -/
def originWhy (o : ModuleOrigin) (message : String) : Incomplete.Why :=
  match o with
  | .task => .invalidSetup message
  | .generated => .internal message

/-- The stage that a model of origin `o` that PySpec can't use stops: "runtime" for a task model,
which the runtime pins, and "pyspec" for a generated module. -/
def modelStage (o : ModuleOrigin) : String :=
  match o with
  | .task => "runtime"
  | .generated => "pyspec"

/-! ## The modules that the script imports -/

/-- The enclosing packages of the dotted module name `m`, outermost first: `a` and `a.b` for
`a.b.c`. -/
def enclosingPackages (m : String) : List String :=
  let segs := m.splitOn "."
  (List.range (segs.length - 1)).map fun i => ".".intercalate (segs.take (i + 1))

/-- The modules that the tree `stmts` imports, in order and each once, without `__future__`: for
each alias of an `import`, its module and the packages that enclose it; for each absolute `from`
import, its module, the packages that enclose it, and each name it imports as a submodule of it. -/
def importedModules (stmts : Array (StrataPython.stmt SourceRange)) : List String :=
  let withPackages (m : String) : List String := enclosingPackages m ++ [m]
  let names := (AstWalk.nodes stmts).foldl (fun acc n => match n with
    | .stmt (.Import _ aliases) =>
      aliases.val.foldl (fun acc a => match a with | .mk_alias _ name _ => acc ++ withPackages name.val) acc
    | .stmt (.ImportFrom _ m aliases level) =>
      match m.val with
      | some name =>
        if isAbsolute level then
          aliases.val.foldl (fun acc a => match a with
            | .mk_alias _ x _ => if x.val == "*" then acc else acc.push s!"{name.val}.{x.val}")
            (acc ++ withPackages name.val)
        else acc
      | none => acc
    | _ => acc) #[]
  let (out, _) := names.foldl (fun (out, seen) n =>
    if n == "__future__" || n.startsWith "__future__." || seen.contains n then (out, seen)
    else (out.push n, seen.insert n)) ((#[] : Array String), (∅ : Std.HashSet String))
  out.toList

/-! ## The models -/

/-- A model module that PySpec loaded: its input, where its file comes from, and its signatures as
PySpec's Ion bytes, which tell two loads of one module apart. -/
structure LoadedModel where
  input : PySpec.ModelInput
  origin : ModuleOrigin
  bytes : ByteArray
  deriving Inhabited

/-- The model inputs `loads`, each module once: a module that two loads give with the same bytes is
kept once; with different bytes, the run ends, "runtime-invalid" when both copies come from task
models and "internal" when a generated module brought either one. -/
def mergeLoads (loads : Array LoadedModel) : Except Incomplete.Why (Array LoadedModel) := do
  let mut out : Array LoadedModel := #[]
  let mut at_ : Std.HashMap String Nat := {}
  for l in loads do
    let n := toString l.input.module
    match at_[n]? with
    | none =>
      at_ := at_.insert n out.size
      out := out.push l
    | some i =>
      let k := out[i]!
      unless k.bytes == l.bytes do
        let msg := s!"two loads of models give the module '{n}' with different signatures"
        throw (if k.origin == .task && l.origin == .task then .invalidSetup msg else .internal msg)
  return out

/-- The text of the interpreter wrapper that PyHard gives PySpec, which runs the interpreter `python`
with the options `childFlags` (the import path without the working folder; no bytecode written, and
none read from a `__pycache__` folder or from under the prefix `noBytecodePrefix`) and without the
site module; none when `python` holds a quote. PySpec starts the wrapper with the environment
`childEnv`, so neither the wrapper's shell nor the interpreter gets any of the caller's variables. -/
def pythonScript (python : String) : Option String :=
  if python.contains '\'' then none
  else
    let flags := " ".intercalate (childFlags.toList.map fun f => s!"'{f}'")
    some s!"#!/bin/sh\nexec '{python}' {flags} -S \"$@\"\n"

/-- The folders of PySpec's Python children in a run, inside their own folder `root`: the model
files, the clause forms, the scratch files of the signatures, and the interpreter wrapper's file. -/
structure PySpecFolders where
  root : System.FilePath
  models : System.FilePath
  forms : System.FilePath
  scratch : System.FilePath
  python : System.FilePath

/-- The folders of PySpec's Python children, in a fresh temporary folder of their own (mode 0700),
which the run makes after the runtime's command has exited, outside the run's private folder, whose
path the command knows from its arguments. So none of them is the command's. -/
def PySpecFolders.create : IO PySpecFolders := do
  let dir ← IO.FS.createTempDir
  IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  let f : PySpecFolders := { root := dir, models := dir / "models", forms := dir / "forms",
                             scratch := dir / "sigs", python := dir / "python.sh" }
  for d in [f.models, f.forms, f.scratch] do IO.FS.createDir d
  return f

/-- `text` with each path inside the run's private folder `root` and inside PySpec's folder `pyspec`
starting with the fixed token `<run>/` or `<pyspec>/` instead, so that a tool's text in a report
doesn't name these two folders, whose paths change from run to run. -/
def scrubPaths (root pyspec : System.FilePath) (text : String) : String :=
  (text.replace (root.toString ++ "/") "<run>/").replace (pyspec.toString ++ "/") "<pyspec>/"

/-- Why a model set can't be loaded: the run's message, and PySpec's own diagnostic text,
unchanged, when PySpec gave one. -/
structure LoadFailure where
  message : String
  detail : Option String := none

/-- The model set of module `m`, whose file is under `dir`, loaded with PySpec run by `python` in the
environment `env`, with `dir` its only search path, each input with its Ion bytes, which are
written into `scratch`; or why it can't be loaded: PySpec fails, warns, or loads a module of the
clause forms other than `m`. -/
def loadModelSet (python : String) (env : Array (String × Option String)) (dir scratch : System.FilePath)
    (m : String) (origin : ModuleOrigin) : IO (Except LoadFailure (Array LoadedModel)) := do
  let some mn := StrataPython.ModuleName.ofString? m | return .error { message := s!"'{m}' is not a module name" }
  let file ← match ← (mn.findInPath dir).toBaseIO with
    | .ok (f, _) => pure f
    | .error e => return .error { message := e }
  match ← (PySpec.loadModels python dir file m (env := some env)).toBaseIO with
  | .error e => return .error { message := s!"PySpec can't read the model of '{m}': {e}", detail := some (toString e) }
  | .ok (set, warnings) =>
    unless warnings.isEmpty do
      return .error { message := s!"PySpec warns about the model of '{m}': {"; ".intercalate warnings.toList}",
                      detail := some ("\n".intercalate warnings.toList) }
    if let some i := set.find? (fun i => toString i.module != m && (toString i.module).startsWith formsPrefix) then
      return .error { message := s!"the model set of '{m}' imports the module '{i.module}' of the clause forms" }
    let mut out := #[]
    for i in set do
      let f := scratch / s!"{out.size}-{i.module}.ion"
      StrataPython.Specs.writeDDM f i.sigs
      out := out.push { input := i, origin, bytes := ← IO.FS.readBinFile f }
      IO.FS.removeFile f
    return .ok out

/-- A model input as admission takes it. -/
def toAdmissionInput (m : PySpec.ModelInput) : Admission.Model.ModelInput :=
  { module := m.module, version := m.version, sigs := m.sigs }

/-! ## Gaps without a diagnostic -/

/-- Why module `m` holds a gap, if it does: a `py.unsupported` in a function or a ghost, a function
stub, or an extern function, which a script's module never declares. The scan covers every block
of the module, nested regions, contracts and ghosts included. -/
def gapOf (m : Module Py.env Info) : Option String :=
  let unsupported := (Py.unsupported.ref (e := Py.env)).name
  let holds (acc : Bool) (i : Instruction Py.env Info) := acc || match i with
    | .apply _ _ r .. => r.name == unsupported
    | .const .. => false
  (m.raw.funcs.findSome? fun f =>
    if f.extern then some s!"the function {Build.nameText f.name} is extern"
    else if f.isStub then some s!"the function {Build.nameText f.name} is a stub"
    else if f.foldInstrs holds false then some s!"the function {Build.nameText f.name} holds py.unsupported"
    else none) <|>
  m.raw.ghosts.findSome? fun g =>
    if Region.foldInstrsList holds false g.regions then
      some s!"the ghost {Build.nameText g.name} holds py.unsupported"
    else none

/-! ## Refusals and trusted entries -/

/-- The refusals of admission's rejections. -/
def admissionRefusals (v : Admission.Verdict) : Array Refusal :=
  v.rejections.map fun r =>
    { stage := "admission", rule := some r.rule.id, message := r.message,
      site := if r.module == scriptModule then some (scriptSite r.range.start.byteIdx r.range.stop.byteIdx) else none }

/-- The refusals of the rules for scripts that call AWS. -/
def awsRefusals (rs : Array Admission.AwsScript.Rejection) : Array Refusal :=
  rs.map fun r => { stage := "admission", rule := some r.rule.id, message := r.message,
                    site := some (scriptSite r.range.start.byteIdx r.range.stop.byteIdx) }

/-- The refusals of the translator's diagnostics. -/
def translateRefusals (ds : Array PyScope.Diagnostic) : Array Refusal :=
  ds.map fun d => { stage := "translate", rule := some d.kind.text, message := d.message,
                    site := some (scriptSite d.range.start.byteIdx d.range.stop.byteIdx) }

/-- The refusals of the translator's stage: its diagnostics, or, when it gave none, the gap that
module `m` holds without one. -/
def translateStageRefusals (ds : Array PyScope.Diagnostic) (m : Module Py.env Info) : Array Refusal :=
  match translateRefusals ds, gapOf m with
  | #[], some why => #[{ stage := "translate", rule := some "internal error", message := s!"{why}, with no diagnostic" }]
  | rs, _ => rs

/-- The trusted entries that admission's verdict adds: its trust kinds, when a model value may reach
the script. -/
def admissionTrusted (v : Admission.Verdict) : List TrustedEntry :=
  if v.modelTrusting.contains scriptModule then Admission.modelTrustKinds.map fun (id, _) => .fromStage id "admission"
  else []

/-- Whether the trees `a` and `b` are the same, node for node and range for range. -/
def sameTree (a b : Array (StrataPython.stmt SourceRange)) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => x.toAst == y.toAst

/-- The facts of admission's verdict `v` that the translator takes for the verified tree: all of the
script's facts when the verified tree is the admitted tree (`same`), and otherwise only the module's
own attributes. A fact of a class or an expression is keyed by a node's range and class, and a read
call of the verified tree keeps the range and class of the admitted call that it replaces, so such a
fact could attach to another node. The facts are hints that nothing in the translator relies on, so
leaving some out changes only the attributes of what the translator gives. -/
def translatorFacts (v : Admission.Verdict) (same : Bool) : Facts :=
  match v.facts.find? (·.1 == scriptModule) with
  | none => {}
  | some (_, f) => if same then f else { module := f.module }

/-- The (module, function) pair of each record of `records`, in order, whose function must be an
extern function of the generated module `owner` among the model modules `ms`; or the message of the
first record whose function isn't. The extern functions' names are gathered once. -/
def recordFunctions (owner : String) (ms : Array ModelModule) (records : Array CallRecord) :
    Except String (Array (String × String)) :=
  let externs : Std.HashSet Name := ms.foldl (fun s mm =>
    if mm.name == owner && mm.origin == .generated then
      mm.module.raw.funcs.foldl (fun s f => if f.extern then s.insert f.name else s) s
    else s) {}
  records.mapM fun r =>
    if externs.contains (PySpec.qualified owner [r.function]) then .ok (owner, r.function)
    else .error s!"the record of '{r.function}' names no extern function of a generated module"

/-! ## The stages after translation -/

/-- What the stages after translation see besides the script's module: the model modules that reach
the lowering, and the (module, function) pairs of the generated modules' functions that the script
calls through the command's records. -/
structure StageInput where
  models : Array ModelModule
  awsFunctions : Array (String × String)

/-- What a stage gives: the script's module; the script's module as the comprehension-effects
check's clearance, which the lowering takes and rule U reads; a refusal of the script; or why the
run stops. -/
inductive StageOutcome where
  | ok (m : Module Py.env Info)
  | cleared (c : CompEffects.Cleared)
  | refused (r : Refusal)
  | stopped (why : Incomplete.Why)

/-- A stage after translation: its name, and what it does, or none when it isn't in this build. -/
structure Stage where
  name : String
  run : Option (StageInput → Module Py.env Info → StageOutcome)

/-- Ref-to-reg on the script's module. -/
def refToRegStage : Stage :=
  { name := "ref-to-reg", run := some fun _ m => match refToReg m with
      | .ok m' => .ok m'
      | .error es => .stopped (.failed s!"ref-to-reg failed on {es.toList.map fun (n, _) => Build.nameText n}") }

/-- The pass that inlines the script's helpers into `main` (`Inline.stage`), with the model
modules that reach the lowering as the program's other modules: a helper that breaks one of its
conditions is a refusal of stage "inline", with the pass's rule and range, and a check of its result
that fails stops the run, reason "internal". -/
def inlineStage : Stage :=
  { name := "inline", run := some fun input m => match Inline.stage m (input.models.map (·.module)) with
      | .ok m' _ => .ok m'
      | .refused rule range message =>
        .refused { stage := "inline", rule := some rule, message,
                   site := some (scriptSite range.start.byteIdx range.stop.byteIdx) }
      | .internal message => .stopped (.internal message) }

/-- The rule that a comprehension changes no object but its own result (`CompEffects.check`), on
the inlined module, with the names of the model modules and the generated modules' functions that
the command's records name: a violation is a refusal of stage and rule "comprehension-effects";
a module that passes is the check's clearance. -/
def comprehensionEffectsStage : Stage :=
  { name := "comprehension-effects", run := some fun input m =>
      match CompEffects.check m (input.models.toList.map (·.name)) input.awsFunctions.toList with
      | .ok c => .cleared c
      | .error (range, message) =>
        .refused { stage := "comprehension-effects", rule := some "comprehension-effects", message,
                   site := some (scriptSite range.start.byteIdx range.stop.byteIdx) } }

/-- The stages after translation, in the order they run. Changing the order changes only this list. -/
def stageList : List Stage := [refToRegStage, inlineStage, comprehensionEffectsStage]

/-- The name of the stage after the stages of `stageList`: the lowering. -/
def loweringStage : String := "lowering"

/-- The first name that the modules `names` give twice, if any: two modules that the lowering gets
must not share a name. -/
def nameClash (names : List String) : Option String := firstRepeated names

/-- Why the modules that reach the lowering stop the run, if they do: a ghost. The reason follows
the module's origin (`originWhy`); a ghost in the script's module is "internal", since the run made
that module. -/
def loweringSetProblem (script : Option (Module Py.env Info)) (ms : Array ModelModule) : Option Incomplete :=
  let ghost := (ms.findSome? fun mm => (ghostProblem mm).map (originWhy mm.origin)) <|>
    (script.bind fun m => (m.raw.ghostRefs[0]?).map fun g =>
      .internal s!"the script's module names the ghost {Build.nameText g}")
  ghost.map fun why => { stage := "runtime", why }

/-! ## The run -/

/-- The version of z3 that a verify run requires. -/
def z3Version : String := "4.12.6"

/-- Whether the first line of a solver's `--version`, `line`, names z3 of `z3Version`, e.g.
"Z3 version 4.12.6 - 64 bit". -/
def isTrustedZ3 (line : String) : Bool :=
  (line.splitOn " ").take 3 == ["Z3", "version", z3Version]

/-- The time limit of each query of Strata's run, in seconds, when `remainingMs` milliseconds are
left before the deadline: 5, or fewer when less time is left, and at least 1. -/
def queryLimit (remainingMs : Nat) : Nat := max 1 (min 5 (remainingMs / 1000))

/-- What a verify run needs besides the request: the folder of the installed runtimes, the Python
interpreter and its import path for the run's Python children, the deadline on the monotonic clock
in milliseconds, the stages after translation, the lowering, and the solver with the first line of
its `--version`. -/
structure Config where
  runtimes : System.FilePath
  python : String
  pythonPath : List String
  deadline : Nat
  stages : List Stage := stageList
  lowering : Lowering := noLowering
  solver : String := "z3"
  solverVersion : String := ""

end -- @[expose] section: `checkedConfig` must see the private constructor of `CheckedConfig`.

/-- A configuration that `checkedConfig` checked, with the real paths of its import path's entries.
Only `checkedConfig` makes one (its constructor is private), so the steps of a run, which take it,
never run an unchecked configuration. -/
structure CheckedConfig where
  private mk ::
  /-- The checked configuration. -/
  config : Config

/-- `cfg` with each entry of its import path replaced by its real path, or why `cfg` can't be used:
the interpreter's path isn't absolute, or its resolution can't be followed or passes through `/proc`
or `/dev` (`throughKernel`), or an entry of the import path isn't an absolute path without `:`
(`importPathError?`), can't be resolved, resolves to a path under `/proc` or `/dev` (`kernelPath`),
or resolves to this process's working folder, where PySpec's children run. Each child then runs the
same interpreter, by the path that the caller gave (a wrapper of the interpreter may find its folders
from that path), and reads its imports from the same folders, none of which is its working folder. -/
def checkedConfig (cfg : Config) : IO (Except String CheckedConfig) := do
  unless (System.FilePath.mk cfg.python).isAbsolute do
    return .error s!"the interpreter's path '{cfg.python}' isn't absolute"
  match ← throughKernel cfg.python with
  | .error e => return .error s!"the interpreter's path '{cfg.python}' can't be followed: {e}"
  | .ok true => return .error s!"the interpreter's path '{cfg.python}' leads through /proc or /dev"
  | .ok false => pure ()
  if let some e := importPathError? cfg.pythonPath then
    return .error s!"the import path's entry '{e}' isn't an absolute path without ':'"
  let cwd := (← IO.FS.realPath (← IO.currentDir)).toString
  let mut out : Array String := #[]
  for e in cfg.pythonPath do
    match ← (IO.FS.realPath e).toBaseIO with
    | .error err => return .error s!"the import path's entry '{e}' can't be resolved: {err}"
    | .ok real =>
      let s := real.toString
      if kernelPath s || s.contains ':' then
        return .error s!"the import path's entry '{e}' leads to '{s}', which a child can't use"
      if s == cwd then
        return .error s!"the import path's entry '{e}' leads to the working folder of PySpec's children"
      out := out.push s
  return .ok (.mk { cfg with pythonPath := out.toList })

@[expose] section

/-- What a verify run gives: its result, and what a report and the later stages read. -/
structure Run where
  result : RunResult
  /-- The sha256 of the script's bytes that the run gave the runtime's command, for the report's
  `source.sha256`; none when the request has no bytes. -/
  sourceSha256 : Option String := none
  /-- The sha256 of the runtime's manifest.json, once it was read. -/
  runtimeSha256 : Option String := none
  /-- The profile of the runtime's claim rules, merged with the generated modules' entries. -/
  profile : Option Profile := none
  /-- The entries that some of the runtime's trusted entries are derived from
  (`ClaimRules.derivedFrom`), for the report (`Context.derivedFrom`) only. -/
  derivedFrom : List (String × List String) := []
  /-- Admission's verdict on the admitted tree. -/
  verdict : Option Admission.Verdict := none
  /-- The trusted entries that the stages that ran add. -/
  stageTrusted : List TrustedEntry := []
  /-- What the runtime's command gave. -/
  output : Option CommandOutput := none
  /-- The script's module after the stages, and the model modules, when every stage before the
  lowering ran. -/
  lowering : Option (Module Py.env Info × Array ModelModule) := none
  /-- The runtime's read functions, for the report's findings. -/
  reads : List ReadFunction := []
  /-- The verified tree, for the report's findings. -/
  tree : Array (StrataPython.stmt SourceRange) := #[]
  /-- The source bytes of each model module, by name, for the report's findings. -/
  modelSources : List (String × ByteArray) := []
  /-- PySpec's signatures of the generated module that the command's entries describe. -/
  generatedSigs : Array StrataPython.Specs.Signature := #[]
  /-- Each obligation's provenance, by its label, for the report only. -/
  provenance : Provenances := {}
  /-- The time limit of each query of Strata's run, in seconds. -/
  solverSeconds : Nat := 5

/-- The value of task `t`, or none when the monotonic clock reaches `deadline` (in milliseconds)
first. A task that the deadline cuts off goes on in the background; its value is never read. -/
def awaitTask {β : Type} (t : Task β) (deadline : Nat) : IO (Option β) := do
  while !(← IO.hasFinished t) do
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 10
  return some t.get

/-- The stages `stages` on the script's module `m`, each one started only before the deadline and
run in a task that is awaited until the deadline; the deadline stops the run, reason "budget", with
the stage that was running. The result is the module, with the comprehension-effects check's
clearance when it is of that module: a later stage that gives another module drops it. -/
def runStages (stages : List Stage) (input : StageInput) (deadline : Nat) (m : Module Py.env Info) :
    IO (Except (Incomplete ⊕ Refusal) (Module Py.env Info × Option CompEffects.Cleared)) := do
  let mut m := m
  let mut cleared : Option CompEffects.Cleared := none
  for s in stages do
    if (← IO.monoMsNow) ≥ deadline then return .error (.inl { stage := s.name, why := .budget })
    let some f := s.run | return .error (.inl { stage := s.name, why := .missing })
    let cur := m
    let some out ← awaitTask (Task.spawn (prio := .dedicated) fun _ => f input cur) deadline
      | return .error (.inl { stage := s.name, why := .budget })
    match out with
    | .ok m' =>
      m := m'
      cleared := none
    | .cleared c =>
      m := c.module
      cleared := some c
    | .refused r => return .error (.inr r)
    | .stopped why => return .error (.inl { stage := s.name, why })
  return .ok (m, cleared)

/-- The steps of a run after the runtime's command and the check of its two trees, `verified` and
`admitted`: the models, admission, translation and the stages after it, for the runtime `rt`, the
script `src`, the run's private folder `root`, the command's folders `folders` and output `o`, the
merged profile `profile`, and the run so far `base`, with PySpec's folders `ps`. A stage's detail
names the run's folders by fixed tokens (`scrubPaths`). -/
def runModels (checked : CheckedConfig) (rt : Runtime) (src : Source) (root : System.FilePath) (folders : CommandFolders)
    (o : CommandOutput) (profile : Profile) (verified admitted : Array (StrataPython.stmt SourceRange))
    (base : Run) (ps : PySpecFolders) : IO Run := do
  let cfg := checked.config
  let stop (stage : String) (why : Incomplete.Why) (r : Run := base) (detail : Option String := none) : Run :=
    { r with result := { r.result with incomplete := some { stage, why, detail := detail.map (scrubPaths root ps.root) } } }
  let models := ps.models
  let scratch := ps.scratch
  let mut sources : List (String × ByteArray) := []
  for (t, b) in rt.taskModelBytes do
    IO.FS.writeBinFile (models / s!"{t.module}.py") b
    sources := sources ++ [(t.module, b)]
  for (n, f) in o.modules do
    match ← (IO.FS.readBinFile (folders.out / f)).toBaseIO with
    | .ok b =>
      IO.FS.writeBinFile (models / s!"{n}.py") b
      sources := sources ++ [(n, b)]
    | .error e => return stop "runtime" (.internal s!"the generated module {n} can't be read: {e}") base
  let base := { base with tree := verified, modelSources := sources }
  let origins : Std.HashMap String ModuleOrigin :=
    o.modules.foldl (fun m (n, _) => m.insert n .generated)
      (rt.manifest.taskModels.foldl (fun m t => m.insert t.module .task) {})
  let some pyText := pythonScript cfg.python
    | return stop "runtime" (.internal "a quote in the interpreter's path") base
  let python := ps.python
  IO.FS.writeFile python pyText
  IO.setAccessRights python { user := { read := true, write := true, execution := true } }
  let mut loads : Array LoadedModel := #[]
  for m in importedModules verified do
    let some origin := origins[m]? | continue
    match ← loadModelSet python.toString (childEnv cfg.pythonPath) models scratch m origin with
    | .ok set => loads := loads ++ set
    | .error e => return stop (modelStage origin) (originWhy origin e.message) base e.detail
  let merged ← match mergeLoads loads with
    | .ok ls => pure ls
    | .error why => return stop "runtime" why base
  let specInputs := merged.map (·.input)
  let base := { base with generatedSigs :=
    ((specInputs.find? (toString ·.module == o.entries.module)).map (·.sigs)).getD #[] }
  -- The clause forms, from their own folder.
  let mut formTable : List (String × List (String × Form)) := []
  for (q, fname, text) in rt.manifest.forms do
    let dir := ps.forms / fname
    IO.FS.createDir dir
    IO.FS.writeFile (dir / s!"{fname}.py") text
    let set ← match ← loadModelSet python.toString (childEnv cfg.pythonPath) dir scratch fname .task with
      | .ok s => pure (s.map (·.input))
      | .error e => return stop "runtime" (.invalidSetup s!"the clause forms of '{q.tag}': {e.message}") base e.detail
    let some fin := set.find? (toString ·.module == fname)
      | return stop "runtime" (.invalidSetup s!"PySpec gives no module for the clause forms of '{q.tag}'") base
    match PySpec.translateModels set with
    | .error rs =>
      let msgs := rs.toList.map (·.message)
      return stop "runtime" (.invalidSetup s!"PySpec rejects the clause forms of '{q.tag}': {msgs}") base
        (some ("\n".intercalate msgs))
    | .ok mods =>
      let some fm := mods.find? (Build.nameText ·.raw.name == fname)
        | return stop "runtime" (.invalidSetup s!"PySpec gives no module for the clause forms of '{q.tag}'") base
      match formsOf profile q.tag fname fin.sigs fm with
      | .ok fs => formTable := formTable ++ [(q.tag, fs)]
      | .error e => return stop "runtime" (.invalidSetup e) base
  if let some f := readWithoutForm rt.manifest.rules.reads formTable then
    return stop "runtime" (.invalidSetup s!"the manifest's read function '{f}' has no clause form") base
  if (← IO.monoMsNow) ≥ cfg.deadline then return stop "pyspec" .budget base
  -- Admission, PySpec's translation of the model set, and the translator, every refusal kept.
  let text := (String.fromUTF8? src.bytes).getD ""
  let verdict := Admission.check #[{ name := scriptModule, stmts := admitted, source := text }]
    (specInputs.map toAdmissionInput)
  let awsResult :=
    if rt.manifest.admission.contains "aws-script" then some (Admission.AwsScript.check admitted) else none
  let aws := awsResult.getD #[]
  let base := { base with verdict := some verdict, stageTrusted := admissionTrusted verdict }
  -- Admission's and the AWS rules' refusals come first. With one, the translator runs with no
  -- facts, so that its refusals join them and the run is refused with all of them; the facts are
  -- read only for a script that both admit.
  let earlier := admissionRefusals verdict ++ awsRefusals aws
  let facts : Facts := if !earlier.isEmpty || !verdict.admitted then {}
    else translatorFacts verdict (sameTree admitted verified)
  let translated := PyTranslate.translate scriptModule verified facts
  let refusals := earlier ++ translateStageRefusals translated.diagnostics translated.module
  let evidence := RuleU.Evidence.of rt.manifest awsResult admitted specInputs cfg.lowering.checksTags none
  let uncovered := RuleU.uncoveredRules verdict evidence
  let withRefusals (r : Run) : Run :=
    { r with result := { r.result with refusals, uncoveredRules := uncovered } }
  let modelSet ← match PySpec.translateModelSet specInputs with
    | .ok s => pure s
    | .error rs =>
      match rs[0]? with
      | none => return withRefusals (stop "pyspec" (.internal "PySpec rejects the model set with no message") base)
      | some r =>
        let origin := origins[r.module]?.getD .generated
        return withRefusals (stop (modelStage origin)
          (originWhy origin s!"PySpec rejects the model '{r.module}': {r.message}") base (some r.message))
  unless refusals.isEmpty do return withRefusals base
  -- The model modules that reach the lowering.
  let mut mms : Array ModelModule := #[]
  for mod in modelSet.modules do
    -- A model module's name is its module string split at each `.` (`PySpec.dottedName`), so its
    -- dotted name gives the string back.
    let n := Build.nameText mod.raw.name
    let some origin := origins[n]?
      | return withRefusals (stop "runtime" (.internal s!"PySpec gives the module '{n}', which no model file holds") base)
    mms := mms.push { name := n, module := mod, origin }
  -- Each record's function is an extern function of the generated module that the entries
  -- describe.
  let awsFunctions ← match recordFunctions o.entries.module mms o.records with
    | .ok fs => pure fs
    | .error e => return withRefusals (stop "runtime" (.internal e) base)
  let checks := shapeChecks profile formTable mms
  let base := withRefusals { base with result := { base.result with shapeChecks := checks } }
  if let some i := loweringSetProblem none mms then
    return { base with result := { base.result with incomplete := some i } }
  -- The stages after translation.
  match ← runStages cfg.stages { models := mms, awsFunctions } cfg.deadline translated.module with
  | .error (.inl i) => return { base with result := { base.result with incomplete := some i } }
  | .error (.inr r) => return { base with result := { base.result with refusals := #[r] } }
  | .ok (script, cleared?) =>
    -- The modules that the lowering gets.
    if let some n := nameClash (Build.nameText script.raw.name :: mms.toList.map (·.name)) then
      return stop "runtime" (.internal s!"two modules of the lowering are named '{n}'") base
    if let some i := loweringSetProblem (some script) #[] then
      return { base with result := { base.result with incomplete := some i } }
    -- Rule U with the comprehension-effects check's clearance.
    let uncovered := RuleU.uncoveredRules verdict (evidence.withCleared cleared?)
    let base := { base with result := { base.result with uncoveredRules := uncovered },
                            lowering := some (script, mms) }
    let some lower := cfg.lowering.run | return stop loweringStage .missing base
    let some cleared := cleared?
      | return stop loweringStage (.internal "the comprehension-effects check gave no clearance of the module that reaches the lowering") base
    let input ← match LoweringInput.of cleared mms with
      | .ok i => pure i
      | .error e => return stop loweringStage (.internal e) base
    if (← IO.monoMsNow) ≥ cfg.deadline then return stop loweringStage .budget base
    let some out ← awaitTask (← IO.asTask (lower input) .dedicated) cfg.deadline
      | return stop loweringStage .budget base
    let low ← match out with
      | .ok (.ok l) => pure l
      | .ok (.refused rule range message) =>
        let r : Refusal := { stage := loweringStage, rule := some rule, message,
                             site := some (scriptSite range.start.byteIdx range.stop.byteIdx) }
        return { base with result := { base.result with refusals := #[r] } }
      | .ok (.failed e) => return stop loweringStage (.failed e) base (some e)
      | .error e => return stop loweringStage (.failed (toString e)) base (some (toString e))
    let base := { base with result := { base.result with approximations := low.approximations } }
    -- Strata's verifier, with z3 of the version `z3Version`.
    unless isTrustedZ3 cfg.solverVersion do
      return stop "verifier" (.failed s!"the solver is '{cfg.solverVersion}', not z3 {z3Version}") base
    let now ← IO.monoMsNow
    if now ≥ cfg.deadline then return stop "verifier" .budget base
    let seconds := queryLimit (cfg.deadline - now)
    IO.FS.createDirAll (root / "verifier")
    let v ← verify { solver := cfg.solver, dir := root / "verifier", seconds, deadline := cfg.deadline }
      profile input low
    return { base with
      result := { base.result with obligations := v.obligations, incomplete := v.incomplete },
      provenance := v.provenance, solverSeconds := seconds }

/-- The run of the runtime `rt` and the stages after it, in the private folder `root`, on the script
`src` of the request for the runtime `name`. -/
def runIn (checked : CheckedConfig) (name : String) (src : Source) (rt : Runtime) (root : System.FilePath) :
    IO Run := do
  let cfg := checked.config
  let base : Run := { result := {}, runtimeSha256 := some rt.sha256 }
  let stop (stage : String) (why : Incomplete.Why) (r : Run := base) (detail : Option String := none) : Run :=
    { r with result := { r.result with incomplete := some { stage, why, detail } } }
  IO.setAccessRights root { user := { read := true, write := true, execution := true } }
  -- The runtime's command.
  let folders ← CommandFolders.create root src.bytes
  match ← runCommand rt cfg.python cfg.pythonPath folders cfg.deadline with
  | .deadline => return stop "runtime" .budget
  | .stderrLimit =>
    let mib := maxStderrBytes / (1024 * 1024)
    return stop "runtime" (.internal s!"the runtime's command wrote more than {mib} MiB on its standard error")
  | .notStarted msg => return stop "runtime" (.internal s!"the runtime's command can't be started: {msg}")
  | .exited 0 _ => pure ()
  | .exited 3 err => return stop "runtime" (.invalidSetup s!"the runtime's command refused its pin: {err}")
  | .exited code err => return stop "runtime" (.internal s!"the runtime's command exited with {code}: {err}")
  let bytes ← match ← (IO.FS.readBinFile (folders.out / "result.json")).toBaseIO with
    | .ok b => pure b
    | .error e => return stop "runtime" (.internal s!"result.json can't be read: {e}")
  let o ← match CommandResult.parse rt name src bytes with
    | .error e => return stop "runtime" (.internal e)
    | .ok (.refused rs) => return { base with result := { refusals := rs } }
    | .ok (.output o) => pure o
  let base := { base with output := some o }
  let entries : List ModuleEntry := if o.modules.isEmpty then [] else
    [{ module := o.entries.module, defaultProperty := o.entries.defaultProperty, displayNames := o.entries.displayNames }]
  let profile ← match mergeProfile rt.manifest.rules entries with
    | .ok p => pure p
    | .error e => return stop "runtime" (.internal s!"the runtime's command's entries: {e}") base
  let base := { base with profile := some profile, derivedFrom := rt.manifest.rules.derivedFrom,
                          reads := rt.manifest.rules.reads }
  -- The two trees.
  let readOut (f : String) : IO (Except String (Array (StrataPython.stmt SourceRange))) := do
    match ← (IO.FS.readBinFile (folders.out / f)).toBaseIO with
    | .error e => return .error s!"the tree {f} can't be read: {e}"
    | .ok b => return readTree f b
  let verified ← match ← readOut o.tree with
    | .ok s => pure s
    | .error e => return stop "runtime" (.internal e) base
  let admitted ← match ← readOut o.admissionTree with
    | .ok s => pure s
    | .error e => return stop "runtime" (.internal e) base
  for t in [verified, admitted] do
    if let some why := checkRanges src t then return stop "runtime" (.internal why) base
  if let some why := checkTwoTrees rt.manifest.rules.reads o admitted verified then
    return stop "runtime" (.internal why) base
  if let some why := checkCallRecords o verified then return stop "runtime" (.internal why) base
  -- PySpec's folders, outside the run's private folder, made now that the command has exited.
  let ps ← PySpecFolders.create
  try runModels checked rt src root folders o profile verified admitted base ps
  finally
    try IO.FS.removeDirAll ps.root catch _ => pure ()

/-- The run of the request `req` under the configuration `cfg`, without the script's hash. -/
def runRequest (cfg : Config) (req : RequestRead) : IO Run := do
  let checked ← match ← checkedConfig cfg with
    | .ok c => pure c
    | .error msg => return { result := stopped "input" (.internal msg) }
  let cfg := checked.config
  unless req.refusals.isEmpty do return { result := { refusals := req.refusals } }
  let some src := req.source | return { result := stopped "input" (.internal "the script has no bytes") }
  let name := req.request.runtime
  match ← findRuntime cfg.runtimes name with
  | .unknown msg => return { result := { refusals := #[inputRefusal "unknown-runtime" msg] } }
  | .invalid sha msg => return { result := stopped "runtime" (.invalidSetup msg), runtimeSha256 := sha }
  | .ok rt =>
    let root ← IO.FS.createTempDir
    try runIn checked name src rt root
    finally
      try IO.FS.removeDirAll root catch _ => pure ()

/-- The run of the request `req` under the configuration `cfg` (checked first, `checkedConfig`),
with the sha256 of the script's bytes that the run used. The run's Python children get the
environment `childEnv`. PyHard's own process keeps its caller's environment, so the run's result
holds only when that environment sets no variable that loads code into a process (e.g.
`LD_PRELOAD`). -/
def run (cfg : Config) (req : RequestRead) : IO Run := do
  let r ← runRequest cfg req
  return { r with sourceSha256 := req.source.map (·.sha256) }

/-- The report of run `r` with the context `ctx`, as one line of JSON text. Its script hash is the
run's own (`Run.sourceSha256`), the sha256 of the bytes that the run gave the runtime's command,
whatever `ctx` holds. -/
def Run.reportText (r : Run) (ctx : Context) : String :=
  StrataPython.Dyn.Verify.reportText { ctx with sourceSha256 := r.sourceSha256 } r.result

/-- The report of run `r` with the context `ctx`, as `Run.reportText` gives it, and the exit status
of its decision. -/
def Run.reportAndExit (r : Run) (ctx : Context) : String × UInt32 :=
  let (j, d) := reportAndDecision { ctx with sourceSha256 := r.sourceSha256 } r.result
  (j.compress, d.exitCode)

end

end -- public section

end StrataPython.Dyn.Verify
