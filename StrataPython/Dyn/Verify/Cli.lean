/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Pipeline
public import StrataPython.Dyn.Verify.BuildHash
public import StrataDyn.Verify.SolverSettings
public import Strata.Cli.Framework

set_option autoImplicit false

/-!
# The `verify` command

`pydyn verify --runtimes DIR --python PY --python-path P1:P2 [--solver Z3]` reads one request on
standard input (`Request.read`), runs it (`Pipeline.lean`), and prints the report as one line of
JSON on standard output; logs go to standard error. The flags come from the caller's configuration:
the folder of the installed runtimes, the CPython 3.12 interpreter that runs PySpec and the
runtime's command, its import path, and z3 (by default `z3` on the `PATH`).

The run's clock starts when the request has been read, with the request's budget: the deadline is
on the monotonic clock. The solver's `--version` runs before the stages, and is awaited only until
the deadline. A solver whose `--version` hasn't ended by then is stopped with its process group, and
its version is "", also when a process outside that group still holds its output. The run is then
past its deadline: unless an earlier step stops it (the configuration, the request's own refusals or
the runtime's lookup), it stops with "budget" at stage "runtime". PyHard's identity of its build
(`BuildHash.identity`) is computed in a background task while the stages run, and awaited until the
deadline; when it can't be computed, or the deadline comes first, the run has no verdict, stage
"build-identity", reason "internal" or "budget". When the deadline comes first, the run adds the
digests that the hash has computed so far to the cache (`BuildHash.keepDigests`), so that a later run
hashes only the files whose digests aren't in the cache yet. The programs that compute the identity
aren't stopped at the deadline: the built command prints its report then, but may exit only when
they end.

The command doesn't check its own environment. It keeps the caller's environment, and so do the
solver (z3, and the shell script through which Strata starts z3 for each query,
`Symexec.solverScript`) and the programs that compute PyHard's identity of its build (the
`--python` interpreter's query of `sys.executable`, `find`, `stat` and `date`). The run assumes that
this environment sets no variable that loads code into a process: e.g. `LD_PRELOAD`, or a variable
`BASH_FUNC_<name>%%`, from which bash, when it runs the solver's shell script as `/bin/sh`, would
define a function that replaces one of the script's commands. The run's other Python children get a
constant environment (`childEnv`).

Exit status: 0 for a report with the decision "proved", 1 for any other report, 2 when there is no
report (a missing, repeated, unknown or bad flag, an argument that isn't a flag, `--help`, a request
that can't be read, or an error before a report could be written), with the reason on standard
error. A flag's value that the run refuses, e.g. a relative `--python` or `--python-path` entry,
gives a report with no verdict instead. `pydyn` hands its command line after `verify` to `verifyMainArgs` before its other
commands' parser runs, since that parser exits with 1. `verifyRequest` is the same entry point in
process.
-/

namespace StrataPython.Dyn.Verify

open Lean Strata.Dyn.Verify StrataPython.Dyn

public section

/-- The profile of a run that read no runtime: no property and no trusted entry, so that it claims
nothing. -/
def emptyProfile : Profile := { properties := [], trusted := [] }

/-- The solver's settings as a report shows them: its name (the file name of the solver `solver`,
so that no folder of the host reaches the report), its version, and the time limit of each query of
Strata's run, which runs no query incrementally. -/
def solverOf (solver version : String) (seconds : Nat) : Solver :=
  { name := (System.FilePath.fileName solver).getD solver, version, timeoutSeconds := seconds,
    incremental := false }

/-- The first line of `solver --version`, run in a process group of its own until the monotonic
clock reaches `deadline` (in milliseconds); "" when the solver can't be run, or when it or its output
hasn't ended by then. At the deadline every process of the group is stopped (`stopGroup`), and so is
every process that the solver leaves in its group when it exits. A process that leaves the solver's
group (e.g. one in a session of its own) isn't stopped, and the command may not exit while it holds
the solver's output open. -/
def solverVersionOf (solver : String) (deadline : Nat) : IO String := do
  try
    let child ← IO.Process.spawn
      { cmd := solver, args := #["--version"], stdin := .null, stdout := .piped, stderr := .null,
        setsid := true }
    let out ← IO.asTask child.stdout.readToEnd .dedicated
    repeat
      if (← child.tryWait).isSome then
        try child.kill catch _ => pure ()
        return match ← awaitTask out deadline with
          | some (.ok o) => ((o.splitOn "\n").head?.getD "").trimAscii.toString
          | _ => ""
      if (← IO.monoMsNow) ≥ deadline then
        stopGroup child
        return ""
      IO.sleep 10
    return ""
  catch _ => return ""

/-- The report's context for the run `r` of the request `req`, with PyHard's identity `pyhard` and
the solver `solver`: the script's hash is the run's own (`Run.sourceSha256`), and the findings are
described from the run's tree, models and records (`Findings.lean`). -/
def Run.context (r : Run) (req : RequestRead) (pyhard : Option String) (solver : Solver) : Context :=
  let profile := r.profile.getD emptyProfile
  let entries : Entries := (r.output.map (·.entries)).getD
    { module := "", defaultProperty := "", displayNames := [], operations := [] }
  let script := (req.source.map (·.bytes)).getD ByteArray.empty
  let records := (r.output.map (·.records)).getD #[]
  let inputs := Inputs.make profile entries r.provenance script (Std.HashMap.ofList r.modelSources)
    { tree := r.tree, records, models := Findings.Models.of entries.module r.generatedSigs r.reads } r.result.obligations
  { profile, filename := req.request.filename, sourceSha256 := r.sourceSha256,
    runtimeName := req.request.runtime, runtimeSha256 := r.runtimeSha256, pyhard, solver,
    stageTrusted := r.stageTrusted, derivedFrom := r.derivedFrom,
    locate := fun s => req.source.bind fun src => src.locate scriptModule s,
    describe := inputs.describe }

/-- What `verifyRequest` needs besides the request: the caller's flags, the stages after translation,
the lowering, and the build identity's inputs (by default, this process's program and the flags'
interpreter and import path), whether it uses the cache of digests, and the cache's folder (by
default `BuildHash.cacheDir`). -/
structure Settings where
  runtimes : System.FilePath
  python : String
  pythonPath : List String
  solver : String := "z3"
  stages : List Stage := stageList
  lowering : Lowering := noLowering
  build : Option BuildHash.Inputs := none
  cache : Bool := true
  cacheFolder : Option System.FilePath := none

/-- The folder of the cache of digests for the settings `s`, if they use one. -/
def Settings.cacheDir (s : Settings) : IO (Option System.FilePath) :=
  if !s.cache then pure none
  else match s.cacheFolder with
    | some d => pure (some d)
    | none => BuildHash.cacheDir

/-- PyHard's identity of its build for the settings `s`: of `s.build`, or of this process's program
and wrapper with the flags' interpreter and import path; with the cache in `dir`, if any, and with
each digest computed for the cache also on the list `kept`. -/
def buildIdentity (s : Settings) (dir : Option System.FilePath) (kept : IO.Ref (List (String × String))) :
    IO (Except String String) := do
  let inputs ← match s.build with
    | some b => pure b
    | none => match ← BuildHash.runningProgram with
      | .ok (program, wrapper) =>
        pure { program, wrapper, python := s.python, pythonPath := s.pythonPath.map System.FilePath.mk }
      | .error e => return .error e
  BuildHash.identity inputs dir kept

/-- The run `r` with the stage that stops it, `stage` and `why`, unless a stage already stopped it. -/
def Run.stopIfRunning (r : Run) (stage : String) (why : Incomplete.Why) : Run :=
  if r.result.incomplete.isSome then r
  else { r with result := { r.result with incomplete := some { stage, why } } }

/-- The report of the request whose bytes are `stdin`, under the settings `s`, as one line of JSON,
with the exit status of its decision; an error is a request that can't be read, with its reason. -/
def verifyRequest (s : Settings) (stdin : ByteArray) : IO (Except String (String × UInt32)) := do
  let req ← match Request.read stdin with
    | .ok r => pure r
    | .error e => return .error e
  let start ← IO.monoMsNow
  let deadline := start + req.request.budgetSeconds * 1000
  let dir ← s.cacheDir
  let kept ← IO.mkRef ([] : List (String × String))
  let hashTask ← IO.asTask (buildIdentity s dir kept) .dedicated
  -- The solver's file, found once as Strata's run finds it, so that the version is that of the file
  -- that answers the queries; with no such file, the version is "".
  let solverFile ← Symexec.solverPath s.solver
  let version ← match solverFile with
    | some f => solverVersionOf f.toString deadline
    | none => pure ""
  let solver := (solverFile.map (·.toString)).getD s.solver
  let cfg : Config := { runtimes := s.runtimes, python := s.python, pythonPath := s.pythonPath, deadline,
                        stages := s.stages, lowering := s.lowering, solver, solverVersion := version }
  let r ← run cfg req
  let (r, pyhard) ← match ← awaitTask hashTask deadline with
    | some (.ok (.ok h)) => pure (r, some h)
    | some (.ok (.error e)) =>
      IO.eprintln s!"pydyn verify: the build's identity: {e}"
      pure (r.stopIfRunning "build-identity" (.internal e), none)
    | some (.error e) =>
      IO.eprintln s!"pydyn verify: the build's identity: {e}"
      pure (r.stopIfRunning "build-identity" (.internal (toString e)), none)
    | none =>
      BuildHash.keepDigests dir (← kept.get)
      pure (r.stopIfRunning "build-identity" .budget, none)
  return .ok (r.reportAndExit (r.context req pyhard (solverOf s.solver version r.solverSeconds)))

/-- All of standard input's bytes. -/
partial def readAll (h : IO.FS.Stream) (acc : ByteArray := .empty) : IO ByteArray := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return acc else readAll h (acc ++ chunk)

/-- Exit with status 2 and the reason `msg` on standard error. -/
def usageExit (msg : String) : IO Unit := do
  IO.eprintln s!"pydyn verify: {msg}"
  IO.Process.exit 2

/-- The flags of the `verify` command. -/
def verifyFlagNames : List String := ["runtimes", "python", "python-path", "solver"]

/-- The usage line of the `verify` command. -/
def verifyUsage : String :=
  "usage: pydyn verify --runtimes DIR --python PY --python-path P1:P2 [--solver Z3] < request.json"

/-- The flags of the command line `args` after `verify`, at most `fuel` of them, each
`--name value` or `--name=value`. -/
def parseVerifyArgsN : Nat → List String → Except String (List (String × String))
  | _, [] => .ok []
  | 0, _ :: _ => throw "too many arguments"
  | fuel + 1, a :: rest => do
    let some body := (a.dropPrefix? "--").map (·.toString)
      | throw s!"the argument '{a}' is not a flag"
    if body == "help" then throw verifyUsage
    let (name, value, rest) ← match body.splitOn "=", rest with
      | [n], v :: rest' => if v.startsWith "--" then throw s!"the flag --{n} has no value" else pure (n, v, rest')
      | [n], [] => throw s!"the flag --{n} has no value"
      | n :: vs, rest' => pure (n, "=".intercalate vs, rest')
      | [], _ => throw s!"the argument '{a}' is not a flag"
    unless verifyFlagNames.contains name do throw s!"unknown option --{name}"
    let flags ← parseVerifyArgsN fuel rest
    if flags.any (·.1 == name) then throw s!"the flag --{name} is given twice"
    return (name, value) :: flags

/-- The flags of the command line `args` after `verify`, each `--name value` or `--name=value`, each
at most once, and nothing else; an error says what is wrong, `--help` included, since it writes no
report. -/
def parseVerifyArgs (args : List String) : Except String (List (String × String)) :=
  parseVerifyArgsN args.length args

/-- The `verify` command's run on the command line `args` after `verify`: any problem with them is
exit 2, with the reason on standard error. -/
def verifyMainArgs (args : List String) : IO Unit := do
  try
    let flags ← match parseVerifyArgs args with
      | .ok fs => pure fs
      | .error e => do usageExit e; return
    let some runtimes := flags.lookup "runtimes" | usageExit "--runtimes DIR is missing"
    let some python := flags.lookup "python" | usageExit "--python PY is missing"
    let some pythonPath := flags.lookup "python-path" | usageExit "--python-path P is missing"
    let solver := (flags.lookup "solver").getD "z3"
    unless ← System.FilePath.isDir runtimes do usageExit s!"--runtimes {runtimes} is not a folder"
    unless ← System.FilePath.pathExists python do usageExit s!"--python {python} doesn't exist"
    let entries := (pythonPath.splitOn ":").filter (!·.isEmpty)
    if entries.isEmpty then usageExit "--python-path names no folder"
    if solver.isEmpty then usageExit "--solver is empty"
    let stdin ← readAll (← IO.getStdin)
    match ← verifyRequest { runtimes, python, pythonPath := entries, solver } stdin with
    | .error e => usageExit s!"the request can't be read: {e}"
    | .ok (text, code) =>
      IO.println text
      (← IO.getStdout).flush
      IO.Process.exit code.toUInt8
  catch e => usageExit s!"no report: {e}"

end -- public section

/-- The `verify` subcommand. -/
public def verifyCommand : _root_.Command where
  name := "verify"
  args := []
  flags := [
    { name := "runtimes", help := "The folder of the installed runtimes.", takesArg := .arg "DIR" },
    { name := "python", help := "The CPython 3.12 interpreter of PySpec and the runtime's command.",
      takesArg := .arg "PY" },
    { name := "python-path", help := "The interpreter's import path for PyHard's children, as P1:P2.",
      takesArg := .arg "P" },
    { name := "solver", help := "z3 (default: z3 on the PATH).", takesArg := .arg "Z3" }]
  help := "Verify the script of one JSON request on standard input, and print the report as one \
    line of JSON. Exit status: 0 if the decision is proved, 1 for any other report, 2 when there \
    is no report."
  callback := fun _ flags => StrataPython.Dyn.Verify.verifyMainArgs
    (flags.entries.toList.flatMap fun (k, v) => s!"--{k}" :: v.toList)

end StrataPython.Dyn.Verify
