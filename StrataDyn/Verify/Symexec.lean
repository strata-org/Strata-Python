/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Verifier
public import Strata.Languages.Core
public import StrataDyn.Verify.Result

set_option autoImplicit false

/-!
# Strata's symbolic-execution verifier, run in process, and the reading of its results

`run` verifies a Core program with Strata's symbolic execution (`--vcgen symexec`), merging at every
join, in the fixed settings of `Settings.options`:
- Strata's default order of phases for these settings, contextual rewriting included;
- no axiom pruning, so that no answer has axioms dropped;
- check level minimal: an assert's query holds its validity check alone, and a cover's query its
  satisfiability check alone;
- each query in a solver process of its own, not incrementally, so that the time limit and the
  deadline below apply to each query;
- z3 from a path or a name, with Strata's own z3 options (model finding off) and a time limit per
  query as solver options, run through a wrapper in the run's folder that adds z3's hard limit
  (`-T`), since Strata adds its options and that limit only for a solver named exactly `z3`. Strata
  runs in a task of its own; at the deadline, the wrapper makes every later query stop at once, and
  `run` gives "budget".
A run that symbolic execution can't finish (over 10,000 paths, or 1,000,000 steps on one path) stops
Strata's whole run with an error and no obligations: `run` gives the error.

`verdict` reads an obligation's verdict from Strata's result, by entry names, never by position: it
is proved exactly when the outcome is ok and the reported validity is unsat; it can't be verified
when the reported validity is sat, or when an entry named `solver.val` of some path's log answered
sat and that path dropped no axioms; it is unknown otherwise.
-/

namespace Strata.Dyn.Verify.Symexec

open Strata

@[expose] public section

/-! ## The settings -/

/-- The settings of a verifier run: the solver (a path, or a name on the `PATH`), the run's fresh
folder for the solver's wrapper and the query files, the time limit of each query, in seconds, and
the run's deadline on the monotonic clock, in milliseconds, if it has one. -/
structure Settings where
  solver : String
  vcDir : System.FilePath
  timeoutSeconds : Nat
  deadline : Option Nat := none

/-- Strata's own z3 options (model finding off, z3's automatic configuration off) and z3's time limit
per check, in milliseconds. -/
def z3Options (seconds : Nat) : Array (String × String) :=
  #[("smt.mbqi", "false"), ("auto_config", "false"), ("timeout", toString (seconds * 1000))]

/-- The verifier's options for the settings `s`, with the solver command `solver` (`run` gives the
wrapper of `solverScript`). -/
def Settings.options (s : Settings) (solver : String := s.solver) : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with
    solver, solverTimeout := s.timeoutSeconds, vcDirectory := some s.vcDir,
    vcgen := .symexec .always, checkLevel := .minimal, checkMode := .deductive,
    removeIrrelevantAxioms := .Off, incremental := false, parallelWorkers := 1,
    solverOptions := z3Options s.timeoutSeconds, alwaysGenerateSMT := false,
    stopOnFirstError := false, skipSolver := false, useArrayTheory := false }

/-! ## The run's errors -/

/-- Why a verifier run gave no results. -/
inductive RunError where
  /-- Strata's run stopped with an error, e.g. a run that symbolic execution can't finish. -/
  | failed (msg : String)
  /-- The deadline came before Strata's run ended. -/
  | budget
  /-- The solver can't be found, or its wrapper can't be written. -/
  | solver (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- The stage that didn't finish when a run gave the error `e`: "no-verdict", stage "verifier",
reason "stage-failed", or "budget" when the deadline came first. -/
def incompleteOf : RunError → Incomplete
  | .failed msg | .solver msg => { stage := "verifier", why := .failed msg }
  | .budget => { stage := "verifier", why := .budget }

/-- Whether `p` is a regular file that this process may run, as `execvp` requires of a file that it
finds on the `PATH`; the execute permission is read with `/usr/bin/test -x`, in an empty
environment. -/
def runnableFile (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok { type := .file, .. } =>
    let out ← IO.Process.output
      { cmd := "/usr/bin/test", args := #["-x", p.toString], inheritEnv := false }
    return out.exitCode == 0
  | _ => return false

/-- The absolute path of the solver `solver` on the search path `path`: a path as it is, made
absolute, or the file `solver` in the first entry of `path` where it is a regular file that this
process may run (`runnableFile`), as `execvp` finds it; empty entries are skipped. -/
def solverPathIn (path solver : String) : IO (Option System.FilePath) := do
  if solver.contains '/' then
    let p : System.FilePath := solver
    if ← p.pathExists then return some (← IO.FS.realPath p) else return none
  for d in path.splitOn ":" do
    unless d.isEmpty do
      let p : System.FilePath := (d : System.FilePath) / solver
      if ← runnableFile p then return some (← IO.FS.realPath p)
  return none

/-- The absolute path of the solver `solver` on this process's `PATH` (`solverPathIn`). -/
def solverPath (solver : String) : IO (Option System.FilePath) := do
  solverPathIn ((← IO.getEnv "PATH").getD "") solver

/-- The text of the solver wrapper that Strata runs for each query: unless the file `stop` exists,
it runs the solver `z3` with z3's hard time limit of `seconds` (`-T`), which Strata adds only for a
solver named exactly `z3`, and the arguments that Strata gives; once `stop` exists, it exits with
1, which Strata reads as a solver error. `none` when a path holds a quote. -/
def solverScript (z3 stop : System.FilePath) (seconds : Nat) : Option String :=
  if z3.toString.contains '\'' || stop.toString.contains '\'' then none
  else some s!"#!/bin/sh\nif [ -e '{stop}' ]; then exit 1; fi\nexec '{z3}' -T:{seconds} \"$@\"\n"

/-- The name of the solver wrapper in the run's folder. -/
def wrapperName : String := "solver.sh"

/-- The name of the file whose existence stops every later query of the run. -/
def stopName : String := "stop"

/-- Verify `program` with the settings `s`: Strata's results, or why there are none. The folder
`s.vcDir` must not exist yet; `run` creates it, and writes in it the wrapper that Strata runs as its
solver (`solverScript`), so that z3's hard limit bounds every query. Strata runs in a task of its
own; when the deadline comes first, `run` makes every later query of Strata's run stop at once,
waits for the run to end, and gives `budget`. `adjust` changes the options (for tests of other
settings). -/
def run (program : Core.Program) (s : Settings)
    (adjust : Core.VerifyOptions → Core.VerifyOptions := id) : IO (Except RunError Core.VCResults) := do
  if ← s.vcDir.pathExists then
    return .error (.solver s!"the run's folder {s.vcDir} already exists")
  IO.FS.createDirAll s.vcDir
  let some z3 ← solverPath s.solver | return .error (.solver s!"no solver {s.solver}")
  let stop := s.vcDir / stopName
  let some text := solverScript z3 stop s.timeoutSeconds
    | return .error (.solver "a quote in the solver's or the run's path")
  let wrapper := s.vcDir / wrapperName
  IO.FS.writeFile wrapper text
  IO.setAccessRights wrapper { user := { read := true, write := true, execution := true } }
  -- Strata's query files stay in the run's folder, whatever `adjust` does.
  let options := { adjust (s.options wrapper.toString) with vcDirectory := some s.vcDir }
  let task ← IO.asTask (prio := .dedicated) (Core.verifyProgram program options).toBaseIO
  let mut late := false
  while !(← IO.hasFinished task) do
    if let some d := s.deadline then
      if !late && (← IO.monoMsNow) ≥ d then
        IO.FS.writeFile stop ""
        late := true
    IO.sleep 10
  match task.get with
  | .error e => return .error (.failed (toString e))
  | .ok (.error msg) => return .error (if late then .budget else .failed msg)
  | .ok (.ok results) =>
    if late then return .error .budget
    return .ok results

/-! ## Verdicts -/

/-- The name of the solver log's entry that holds the solver's own answer to a validity query. At
the run's check level, minimal, every assert gets one, also one whose validity Strata's evaluator
settles; at check level full, such an assert gets none. -/
def solverVal : String := "solver.val"

/-- The paths of an outcome: those it was merged from, or itself. Each path keeps its own log and
its own axioms-dropped flag (`VCOutcome.merge` concatenates the paths' logs and leaves the merged
outcome's axioms-dropped flag false). -/
def paths (o : Core.VCOutcome) : Array Core.VCOutcome :=
  if o.mergedFrom.isEmpty then #[o] else o.mergedFrom

/-- Whether a path's log has an entry named `name` whose answer is sat (never an unknown with a
model), on a path that dropped no axioms. -/
def rawSat (name : String) (o : Core.VCOutcome) : Bool :=
  (paths o).any fun p => !p.axiomsDropped &&
    p.solverLog.any fun arr => arr.any fun e => e.phase == name && (e.result matches .sat _)

/-- The verdict of a result: proved exactly when the outcome is ok and its reported validity is
unsat (a merged validity is unsat only when every path's is); can't be verified when the reported validity is sat, or when some path that dropped no axioms
has an entry named `solver.val` that answered sat; unknown otherwise. -/
def verdict (r : Core.VCResult) : Verdict :=
  match r.outcome with
  | .error _ => .unknown
  | .ok o => match o.validityProperty with
    | .unsat => .proved
    | .sat _ => .cannotVerify
    | _ => if rawSat solverVal o then .cannotVerify else .unknown

end -- public section

end Strata.Dyn.Verify.Symexec
