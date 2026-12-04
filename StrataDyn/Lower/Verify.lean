/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Cli.Framework
public import StrataDyn.Lower.Sites
import StrataDyn.Lower.Attribution
import Strata.Languages.Core
import StrataDDM.Elab
import StrataDDM.BuiltinDialects.Init

set_option autoImplicit false

/-!
# `pydyn verify-core`: a Core program's obligations, against an inventory of its sites

A debugging aid.  `verify-core FILE` reads a Core program as Core's printer writes it, runs Strata's verifier on it by
symbolic execution, loops cut at their invariants (`--vcgen symexec`), and prints the outcome of
each obligation.  With `--catalog`, the catalog of the program's loop invariants
(`Converted.catalogText`), it says of each check of the loop cut which invariant it is of
(`StrataDyn/Lower/Attribution.lean`); with `--sites`, an inventory
(`StrataDyn/Lower/Sites.lean`), it compares the outcomes with it.

An inventory's `#route` header names how the verifier generates its conditions; `symexec` is the
only route here, so an inventory that names another is refused.

What this reports on is the printed file, read back, not the `Core.Program` the conversion
returned (`Lower.toCoreWith`): a correctness theorem of the conversion is about that program under
Strata Core's semantics, and that the file reads back to it and that the verifier's outcomes
establish what those semantics say of it are the printer's, the parser's and the verifier's to
guarantee, outside any such theorem.  A loop head's leading assertion is reported proved whenever
the loop cut assumes the invariant just before it, whatever the head's visits are: what the
verifier says of a head is its cut's checks where the loop is entered and at each latch, not that
assertion's own result.
-/

namespace Strata.Dyn.Lower.Verify

public section

/-- `merge` as the flags name it. -/
private def mergeText : _root_.Core.MergeMode → String
  | .never => "per-path"
  | .always => "merged"
  | .pathsAbove n => s!"merge-above:{n}"

private def routeFlag : Flag :=
  { name := "route"
    help := "How to generate the verification conditions: symexec, the only route (symbolic \
      execution, loops cut at their invariants)."
    takesArg := .arg "route" }

private def mergeFlag : Flag :=
  { name := "merge"
    help := "When to merge the branches of an if where they meet: per-path, merged (the default) \
      or merge-above:N."
    takesArg := .arg "mode" }

private def timeoutFlag : Flag :=
  { name := "timeout", help := "Solver timeout per obligation, in seconds (default 5).",
    takesArg := .arg "seconds" }

private def procsFlag : Flag :=
  { name := "procs", help := "Verify only these procedures (comma-separated).",
    takesArg := .arg "procs" }

private def catalogFlag : Flag :=
  { name := "catalog"
    help := "The catalog of the program's loop invariants, a line each, tab-separated: \
      procedure, head, position, label, supplier; verify-core says, of each check of the loop cut, \
      which invariant it is of."
    takesArg := .arg "file" }

private def sitesFlag : Flag :=
  { name := "sites"
    help := "An inventory of the program's sites (StrataDyn/Lower/Sites.lean) to compare the \
      outcomes with."
    takesArg := .arg "file" }

/-- The value of the flag `name`, if given, as `read?` reads it, or the error saying it takes
`what`. -/
private def flagValue {α : Type} (flags : ParsedFlags) (name what : String)
    (read? : String → Option α) : Except String (Option α) :=
  (flags.getString name).mapM fun s =>
    (read? s).elim (throw s!"--{name} takes {what}, not `{s}`") pure

/-- The value asked for as `name`, else the inventory's header of that name; given both, they
agree. -/
private def agreeing {α : Type} [BEq α] [ToString α] (name : String) (asked header : Option α) :
    Except String (Option α) :=
  match asked, header with
  | some f, some h =>
    if f == h then pure (some f) else throw s!"--{name} {f} differs from the inventory's #{name} {h}"
  | f, h => pure (f <|> h)

/-- **The timeout of a run, from the route and the timeout asked for and an inventory's headers**:
each as asked, else as the inventory says; given both, they agree; and the route is `symexec`.
The one check of a request against an inventory, for the command line and for a caller in Lean. -/
def runTimeout (inventory : Sites.Inventory) (route : Option String) (timeout : Option Nat) :
    Except String (Option Nat) := do
  let timeout ← agreeing "timeout" timeout inventory.timeout
  match ← agreeing "route" route inventory.route with
  | none | some "symexec" => pure timeout
  | some r => throw s!"the route is symexec, not `{r}`"

/-- The verifier's options `flags` ask for, the inventory's headers giving the route and the
timeout the flags do not (`runTimeout`), or what is wrong with them. -/
private def verifyOptions (flags : ParsedFlags) (inventory : Sites.Inventory) :
    Except String _root_.Core.VerifyOptions := do
  let merge ← flagValue flags "merge" "per-path, merged or merge-above:N"
    _root_.Core.MergeMode.ofString?
  let timeout ← runTimeout inventory (flags.getString "route")
    (← flagValue flags "timeout" "a number of seconds" String.toNat?)
  return { _root_.Core.VerifyOptions.quiet with
    vcgen := .symexec (merge.getD .default), solverTimeout := timeout.getD 5, parallelWorkers := 8,
    proceduresToVerify := (flags.getString "procs").map (·.splitOn ",") }

/-- The Core program `text` of `path`, as Core's printer writes it, parsed and translated. -/
private def readCore (path text : String) : IO _root_.Core.Program := do
  let header := "program Core;"
  let body := if text.startsWith header then (text.drop header.length).toString else text
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects!
    #[StrataDDM.initDialect, _root_.Strata.Core]
  let p ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
    (StrataDDM.Parser.stringInputContext ⟨path⟩ body)
  IO.ofExcept (Strata.strataProgramToCore p)

/-- The first line the solver `solver` prints for `--version`, if it starts.  A command not on
`PATH` is not an error of the spawn but a child that exits 255, so only the exit status tells. -/
private def solverVersion (solver : String) : IO (Option String) := do
  match ← (IO.Process.output { cmd := solver, args := #["--version"] }).toBaseIO with
  | .ok r => return if r.exitCode == 0 then some ((r.stdout.splitOn "\n").headD "") else none
  | .error _ => return none

/-- The contents of the file the flag `name` gives, if it does, read by `read`; or the status and
message of the error: 2 if it cannot be read, 1 if `read` rejects it. -/
private def flagFile {α : Type} (flags : ParsedFlags) (name : String)
    (read : String → Except String α) : IO (Except (UInt32 × String) (Option α)) := do
  let some file := flags.getString name | return .ok none
  match ← (IO.FS.readFile file).toBaseIO with
  | .error e => return .error (2, toString e)
  | .ok t => return (read t).map some |>.mapError (1, s!"{file}: {·}")

/-- What `verify` found: the options it ran with and the solver's version; each obligation's
result, or the verifier's error; of each check of the loop cut that the catalog attributes, its
label and which invariant it is of; and, with an inventory, the comparison's lines and verdict. -/
structure Report where
  options : _root_.Core.VerifyOptions
  version : String
  results : Except String (Array _root_.Core.VCResult)
  invariants : Array (String × String) := #[]
  sites : Option (Array Sites.Line × Sites.Verdict) := none

namespace Report

/-- The lines `verify` prints of `r` (the command's help). -/
def lines (r : Report) : Array String :=
  let procedures := (r.options.proceduresToVerify.map (",".intercalate ·)).getD "all"
  let merge := mergeText r.options.symExecMode
  let head := s!"OPTIONS route symexec, merge {merge}, timeout {r.options.solverTimeout} s, \
    {r.options.parallelWorkers} workers, procedures {procedures}, solver {r.options.solver} \
    ({r.version})"
  match r.results with
  | .error e => #[head, s!"DIRECT_ERROR {e}"]
  | .ok rs =>
    #[head, s!"DIRECT_RESULTS {rs.size}"] ++
      rs.map (fun r => s!"RESULT {r.obligation.label}: {r.formatOutcome}") ++
      r.invariants.map (fun (l, what) => s!"INVARIANT {l}: {what}") ++
      match r.sites with
      | some (lines, verdict) => (lines.map (·.text)).push verdict.text
      | none => #[]

/-- The exit status of `r`: 1 if the verifier failed, 3 if it was compared with an inventory
and the sites differ or there is no result, else 0. -/
def exitCode (r : Report) : UInt32 :=
  match r.results, r.sites with
  | .error _, _ => 1
  | .ok _, some (_, verdict) => if verdict.ok then 0 else 3
  | .ok _, none => 0

end Report

/-- Verify the Core program in `path` with the options `flags` ask for: what it found, or the
status and message of an error before the verifier runs. -/
def verify (path : String) (flags : ParsedFlags) :
    IO (Except (UInt32 × String) Report) := do
  let sites ← match ← flagFile flags "sites" Sites.Inventory.parse with
    | .ok s => pure s
    | .error e => return .error e
  let catalog ← match ← flagFile flags "catalog" (pure ∘ Catalog.parse) with
    | .ok c => pure c
    | .error e => return .error e
  let options ← match verifyOptions flags (sites.getD .empty) with
    | .ok o => pure o
    | .error e => return .error (1, e)
  let text ← match ← (IO.FS.readFile path).toBaseIO with
    | .ok t => pure t
    | .error e => return .error (2, toString e)
  let program ← match ← (readCore path text).toBaseIO with
    | .ok p => pure p
    | .error e => return .error (1, toString e)
  let some version ← solverVersion options.solver
    | return .error (1, s!"{options.solver} not found on PATH")
  match ← (Strata.Core.verifyProgram program options).toBaseIO with
  | .error e => return .ok { options, version, results := .error (toString e) }
  | .ok rs =>
    let invariants := match catalog with
      | some catalog =>
        let checks := cutChecks program fun p =>
          (options.proceduresToVerify.map (·.contains p)).getD true
        rs.filterMap fun r =>
          (attribution checks (catalog[·]?) r.obligation.label).map (r.obligation.label, ·)
      | none => #[]
    let compared := sites.map fun inventory =>
      let results := rs.map fun r => (r.obligation.label, Sites.Status.of r)
      let lines := Sites.compare inventory results
      (lines, Sites.verdict inventory results lines)
    return .ok { options, version, results := .ok rs, invariants, sites := compared }

/-- The `verify-core` subcommand, a debugging aid. -/
def verifyCoreCommand : _root_.Command where
  name := "verify-core"
  args := [ "file" ]
  flags := [routeFlag, mergeFlag, timeoutFlag, procsFlag, catalogFlag, sitesFlag]
  help := "A debugging aid: verify a Core program (as Core's printer writes it) with Strata's \
    verifier by symbolic execution and compare the outcomes with an inventory. It runs eight \
    solvers at a time and prints the options as OPTIONS, then DIRECT_RESULTS n, then RESULT \
    label: outcome for each obligation, or DIRECT_ERROR and the verifier's error; \
    with --catalog FILE, then INVARIANT label: what for each check of the loop cut; with --sites \
    FILE, an inventory whose #route and #timeout stand for the flags (which must agree with them), \
    then SITE label: statuses (expected …) ok or DIFF for each label it lists and each other one \
    not proved, and SITES with the count of obligations by status, then OK or DIFF. Exit status: 0 \
    if the verifier ran, whatever the outcomes, and the sites are as the inventory says, 1 if a \
    flag, the inventory or the program is rejected, the solver does not start or the verifier \
    fails, 2 if a file cannot be read, 3 if with --sites the sites differ or there is no \
    result."
  callback := fun v flags => do
    match ← verify v[0] flags with
    | .error (code, e) => IO.eprintln s!"pydyn verify-core: {e}"; IO.Process.exit code.toUInt8
    | .ok report =>
      for l in report.lines do IO.println l
      unless report.exitCode == 0 do IO.Process.exit report.exitCode.toUInt8

end

end Strata.Dyn.Lower.Verify
