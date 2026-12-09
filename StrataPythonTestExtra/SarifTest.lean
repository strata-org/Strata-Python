/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.Python -- shake: keep
meta import StrataPython
meta import StrataPython.Cli
meta import StrataPython.Pipeline.PyAnalyzeLaurel
meta import Strata.Languages.Core.SarifOutput
meta import Strata.Cli.VerifyOptions

import Strata.Languages.Core.Verifier

/-! ## SARIF output tests for `pyAnalyzeLaurel`

Ports `run_py_analyze_sarif.py` + `validate_sarif.py` to a Lean test. For each
file named in `sarifTests` the test:

1. Spawns `strata_python.gen py_to_strata` to compile the Python source to Ion.
2. Runs `StrataPython.Pipeline.runPyAnalyzePipeline` in-process — the same
   pipeline `pyAnalyzeLaurel --sarif --cel-mode advisory` drives, with the options
   `parseVerifyOptions` resolves for those flags — and builds the SARIF document
   via `Core.Sarif.vcResultsToSarif`.
3. Asserts the SARIF document is well-formed. For `test_precondition_verification`
   it also runs the options of `--sarif` alone and asserts that its error results
   carry no counterexample properties, and those of `--sarif --cel-mode gating` and
   asserts that its two error results have counterexample status `unknown` and that
   no result is `genuine`.

Unlike the Python version this runs entirely in-process: it inspects the typed
`Strata.Sarif.SarifDocument` directly rather than serializing to JSON and
re-parsing, so most of `validate_sarif.py`'s structural checks (version,
single run, valid `level`, present `ruleId`/`message`) are guaranteed by the
types. The remaining checks — tool name, the per-test expectations for
`test_precondition_verification` and `test_arithmetic` — are asserted below.

### Why a fixed list rather than the whole corpus

This used to walk every `tests/test_*.py` minus a skip list. That bought one
repetition of the same three input-independent checks per case — version, one run,
tool name — plus "the pipeline emitted a document at all", which the analyze goldens
already record per case as their `RESULT:` line. The only input-dependent assertions
are the three named cases in `validate`.

The cost was not small: over a 1,478-case corpus it was ~794 analyses at ~4s each,
about 52 minutes of SMT per build, against ~5 minutes for the list below. It also
needed a 684-entry skip list to suppress the cases where the pipeline declines,
which had to be maintained by hand every time the corpus or the front end moved.

So the list is explicit. Add a case here when it asserts something about SARIF that
no case here already asserts — not to give a program SARIF coverage for its own
sake, which is the analyze goldens' job.

This is a runtime test (needs Python with `strata_python.gen`, plus the SMT
solvers cvc5 and z3 on PATH), run from `StrataPythonTestExtra/` via `lake test`.
-/

open Strata
open StrataPython (withPython)

namespace StrataPython.SarifTest

meta section

/-- The cases this suite analyzes. Each one is here because it asserts something
    about the SARIF document that no other case here asserts; see the note above
    before adding to it.

    The first three carry the input-dependent assertions in `validate`. The rest
    cover distinct pipeline shapes that reach SMT, so a document is produced and
    the structural checks run against more than one program. -/
def sarifTests : Array String := #[
  -- Asserted individually in `validate`.
  "test_precondition_verification",              -- must report error-level results
  "test_arithmetic",                             -- must report no errors, with locations
  "test_soundness_global_read_before_assignment",-- unbound global: error with a location
  -- Shape coverage: gradual types, loops, context managers, slicing.
  "test_any_arithmetic",
  "test_while_loop",
  "test_with_statement",
  "test_list_slice"
]

def testsDir : System.FilePath := "StrataPythonTest/tests"

/-- Compile a Python source file to a `.python.st.ion` Ion file in `outDir`. -/
def compilePython (pythonCmd dialectFile pyFile outDir : System.FilePath)
    : IO System.FilePath := do
  let some stem := pyFile.fileStem
    | throw <| .userError s!"No stem for {pyFile}"
  let ionPath := outDir / s!"{stem}.python.st.ion"
  let child ← IO.Process.spawn {
    cmd := pythonCmd.toString
    args := #["-m", "strata_python.gen", "py_to_strata",
              "--dialect", dialectFile.toString,
              pyFile.toString, ionPath.toString]
    inheritEnv := true
    stdin := .null, stdout := .null, stderr := .piped
  }
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  if exitCode ≠ 0 then
    throw <| .userError s!"py_to_strata failed for {pyFile} (exit {exitCode}): {stderr}"
  return ionPath

/-- The options `pyAnalyzeLaurel` runs under for the flags `flags` (each with its argument):
    `parseVerifyOptions` on the CLI's base options, in deductive mode. -/
def cliOptions (flags : List (String × String)) : IO Core.VerifyOptions := do
  let pflags := flags.foldl (fun acc (k, v) => ParsedFlags.insert acc k (some v)) {}
  let base := { Core.VerifyOptions.default with
    verbose := .quiet, removeIrrelevantAxioms := .Precise, checkMode := .deductive,
    vcgen := .symexec .always }
  parseVerifyOptions pflags base

/-- Run the analysis pipeline on a compiled Ion file under `options` and return the
    SARIF document, mirroring the `pyAnalyzeLaurel --sarif` path: `entryPoint = .all`,
    quiet output. `pyFile` is the original Python source,
    used (as the CLI does) both as the pipeline `sourcePath` and to build the
    `files` map so SARIF locations resolve. Returns `none` if the pipeline did
    not reach verification (e.g. aborted), matching the Python script's "no
    SARIF file created" failure. -/
def analyzeToSarif (ionFile pyFile specDir : System.FilePath) (options : Core.VerifyOptions)
    : IO (Option Strata.Sarif.SarifDocument) := do
  let (outcome, _stats, _pctx) ← StrataPython.Pipeline.runPyAnalyzePipeline {
    filePath := ionFile.toString
    specDir
    sourcePath := some pyFile.toString
    verifyOptions := options
    entryPoint := .all
    isBugFinding := false
    outputMode := .quiet
  }
  match outcome with
  | .verified vcResults _coreProgram =>
    -- Build the source file map so VC metadata file-ranges resolve to
    -- SARIF locations, keyed by the same URI the pipeline stamps on them.
    let srcText ← IO.FS.readFile pyFile
    let files := Map.empty.insert (Strata.Uri.file pyFile.toString)
      (Lean.FileMap.ofString srcText)
    pure (some (Core.Sarif.vcResultsToSarif options.checkMode files vcResults))
  | .failed => pure none

/-- Validate a SARIF document for `baseName`, mirroring `validate_sarif.py`.
    Returns an error message, or `none` if valid. Structural invariants
    (version, single run, valid `level` enum, present `ruleId`/`message`) hold
    by construction of `SarifDocument`; we check the remaining properties. -/
def validate (doc : Strata.Sarif.SarifDocument) (baseName : String) : Option String := Id.run do
  if doc.version != "2.1.0" then
    return some s!"wrong version: {doc.version}"
  if doc.runs.size != 1 then
    return some s!"expected 1 run, got {doc.runs.size}"
  let run := doc.runs[0]!
  if run.tool.driver.name != "Strata" then
    return some s!"wrong tool name: {run.tool.driver.name}"
  let results := run.results
  let errorResults := results.filter (·.level == .error)
  let locatedResults := results.filter (·.locations.size > 0)

  if baseName == "test_precondition_verification" then
    if errorResults.size < 1 then
      return some s!"expected error-level results, got {errorResults.size}"
    -- Under `--cel-mode advisory` each of the two failing preconditions records the lift's
    -- status, `unknown` (not confirmed).
    let statuses := errorResults.toList.map (·.properties.counterexampleStatus)
    unless errorResults.size == 2 &&
        errorResults.all (·.properties.counterexampleStatus == some "unknown") do
      return some s!"expected counterexample status unknown on both error results, got {statuses}"

  if baseName == "test_arithmetic" then
    if errorResults.size != 0 then
      return some s!"expected 0 errors, got {errorResults.size}"
    if locatedResults.size < 1 then
      return some s!"expected results with locations, got {locatedResults.size}"

  if baseName == "test_soundness_global_read_before_assignment" then
    if errorResults.size < 1 then
      return some "expected an error for an unbound module global"
    if locatedResults.size < 1 then
      return some "expected the unbound-global error to have a source location"

  return none

def main : IO Unit := do
  withPython fun pythonCmd => do
    IO.FS.withTempDir fun tmpDir => do
      let dialectFile := tmpDir / "Python.dialect.st.ion"
      IO.FS.writeBinFile dialectFile Python.toIon

      let mut failures := 0
      for stem in sarifTests do
        let pyFile := testsDir / s!"{stem}.py"
        -- A name here that no longer exists is a stale list, not a skip.
        unless ← pyFile.pathExists do
          IO.println s!"ERROR: {stem} is listed in sarifTests but {pyFile} is missing"
          failures := failures + 1
          continue
        IO.println s!"Testing SARIF output for {stem}..."
        let ionFile ← compilePython pythonCmd dialectFile pyFile tmpDir
        match ← analyzeToSarif ionFile pyFile tmpDir
            (← cliOptions [("sarif", ""), ("cel-mode", "advisory")]) with
        | none =>
          IO.println s!"ERROR: pipeline produced no SARIF output for {stem}"
          failures := failures + 1
        | some doc =>
          match validate doc stem with
          | some err =>
            IO.println s!"ERROR: SARIF validation failed for {stem}: {err}"
            failures := failures + 1
          | none =>
            IO.println s!"Test passed: {stem}"
        -- `--sarif` alone lifts nothing (`--cel-mode` defaults to `off`): the failing
        -- preconditions are reported with no counterexample properties.
        if stem == "test_precondition_verification" then
          match ← analyzeToSarif ionFile pyFile tmpDir (← cliOptions [("sarif", "")]) with
          | some doc =>
            let errs := doc.runs[0]!.results.filter (·.level == .error)
            unless errs.size == 2 && errs.all (·.properties.counterexampleStatus == none) do
              IO.println s!"ERROR: {stem} under --sarif alone: expected 2 error results with \
                no counterexample status, got {errs.toList.map (·.properties.counterexampleStatus)}"
              failures := failures + 1
          | none =>
            IO.println s!"ERROR: pipeline produced no SARIF output for {stem} under --sarif"
            failures := failures + 1
          -- The Python front end over-approximates the program, so its phase rejects every
          -- counterexample model, and no counterexample can be confirmed as a real Python failure.
          match ← analyzeToSarif ionFile pyFile tmpDir
              (← cliOptions [("sarif", ""), ("cel-mode", "gating")]) with
          | some doc =>
            let rs := doc.runs[0]!.results
            let errs := rs.filter (·.level == .error)
            let genuine := rs.filter (·.properties.counterexampleStatus == some "genuine")
            unless errs.size == 2 && genuine.size == 0 &&
                errs.all (·.properties.counterexampleStatus == some "unknown") do
              IO.println s!"ERROR: {stem} under --cel-mode gating: expected 2 error results with \
                counterexample status unknown and none genuine, got {errs.size} error(s) and \
                {rs.toList.map (·.properties.counterexampleStatus)}"
              failures := failures + 1
          | none =>
            IO.println s!"ERROR: pipeline produced no SARIF output for {stem} under gating"
            failures := failures + 1

      if failures > 0 then
        throw <| .userError s!"{failures} SARIF test failure(s)."

/-- The CEL mode `pyAnalyzeLaurel` runs under for the flags `flags`. -/
def celModeOf (flags : List (String × String)) : IO Core.CELMode :=
  return (← cliOptions flags).celMode

-- The CEL mode of `--sarif`, alone and with each `--cel-mode` that requests the lift.
/--
info: Core.CELMode.off
Core.CELMode.advisory
Core.CELMode.gating
-/
#guard_msgs in
#eval do
  IO.println (repr (← celModeOf [("sarif", "")]))
  IO.println (repr (← celModeOf [("sarif", ""), ("cel-mode", "advisory")]))
  IO.println (repr (← celModeOf [("sarif", ""), ("cel-mode", "gating")]))

-- `pyAnalyzeLaurel` refuses, as a user error before the pipeline is built, a VC generator under
-- which its pipeline cannot be assembled (`pyAnalyzeFlagIssue?`): `symexec`, `usp` and `uwp`,
-- whose orders have no `assertNoCFGBodies` to place its inlining phases after, and the Lean
-- modes, whose orders do not deliver what the back end requires, under every `--cel-mode`. It
-- runs `wp` and `symbolic` under every mode, and with `--path-cap`. The refusal is checked
-- against the pipelines the CLI builds (`runPipeline`): with `proceduresToVerify` set, and in
-- deductive mode without inline phases, in bug-finding mode with the inlining phase of
-- `chooseEntryProceduresAndBuildInlinePhases`.
/--
info: gating usp: refused
gating uwp: refused
advisory usp: refused
off uwp: refused
gating symexec: runs
off lean-comp: refused
gating lean-step: refused
gating wp: runs
advisory wp: runs
gating symbolic: runs
path-cap wp: runs
-/
#guard_msgs in
#eval do
  for (name, flags) in [
      ("gating usp", [("cel-mode", "gating"), ("vcgen", "usp")]),
      ("gating uwp", [("cel-mode", "gating"), ("vcgen", "uwp")]),
      ("advisory usp", [("cel-mode", "advisory"), ("vcgen", "usp")]),
      ("off uwp", [("cel-mode", "off"), ("vcgen", "uwp")]),
      ("gating symexec", [("cel-mode", "gating"), ("vcgen", "symexec")]),
      ("off lean-comp", [("cel-mode", "off"), ("vcgen", "lean-comp")]),
      ("gating lean-step", [("cel-mode", "gating"), ("vcgen", "lean-step")]),
      ("gating wp", [("cel-mode", "gating"), ("vcgen", "wp")]),
      ("advisory wp", [("cel-mode", "advisory"), ("vcgen", "wp")]),
      ("gating symbolic", [("cel-mode", "gating"), ("vcgen", "symbolic")]),
      ("path-cap wp", [("path-cap", "4"), ("vcgen", "wp")])] do
    let options ← cliOptions flags
    let issue := StrataPython.Cli.pyAnalyzeFlagIssue? options
    -- A refused generator is one the CLI's pipelines cannot be built for, in either check mode.
    let cli := { options with proceduresToVerify := some [] }
    let (_, inline) := Core.chooseEntryProceduresAndBuildInlinePhases { decls := [] } [] .main
    let deductive := (StrataPython.Pipeline.buildVerificationPipeline cli []).isOk
    let bugFinding := (StrataPython.Pipeline.buildVerificationPipeline cli [inline]).isOk
    IO.println s!"{name}: {match issue, deductive, bugFinding with
      | some _, false, false => "refused" | none, true, true => "runs" | _, _, _ => "mismatch"}"

-- The refusal of a Lean mode gives its reason in one sentence, not the validation report.
/--
info: pyAnalyzeLaurel does not support --vcgen lean-comp: pyAnalyzeLaurel checks its obligations with an SMT solver, which the Lean modes do not use. Use --vcgen symexec.
-/
#guard_msgs in
#eval do
  IO.println ((StrataPython.Cli.pyAnalyzeFlagIssue? (← cliOptions [("vcgen", "lean-comp")])).getD "")

end

end StrataPython.SarifTest

#eval StrataPython.SarifTest.main
