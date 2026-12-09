/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.EntryPoint
public import Strata.Languages.Core.Verifier
import StrataPython.PySpecPipeline
import StrataPython.PyFactory
import StrataPython.PythonRuntimeLaurelPart
import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
import Strata.SimpleAPI
import Strata.Languages.Core.DDMTransform.ASTtoCST
import Strata.Pipeline.Diagnostic

open Strata.Pipeline

namespace StrataPython.Pipeline

/-- Rewrites `phase`'s origin map so that each inlined copy of a runtime procedure's check is
    reported at its call site instead of on the runtime's check. Each copy becomes a line of its
    own (`AssertOrigin.generated`), the same way a precondition checked at a call is reported.
    The user then sees their own line, and each call keeps its own verdict. Inlined copies of
    other callees keep the phase's original map. -/
def reportRuntimeCopiesAtCallSites (phase : Core.PipelinePhase) : Core.PipelinePhase :=
  match phase.phase.origin with
  | none => phase
  | some o =>
    let origin (a : Imperative.AssertId Core.Expression) : Core.AssertOrigin :=
      match o a with
      | .of b => if (Imperative.getFileRange b.md).map (·.file) == some StrataPython.pythonRuntimeLaurelPartFile
          then .generated a else .of b
      | other => other
    { phase with phase := { phase.phase with origin := some origin } }

/-- The phase of the default Core order of `options` after which `buildVerificationPipeline`
    places the bug-finding phases. Under `--vcgen symexec`, which verifies the control-flow bodies
    Laurel emits, it is type checking; under the other modes it is the check that no body is a
    CFG, after which the inlining phases may assume structured bodies. -/
public def inlineAnchorPhase (options : Core.VerifyOptions) : String :=
  if options.vcgen matches .symexec _ then "typeCheck" else "assertNoCFGBodies"

/-- The pipeline this front end verifies with: the default Core order, with the
    bug-finding phases placed where the calls are not yet eliminated (`inlineAnchorPhase`).
    Verification must be given the same options, since the filter phases read them. -/
public def buildVerificationPipeline (options : Core.VerifyOptions)
    (inlinePhases : List Core.PipelinePhase) :
    Except String (Core.ValidatedPipeline Core.ProgramFactSet.empty) :=
  Strata.Core.splicePhasesAfter (inlineAnchorPhase options)
    (inlinePhases.map reportRuntimeCopiesAtCallSites)
    (Strata.Core.corePipelinePhases (options := options)
      (moreFns := StrataPython.RuntimeFactory))
    |>.bind Strata.Core.validatePipeline

/-- The user error for options under which `buildVerificationPipeline` cannot assemble the
    pipeline, or `none` when it can: the default orders of `--vcgen usp` and `uwp` run no
    `inlineAnchorPhase`, and those of the Lean modes do not deliver what the verification back
    end requires. Decided on the pipeline without the bug-finding phases, which only need a
    place after `inlineAnchorPhase`. -/
public def unsupportedVCGenIssue? (options : Core.VerifyOptions) : Option String :=
  match buildVerificationPipeline options [] with
  | .ok _ => none
  | .error e =>
    -- The validation report of a Lean mode lists every fact the back end misses, so the message
    -- states the reason more briefly instead.
    let reason := if options.vcgen.isLean then
        "pyAnalyzeLaurel checks its obligations with an SMT solver, which the Lean modes do not use"
      else s!"its verification pipeline cannot be assembled under it ({e})"
    some s!"pyAnalyzeLaurel does not support --vcgen {options.vcgen.flagName}: {reason}. Use \
      --vcgen symexec."

/-- The outcome of the full pyAnalyzeLaurel pipeline.
    Error details are derived from the accumulated messages in PipelineContext. -/
public inductive PyAnalyzeOutcome where
  /-- Pipeline completed verification successfully. -/
  | verified (vcResults : _root_.Core.VCResults) (coreProgram : Core.Program)
  /-- Pipeline aborted due to a fatal error. -/
  | failed

/-- Configuration for the pyAnalyzeLaurel pipeline. -/
public structure PyAnalyzeConfig where
  filePath : String
  specDir : System.FilePath
  dispatchModules : Array String := #[]
  pyspecModules : Array String := #[]
  sourcePath : Option String := none
  verifyOptions : Core.VerifyOptions
  entryPoint : Core.EntryPoint := Core.EntryPoint.roots
  isBugFinding : Bool := true
  outputMode : OutputMode := .default
  skipVerification : Bool := false
  profilePipeline : Bool := true
  metricsHandle : Option IO.FS.Handle := none
  mkDischarge : Core.MkDischargeFn := Core.mkDischargeFn
  /-- When true, route Python→Core through the V2 pipeline (Resolution → Translation →
      Elaboration → resolve+coerce → laurel passes → Core), bypassing the old
      `pythonAndSpecToLaurel`. -/
  useV2 : Bool := false

/-- The procedures of `coreProgram` that bug-finding verification checks, and the phase that
    inlines callees into them: the user procedures, those located in `userSourcePaths`, and every
    opaque user procedure with a body. A user run trusts the contracts of the prelude's opaque
    procedures; their bodies are verified once, in CI. -/
public def chooseBugFindingRoots (coreProgram : Core.Program) (userSourcePaths : List String)
    (entryPoint : Core.EntryPoint) : List String × Core.PipelinePhase :=
  let (_, userProcNames) := StrataPython.splitProcNames coreProgram userSourcePaths
  Core.chooseEntryProceduresAndBuildInlinePhases coreProgram userProcNames entryPoint

private def runPipeline (config : PyAnalyzeConfig)
    : PipelineM (PyAnalyzeOutcome × Statistics) := do
  let uri := config.sourcePath.getD config.filePath

  let (coreProgram, laurelPassStats) ←
    if config.useV2 then
      withPhase "pyAnalyzeV2ToCore" do
        let ctx ← read
        let v2Result ← StrataPython.pyAnalyzeV2ToCore config.filePath config.sourcePath
          config.verifyOptions.keepAllFilesPrefix config.specDir
          config.dispatchModules config.pyspecModules (some ctx) |>.toBaseIO
        match v2Result with
        | .ok (.ok (some core, diags)) =>
          let phase ← getPhase
          for msg in PipelineMessage.fromMessages phase diags do
            addMessage msg
            if msg.kind.impact.isFatal then throw ()
          pure (core, ({} : Statistics))
        | .ok (.ok (none, diags)) =>
          -- No Core produced. Surface the underlying diagnostics with THEIR OWN kinds — a
          -- user error (e.g. a reserved-name binding, or an unresolved reference) stays a user
          -- error (routed to the user-code-error bucket, reported as "User error"), and must
          -- not be relabeled a `.laurelToCoreError` internal failure. A fatal diagnostic aborts
          -- via `throw`. Only when there is no diagnostic to explain the empty result do we
          -- synthesize an internal error (the soundness backstop: a discarded program must
          -- carry at least one error).
          let phase ← getPhase
          let msgs := PipelineMessage.fromMessages phase diags
          for msg in msgs do
            addMessage msg
            if msg.kind.impact.isFatal then throw ()
          -- A known-limitation diagnostic (e.g. a deliberately rejected construct,
          -- reported as `RESULT: Known limitation` by the CLI) explains the empty
          -- result just as a fatal one does: abort without synthesizing an
          -- internal error on top of it.
          if msgs.any (·.kind.impact == .knownLimitation) then throw ()
          emitMessageAndAbort (file := uri) .laurelToCoreError
            "V2 pipeline produced no Core and no fatal diagnostic explains why"
        | .ok (.error msg) =>
          emitMessageAndAbort (file := uri) .laurelToCoreError s!"V2 pipeline failed: {msg}"
        | .error e =>
          emitMessageAndAbort (file := uri) .laurelToCoreError s!"V2 pipeline IO error: {e}"
    else do
      let combinedLaurel ← withPhase "pythonAndSpecToLaurel" do
        StrataPython.pythonAndSpecToLaurel
          (specDir := config.specDir)
          config.filePath config.dispatchModules config.pyspecModules config.sourcePath
      if config.outputMode == .verbose then
        let _ ← (show IO Unit from do
          IO.println "---- BEGIN Laurel Program ----"
          IO.println (toString (Std.format combinedLaurel))
          IO.println "---- END Laurel Program ----").toBaseIO
      withPhase "laurelToCore" do
        let ctx ← read
        let laurelResult ←
          StrataPython.translateCombinedLaurelWithLowered combinedLaurel
            (keepAllFilesPrefix := config.verifyOptions.keepAllFilesPrefix)
            (pipelineCtx := some ctx) |>.toBaseIO
        match laurelResult with
        | .ok (coreOpt, diags, _, stats) =>
          let phase ← getPhase
          for msg in PipelineMessage.fromMessages phase diags do
            addMessage msg
            if msg.kind.impact.isFatal then throw ()
          match coreOpt with
          | some core => pure (core, stats)
          | none =>
            -- As in the V2 branch: a known-limitation diagnostic explains the missing Core
            -- program, so abort without adding an internal error on top of it.
            if diags.any (·.kind.impact == .knownLimitation) then throw ()
            emitMessageAndAbort (file := uri) .laurelToCoreError s!"Laurel to Core translation failed: {diags}"
        | .error e =>
          emitMessageAndAbort (file := uri) .laurelToCoreError s!"Laurel translation error: {e}"

  if config.outputMode == .verbose then
    let _ ← (show IO Unit from do
      IO.println "---- BEGIN Core Program ----"
      IO.println (toString coreProgram)
      IO.println "---- END Core Program ----").toBaseIO

  if config.skipVerification then
    return (PyAnalyzeOutcome.verified #[] coreProgram, laurelPassStats)

  let verifyResult ← withPhase "verification" do
    let ctx ← read
    let userSourcePath := config.sourcePath.getD config.filePath
    let (_, userProcNames) := StrataPython.splitProcNames coreProgram [userSourcePath]
    let (proceduresToVerify, inlinePhases) :=
      if config.isBugFinding then
        let (p, i) := chooseBugFindingRoots coreProgram [userSourcePath] config.entryPoint
        (p, [i])
      else (userProcNames, [])
    let verifyOptions :=
      { config.verifyOptions with proceduresToVerify := some proceduresToVerify }
    match buildVerificationPipeline verifyOptions inlinePhases with
    | .error e =>
      emitMessageAndAbort (file := uri) .verificationError
        s!"Cannot assemble a verification pipeline: {e}"
    | .ok pipeline =>
      Strata.Core.verifyProgram coreProgram verifyOptions
          (moreFns := StrataPython.RuntimeFactory)
          (externalPhases := [Strata.frontEndPhase])
          (pipeline := some pipeline)
          (mkDischarge := config.mkDischarge)
          (pipelineCtx := some ctx)
          |>.toBaseIO

  let vcResults ←
    match verifyResult with
    | .ok r =>
      -- One source check that the Laurel translation emitted as several Core assertions with
      -- one location is reported once.
      pure r.mergeSameDisplay
    | .error msg =>
      emitMessageAndAbort (file := uri) .verificationError msg

  for vcResult in vcResults do
    match vcResult.outcome with
    | .error (.encoding msg) =>
      emitMessageAndAbort (file := uri) .verificationError msg
    | .error (.solverTimeout msg) =>
      emitMessage .verificationTimeout msg
    | .error (.solverCrash msg) =>
      emitMessageAndAbort (file := uri) .verificationError msg
    | .ok _ => pure ()

  return (PyAnalyzeOutcome.verified vcResults coreProgram, laurelPassStats)

/-- Run the full pyAnalyzeLaurel pipeline: Python+PySpec to Laurel,
    Laurel to Core, then SMT verification.

    Accumulates pipeline messages from all phases. The caller is responsible
    for inspecting the outcome and accumulated messages to determine exit codes. -/
public def runPyAnalyzePipeline (config : PyAnalyzeConfig)
    : IO (PyAnalyzeOutcome × Statistics × PipelineContext) := do
  let ctx ← PipelineContext.create
    (outputMode := config.outputMode)
    (profilePipeline := config.profilePipeline)
    (metricsHandle := config.metricsHandle)
  let result ← runPipeline config |>.run ctx |>.toBaseIO
  match result with
  | .ok (outcome, stats) => return (outcome, stats, ctx)
  | .error () => return (.failed, {}, ctx)

end StrataPython.Pipeline
