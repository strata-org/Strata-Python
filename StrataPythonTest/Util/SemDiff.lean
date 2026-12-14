/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import StrataDyn.Exec.Diff
public meta import StrataPython.Dyn.Sem.Invariant

/-! # One program against CPython

The verdict of one Python program: its trace under the Python semantics (`pydyn run`, the
compiled binary) against CPython 3.12's (`StrataPythonTest/Dyn/trace.py`).  Each differential
test keeps its own CPython traces and its own verdict file (`Strata.Dyn.Exec.Diff`), and calls
`verdict` for each program.  `checkCases` instead runs a short list of programs that a test file
holds, each with its expected verdict, against a live run of CPython, with no trace or verdict file.

CPython runs each program twice, with `PYTHONHASHSEED` 0 and 1 (`cpythonTrace`).  If the two
traces differ, CPython's text holds both, each after a line `--- PYTHONHASHSEED=N`, with every
address `0x…` replaced by `0x?`, and the semantics must stop with a gap on the program.

A run that stops with a gap must agree with CPython up to the gap, with both of CPython's traces
when there are two: its output is the beginning of CPython's, and if the gap comes after the output, the output and the sections before the gap are
CPython's.  So a gap can't hide a wrong output or a wrong exception before it.  A trace's header
`--- stdout <n>` gives the length of the output, so a line that the program prints is never taken
for a section's header.

The parser refuses every program that CPython's compiler refuses, so a run that the parser stops
with a syntax error (`Ours.refused`) gets the verdict `syntax`, as when the translator reports
one, and only if CPython doesn't compile the program either.
-/

public meta section

namespace StrataPython.SemDiff

open Strata.Dyn.Exec

/-- The script that prints CPython's trace. -/
def traceScript : System.FilePath := "StrataPythonTest" / "Dyn" / "trace.py"

/-- The compiled `pydyn`. -/
def pydynPath : System.FilePath := ".lake" / "build" / "bin" / "pydyn"

/-- The header of CPython's first trace when its two runs differ. -/
def twoRunsHeader : String := "--- PYTHONHASHSEED=0\n"

/-- CPython's trace says that CPython does not compile the program. -/
def syntaxTrace : String := "--- syntax error\n"

/-- The start of the line that ends CPython's trace when the run can't agree, and only the first `n`
characters of its output are compared: the rest may differ, since something runs at its teardown (a
finalizer, a thread, a hook) that the tracer doesn't reproduce, or the program reaches the
interpreter's runtime.  The output of a program that reaches the runtime may differ before `n` too;
that can only turn its gap into a failure. -/
def teardownHeader : String := "--- teardown after "

/-- CPython's trace without its last line `--- teardown after <n>`, and `n`; `none` for a trace
without that line.  The line can't come from the program's output, whose length is in its header,
nor from a global, whose line holds " = ". -/
def splitTeardown (trace : String) : Option (Nat × String) :=
  match (trace.splitOn "\n").reverse with
  | "" :: last :: rest => do
    let n ← (last.dropPrefix? teardownHeader).bind (·.toString.toNat?)
    pure (n, "\n".intercalate (rest.reverse ++ [""]))
  | _ => none

/-- `text` with each address `0x` followed by hex digits replaced by `0x?`. -/
def maskAddresses (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let mut out := ""
  let mut i := 0
  while h : i < cs.size do
    if cs[i] == '0' && cs[i + 1]? == some 'x' &&
        (cs[i + 2]?.map Char.isHexDigit).getD false then
      out := out ++ "0x?"
      i := i + 2
      while j : i < cs.size do
        if cs[i].isHexDigit then i := i + 1 else break
    else
      out := out.push cs[i]
      i := i + 1
  return out

/-- A trace's output, which its header `--- stdout <n>` says is `n` characters long, and the
sections after it; `none` for a trace that doesn't start with that header. -/
def splitOutput (trace : String) : Option (String × String) := do
  let header := (trace.splitOn "\n").head!
  let n ← (header.dropPrefix? "--- stdout ").bind (·.toString.toNat?)
  let body := (trace.drop (header.length + 1)).toString
  -- The output, then the newline that ends the section.
  pure ((body.take n).toString, (body.drop (n + 1)).toString)

/-- A trace whose output is `out`, followed by the sections `rest`. -/
def traceOf (out rest : String) : String := s!"--- stdout {out.length}\n{out}\n{rest}"

/-- `trace` with its addresses masked, its header giving the masked output's length. -/
def maskTrace (trace : String) : String :=
  match splitOutput trace with
  | some (out, rest) => traceOf (maskAddresses out) (maskAddresses rest)
  | none => maskAddresses trace

/-- CPython's text from its runs with `PYTHONHASHSEED` 0 and 1: the trace if they agree, else both
masked, each after a line `--- PYTHONHASHSEED=N`. -/
def joinRuns (t0 t1 : String) : String :=
  if t0 == t1 then t0
  else s!"{twoRunsHeader}{maskTrace t0}--- PYTHONHASHSEED=1\n{maskTrace t1}"

/-- CPython's two traces in the text that `joinRuns` gives when its runs differ, for `judge` to
check each one: the first run, up to the first separator line after its output (whose header
`--- stdout <n>` gives its length, so its printed text is never taken for that line), then every
text after a later separator line that reads as a trace. The program can print the separator in
an exception's message or a global's name, so the real second run is one of those, and checking
all of them never passes a run that the real one fails. A text that doesn't have this shape gives
`[""]`, which no run agrees with. -/
def splitRuns (theirs : String) : List String :=
  let body := (theirs.drop twoRunsHeader.length).toString
  let sep := "--- PYTHONHASHSEED=1\n"
  match splitOutput body with
  | some (out, rest) =>
    match rest.splitOn sep with
    | r0 :: more@(_ :: _) =>
      let seconds := (List.range more.length).filterMap fun k =>
        let t := sep.intercalate (more.drop k)
        if (splitOutput t).isSome then some t else none
      if seconds.isEmpty then [""] else traceOf out r0 :: seconds
    | _ => [""]
  | none => [""]

/-- The seconds that CPython's run of a program may take. -/
def cpythonSeconds : Nat := 60

/-- The fuel of the semantics' run of a program whose CPython run doesn't end in time. -/
def endlessFuel : Nat := 1000000

/-- CPython's text for a program whose run doesn't end within `cpythonSeconds`. -/
def endlessTrace : String := s!"--- does not end within {cpythonSeconds} s\n"

/-- CPython's text for `pyFile`: its trace, or both traces if its runs with `PYTHONHASHSEED` 0
and 1 differ, or `endlessTrace` if a run doesn't end within `seconds`. -/
def cpythonTrace (pythonCmd pyFile : System.FilePath) (seconds : Nat := cpythonSeconds) :
    IO String := do
  let traceWith (seed : String) : IO (Option String) := do
    let start ← IO.monoMsNow
    let r ← IO.Process.output {
      cmd := "timeout"
      args := #["-k", "5", toString seconds, pythonCmd.toString, traceScript.toString,
        pyFile.toString]
      env := #[("PYTHONHASHSEED", some seed), ("PYTHONDONTWRITEBYTECODE", some "1")] }
    -- `timeout` exits 124 when it stopped the run with SIGTERM at the limit, and 137 when the run
    -- ignored SIGTERM and `timeout` killed it 5 s later.  A run also exits 137 when anything else
    -- kills it with SIGKILL, so a run counts as endless only if it lasted until the limit; one
    -- killed by anything else after the limit (the OOM killer, a SIGKILL during the 5 s grace) also
    -- counts as endless, since it did last that long.
    let lasted := (← IO.monoMsNow) - start ≥ seconds * 1000
    if (r.exitCode == 124 || r.exitCode == 137) && lasted then return none
    unless r.exitCode == 0 do
      throw <| .userError s!"{pyFile}: trace.py failed with exit code {r.exitCode}:\n{r.stderr}"
    return some r.stdout
  let some t0 ← traceWith "0" | return endlessTrace
  let some t1 ← traceWith "1" | return endlessTrace
  return joinRuns t0 t1

/-- The sections of a trace after its output, before its first gap line, and the gap's message.
The search skips the output, so a line that the program printed is never taken for a gap. -/
def splitGap (trace : String) : Option (String × String × String) := do
  let (out, rest) ← splitOutput trace
  let lines := rest.splitOn "\n"
  let i ← lines.findIdx? (·.startsWith "--- gap ")
  pure (out, "\n".intercalate (lines.take i), ((lines[i]!).drop 8).toString)

/-- The message of the first gap of a trace. -/
def gapOf (trace : String) : Option String := (splitGap trace).map (·.2.2)

/-- The first line of a trace, after its output, that reports a fault other than a gap. -/
def faultOf (trace : String) : Option String := do
  let (_, rest) ← splitOutput trace
  (rest.splitOn "\n").find? (·.startsWith "--- fault ")

/-- Whether a run that stops with a gap agrees with CPython's trace `theirs` up to the gap: a gap
right after the output needs only a prefix of CPython's output, and a later gap the whole output
and the sections before it.  A gap in the outcome after the line `raised <ExcType>` needs CPython's
outcome to raise that type. Every check on CPython's sections is a prefix test, which a longer
text also passes: `splitRuns` may cut a run's sections early, and that is sound only while this
holds.  With `upTo` some `n`, only the first `n` characters of each output are compared. -/
def agreesBefore (out before theirs : String) (upTo : Option Nat := none) : Bool :=
  match splitOutput theirs with
  | none => false
  | some (out', rest') =>
    let (out, out') := match upTo with
      | some n => (out.take n, out'.take n)
      | none => (out, out')
    if before.isEmpty then out'.startsWith out
    -- A gap in the outcome after `raised <ExcType>`: CPython's line goes on with `: <str>`.  Only
    -- the line right after the outcome's header is that line; a global may start with "raised ".
    else if (match (before.splitOn "\n").reverse with
        | l :: "--- outcome" :: _ => l.startsWith "raised "
        | _ => false) then
      out == out' && rest'.startsWith (before ++ ": ")
    else out == out' && rest'.startsWith (before ++ "\n")

/-- `agreesBefore` against CPython's trace `theirs`, whose line `--- teardown after <n>`, if it
has one, limits the comparison of the outputs to their first `n` characters: only those are
`python FILE`'s. -/
def agreesBeforeTrace (out before theirs : String) : Bool :=
  match splitTeardown theirs with
  | some (n, theirs') => agreesBefore out before theirs' (some n)
  | none => agreesBefore out before theirs

/-- What `pydyn run` gave. -/
inductive Ours where
  /-- The run's trace. -/
  | trace (text : String)
  /-- The translator reported a syntax error. -/
  | syntax
  /-- The parser refused the program with a syntax error, so the translator didn't run. -/
  | refused
  /-- The translator rejected these constructs. -/
  | unsupported (constructs : List String)

/-- What the diagnostics that `pydyn run` printed when it rejected a program say: a syntax error,
or the constructs that the translator doesn't support; or why they say neither, which fails the
test: an internal error of the translator, or a line that is no diagnostic of either kind. -/
def readRejection (stdout : String) : Except String Ours := do
  let lines := (stdout.splitOn "\n").filter (!·.isEmpty)
  if let some l := lines.find? (·.startsWith "-- internal error: ") then
    throw s!"the translator reports an internal error: {l}"
  if lines.any (·.startsWith "-- syntax error: ") then return .syntax
  if lines.isEmpty then throw "the translator rejects the program with no diagnostic"
  -- Each line is `-- unsupported: <construct> is not supported at <range>`.
  let constructs ← lines.mapM fun l => match l.dropPrefix? "-- unsupported: " with
    | some rest => pure (rest.toString.splitOn " is not supported").head!
    | none => throw s!"the translator prints a line that is no diagnostic: {l}"
  return .unsupported constructs.eraseDups

/-- What `pydyn run` on `pyFile` gave, from its exit status and output: the run's trace (status 0),
the parser's refusal of the program with a syntax error (status 2, with the parser's message about
`pyFile`), or the translator's diagnostics (status 1, `readRejection`); or why it gave none of
these, which fails the test. -/
def readRun (pyFile : System.FilePath) (exitCode : UInt32) (stdout stderr : String) :
    Except String Ours := do
  if exitCode == 0 then return .trace stdout
  if exitCode == 2 && (stderr.splitOn "\n").contains s!"pydyn run: {pyFile} parse error:" then
    return .refused
  unless exitCode == 1 do
    throw s!"pydyn run failed ({exitCode}):\n{stdout}{stderr}"
  readRejection stdout

/-- Run `pydyn run` on `pyFile`: what it gave, and its log, its standard output then its standard
error. -/
def runOursLogged (pyFile : System.FilePath) (pydyn : System.FilePath := pydynPath)
    (fuel : Option Nat := none) : IO (Ours × String) := do
  let fuelArgs := match fuel with | some n => #["--fuel", toString n] | none => #[]
  let r ← IO.Process.output { cmd := pydyn.toString, args := #["run", pyFile.toString] ++ fuelArgs }
  match readRun pyFile r.exitCode r.stdout r.stderr with
  | .ok o => return (o, r.stdout ++ r.stderr)
  | .error e => throw <| .userError s!"{pyFile}: {e}"

/-- Run `pydyn run` on `pyFile`. -/
def runOurs (pyFile : System.FilePath) (pydyn : System.FilePath := pydynPath)
    (fuel : Option Nat := none) : IO Ours :=
  return (← runOursLogged pyFile pydyn fuel).1

/-- The verdict of the program `name` from what `pydyn run` gave and CPython's text `theirs`
(`cpythonTrace`), with `known` its documented difference; or the reason the test fails on it.  A
documented difference holds only for the run's pinned trace. -/
def judge (name : String) (ours : Ours) (theirs : String) (known : Option Diff.Known) :
    Except String Diff.Verdict :=
  match ours with
  | .syntax =>
    if theirs == syntaxTrace then .ok .syntax
    else .error s!"{name}: the translator reports a syntax error, but CPython compiles it"
  | .refused =>
    if theirs == syntaxTrace then .ok .syntax
    else .error s!"{name}: the parser refuses the program with a syntax error, but CPython \
      compiles it"
  | .unsupported cs =>
    if theirs == syntaxTrace then
      .error s!"{name}: CPython reports a syntax error, but the translator only rejects \
        {", ".intercalate cs}"
    else .ok (.gap s!"the translator does not support {", ".intercalate cs}")
  | .trace ours =>
    let twoRuns := theirs.startsWith twoRunsHeader
    let outOfFuel := ((splitOutput ours).map (·.2.splitOn "\n")).any (·.contains "--- out of fuel")
    if theirs == syntaxTrace then
      .error s!"{name}: CPython reports a syntax error, but the program runs"
    else if (splitOutput ours).isNone then
      .error s!"{name}: the run's trace has no output section"
    else if let some msg := (gapOf ours).filter StrataPython.Dyn.Sem.isModelInvariant then
      -- A precondition of the model itself doesn't hold: a bug in the model, never an allowed gap.
      .error s!"{name}: the run breaks a model invariant: {msg}"
    else if let some line := faultOf ours then
      -- A fault other than a gap is a wrong ending, after which ref-to-reg keeps nothing: it is a
      -- bug, whatever the verdict file says.
      .error s!"{name}: the run ends with a fault: {line}"
    else if theirs == endlessTrace then
      -- CPython's run doesn't end: ours must not end with a result either.
      if outOfFuel || (gapOf ours).isSome then
        .ok (.gap "CPython's run does not end in time, so the outputs are not compared")
      else .error s!"{name}: the run ends, but CPython's doesn't"
    else if outOfFuel then
      .error s!"{name}: the run is out of fuel"
    else if let some (out, before, msg) := splitGap ours then
      -- Up to the gap, our trace is CPython's.  With two different runs, it is the trace of each
      -- run, so the gap comes before the first point where the runs differ.  Our trace stays
      -- unmasked: CPython's masked `0x?` can't tell `0x1f` from `0x20`, so a printed hex number
      -- before such a gap fails, visibly, rather than pass unchecked.  Two runs are compared in
      -- full, without their teardown lines: `splitRuns` may end the first run at a line that the
      -- program printed, so a teardown line before it may be the program's.
      let ok := if twoRuns then
          (splitRuns theirs).all fun r => agreesBefore out before (((splitTeardown r).map (·.2)).getD r)
        else agreesBeforeTrace out before theirs
      if ok then .ok (.gap msg)
      else .error s!"{name}: the run differs from CPython's before its gap\n--- ours\n{ours}\
        --- CPython\n{theirs}"
    else if twoRuns then
      .error s!"{name}: CPython's two runs differ, but the run doesn't stop with a gap"
    else if let some (n, theirs') := splitTeardown theirs then
      -- Only CPython's first `n` characters of output are in `python FILE`'s order, so the run
      -- can't agree: it gets a gap if it agrees with CPython up to there, and in its outcome and
      -- its globals.
      match splitOutput ours, splitOutput theirs' with
      | some (out, rest), some (out', rest') =>
        if n ≤ out.length && out.take n == out'.take n && rest == rest' then
          .ok (.gap s!"CPython's output is compared only up to its first {n} characters")
        else .error s!"{name}: the run differs from CPython's before CPython's teardown\n\
          --- ours\n{ours}--- CPython\n{theirs}"
      | _, _ => .error s!"{name}: a trace has no output section"
    else match Diff.classify ours theirs known with
      | .ok v => .ok v
      | .error e => .error s!"{name}: {e}\n--- ours\n{ours}--- CPython\n{theirs}"

/-- The documented difference of the program `name`, if its pinned verdict (`pinned`) is `known`:
the reason, with the run's own trace that its golden `pin` pins, or with none in update mode, so
that any trace is accepted and can be written there; or why the test fails on it. -/
def knownOf (pinned : Array Diff.Entry) (name : String) (pin : System.FilePath) (update : Bool) :
    IO (Except String (Option Diff.Known)) := do
  let some r := pinned.findSome? (fun e =>
      if e.path == name then match e.verdict with | .known r => some r | _ => none else none)
    | return .ok none
  if update then return .ok (some ⟨r, none⟩)
  if ← pin.pathExists then return .ok (some ⟨r, some (← IO.FS.readFile pin)⟩)
  return .error s!"{name}: missing {pin}; run with SEM_UPDATE=1"

/-- The verdict of the program `pyFile`, named `name`, against CPython's text `theirs`
(`cpythonTrace`), with `known` its documented difference (`judge`); or the reason the test fails
on it; and the run's log (`runOursLogged`). -/
def verdictLogged (name : String) (pyFile : System.FilePath) (theirs : String)
    (known : Option Diff.Known) (pydyn : System.FilePath := pydynPath) :
    IO (Except String Diff.Verdict × String) := do
  let (ours, log) ← runOursLogged pyFile pydyn
  return (judge name ours theirs known, log)

/-- The verdict of the program `pyFile`, named `name`, against CPython's text `theirs`
(`cpythonTrace`), with `known` its documented difference (`judge`); or the reason the test fails
on it. -/
def verdict (name : String) (pyFile : System.FilePath) (theirs : String) (known : Option Diff.Known)
    (pydyn : System.FilePath := pydynPath) : IO (Except String Diff.Verdict) :=
  return (← verdictLogged name pyFile theirs known pydyn).1

/-- Runs each program of `cases` (a name, its expected verdict and its source) with `pydyn run` and
with CPython `pythonCmd`.  It prints how many programs got their expected verdict, then each
failure, and throws an error that names `test` unless all did. -/
def checkCases (test : String) (pythonCmd : System.FilePath)
    (cases : List (String × Diff.Verdict × String)) : IO Unit := do
  unless ← pydynPath.pathExists do
    throw <| .userError s!"{pydynPath} is missing: build it with `lake build pydyn`"
  IO.FS.withTempDir fun tmp => do
    let mut failures : Array String := #[]
    for (name, want, src) in cases do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      match judge name (← runOurs file) (← cpythonTrace pythonCmd file) none with
      | .ok v => unless v == want do failures := failures.push s!"{name}: {repr v}"
      | .error e => failures := failures.push e
    IO.println s!"{test}: {cases.length - failures.size}/{cases.length} as expected"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"{test}: {failures.size} failure(s)"

end StrataPython.SemDiff
