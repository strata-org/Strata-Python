/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.Inline
meta import StrataPython.Dyn.Sem.Run
meta import StrataDyn.RefToReg
meta import StrataPython.Dyn.Env
meta import StrataDyn.Env.WF
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataPythonTest.Util.SemDiff

/-! # Inlined modules run as their originals do, on Dyn's machine

The inlining stage's trusted entry says that the module after inlining makes the same calls of model
functions as the module before it, in the same order and with equal arguments, and that `main` ends
the same way. This test checks it on Dyn's machine (`Sem.runModuleThen`), not on CPython: each module
runs before and after `Inline.stageWith`, and the two runs must print the same output and end the
same way (the trace up to its globals, which differ: the helpers' globals are gone after inlining).
Each program's last line `main()` becomes `import builtins` and
`builtins.print(builtins.repr(main()))` first, so that the output shows what `main` returns, and no
global of the program can stand in for `print` or `repr`. Apart from the runs of `stopsAtImport`
below, neither trace may have a gap, in its outcome or in its globals, and neither run may fault
otherwise or run out of fuel. Small programs check the test itself: one whose only gap is in its
globals, and one whose `main` never ends, which the test must refuse; one that prints the lines of a
trace's headers, which must neither end the compared part of its trace early nor count as a gap; one
whose `main` returns a helper's result, which the compared part must show; and one whose helper
stops with a gap after a print, where both runs must stop with that gap after that print. One more
program pins the difference that the trusted entry allows at the depth limit: its helper compares
two lists nested 8,996 deep, so the run before inlining stops with a gap at the C depth limit, and
the copy, which runs a frame shallower, gives the result.

* The demo scripts `NAME.py` of `StrataPythonTest/Dyn/inline/`, each run after
  `diff/NAME.stubs.tmpl` and without its imports. The stubs file has stand-ins for the AWS models and
  the task's functions that print each call, and `SCEN = @SCEN@`, which picks one of the answer
  scenarios that its line `# scenarios:` counts. Its line `# helpers:` names the script's helpers;
  the stand-ins stay as they are. Each scenario must make at least one AWS call, and each scenario
  from the one that its line `# calls from scenario N: P` names must print a line that starts with
  `P`, the trace of a call that only a helper makes, so that the scenario runs that helper's copy.
* Every program of `StrataPythonTest/Dyn/inline/` whose listed outcome inlines a helper, with every
  function other than the module body and `main` as a helper (`Inline.stage`). The runs of the two
  scripts of `stopsAtImport` must instead stop with a gap at the import of the AWS models, before
  any inlined code runs; the templates of the first item run these scripts.
-/

namespace StrataPython.DynInlineDiffTest

open StrataPython.Dyn.PyTranslate (translate)
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython inlinesHelpers readInlineList)
open Strata.Dyn

private meta def inlineDir : System.FilePath := "StrataPythonTest" / "Dyn" / "inline"
private meta def diffDir : System.FilePath := inlineDir / "diff"

/-- The inlined programs of the corpus whose runs stop at the import of a model module: the
templates in `diff/` run these scripts with stand-ins for the models. -/
private meta def stopsAtImport : List String := ["d01_first_draft", "d02_repair"]

/-- The module that `py` translates to, after ref-to-reg. -/
private meta def moduleOf (pythonCmd tmpDir py : System.FilePath) :
    IO (Except String (Module StrataPython.Dyn.Py.env Info)) := do
  let ionPath ← compilePython pythonCmd py tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .error msg => return .error s!"Failed to read Ion: {msg}"
  | .ok stmts =>
    let r := translate "__main__" stmts
    unless r.diagnostics.isEmpty do
      return .error s!"translation: {"; ".intercalate (r.diagnostics.map (·.message)).toList}"
    match refToReg r.module with
    | .ok m => return .ok m
    | .error es => return .error s!"ref-to-reg: {es.map (·.2)}"

/-- The trace of a run of `m` that may take `fuel` steps. -/
private meta def run (m : Module StrataPython.Dyn.Py.env Info)
    (fuel : Nat := ({} : StrataPython.Dyn.Sem.RunOptions).fuel) : String :=
  StrataPython.Dyn.Sem.runModuleThen m (.str (.str .base "__main__") "<module>") "__main__" []
    { fuel }

/-- The part of a trace before its globals: its output, whose length its header `--- stdout <n>`
gives, so that a printed line is never taken for a section's header, then its sections up to the
line `--- globals`. -/
private meta def beforeGlobals (t : String) : String :=
  match StrataPython.SemDiff.splitOutput t with
  | some (out, rest) => StrataPython.SemDiff.traceOf out
      ("\n".intercalate ((rest.splitOn "\n").takeWhile (· != "--- globals")))
  | none => t

/-- The lines of a trace's sections after its output, so that a printed line is never taken for a
gap's line. -/
private meta def sectionLines (t : String) : List String :=
  match StrataPython.SemDiff.splitOutput t with
  | some (_, rest) => rest.splitOn "\n"
  | none => t.splitOn "\n"

/-- Run `m` before and after the stage with `helpers` (or `stage`, with none named), and compare;
`gapAtImport` says whether both runs must stop with a gap at the import of a model module, `gap`
whether each trace must have exactly that one gap, and otherwise neither trace may have a gap, in
its outcome or in its globals. Neither run may fault otherwise, nor run out of its `fuel`. With
`needAws`, the output must show an AWS call, and a line that starts with each of `needs`. -/
private meta def compare (what : String) (m : Module StrataPython.Dyn.Py.env Info)
    (helpers : Option (Array Name)) (needAws : Bool) (gapAtImport : Bool := false)
    (fuel : Nat := ({} : StrataPython.Dyn.Sem.RunOptions).fuel) (needs : List String := [])
    (gap : Option String := none) : Except String Unit := do
  let outcome := match helpers with
    | some hs => StrataPython.Dyn.Inline.stageWith m hs #[]
    | none => StrataPython.Dyn.Inline.stage m #[]
  let m' ← match outcome with
    | .ok m' r => if r.copies.isEmpty then throw s!"{what}: nothing inlined" else pure m'
    | .refused rule _ msg => throw s!"{what}: refused {rule}: {msg}"
    | .internal msg => throw s!"{what}: internal: {msg}"
  let ta := run m fuel
  let tb := run m' fuel
  let a := beforeGlobals ta
  let b := beforeGlobals tb
  unless a == b do throw s!"{what}: the runs differ:\n--- before\n{a}\n--- after\n{b}"
  -- The gaps in the sections of both traces, the globals included: a global that can't be rendered
  -- prints a gap in the globals.
  let lines := sectionLines ta ++ sectionLines tb
  let faults := lines.filter fun l => l.startsWith "--- fault " || l == "--- out of fuel"
  unless faults.isEmpty do throw s!"{what}: a run faults: {faults}"
  let gaps := lines.filter (·.startsWith "--- gap ")
  if let some g := gap then
    let gapsOf (t : String) := (sectionLines t).filter (·.startsWith "--- gap ")
    unless gapsOf ta == [s!"--- gap {g}"] && gapsOf tb == [s!"--- gap {g}"] do
      throw s!"{what}: the runs don't stop with the one gap {g}: {gaps}"
  else if gapAtImport then
    unless gaps.all (·.startsWith "--- gap import of module ") && !gaps.isEmpty do
      throw s!"{what}: the run doesn't stop at the import of a model module: {ta}"
  else unless gaps.isEmpty do throw s!"{what}: a trace has a gap: {gaps}"
  let out := a.splitOn "\n"
  if needAws && !(out.any (·.startsWith "aws ")) then
    throw s!"{what}: no AWS call ran"
  for n in needs do
    unless out.any (·.startsWith n) do throw s!"{what}: no line starts with {n}"

/-- The rest of the line of a stubs file that starts with `# key:`, trimmed. -/
private meta def field? (text key : String) : Option String :=
  (text.splitOn "\n").findSome? fun l =>
    (l.dropPrefix? s!"# {key}:").map (·.toString.trimAscii.toString)

/-- The helpers that a stubs file names on its line `# helpers:`. -/
private meta def helpersOf (text : String) : Array Name :=
  match field? text "helpers" with
  | some line =>
    (line.splitOn ",").toArray.filterMap fun n =>
      let n := n.trimAscii.toString
      if n.isEmpty then none else some (.str (.str .base "__main__") n)
  | none => #[]

/-- What a stubs file's line `# calls from scenario N: P` gives: the first scenario `N` that must
print a line that starts with `P`, and `P`. -/
private meta def callsFrom? (text : String) : Option (Nat × String) :=
  (text.splitOn "\n").findSome? fun l => do
    let rest ← l.dropPrefix? "# calls from scenario "
    let (n, p) ← match rest.toString.splitOn ":" with
      | n :: p :: _ => some (n, p)
      | _ => none
    return (← n.trimAscii.toString.toNat?, p.trimAscii.toString)

/-- `text` with its last line `main()` replaced by `import builtins` and
`builtins.print(builtins.repr(main()))`, so that the output shows what `main` returns, through the
built-in `print` and `repr` whatever the program binds; an error for a text whose last line is not
`main()`. -/
private meta def reportMain (text : String) : Except String String :=
  let lines := ((text.splitOn "\n").reverse.dropWhile (·.trimAscii.toString.isEmpty)).reverse
  match lines.getLast? with
  | some "main()" => .ok ("\n".intercalate (lines.dropLast ++
      ["import builtins", "builtins.print(builtins.repr(main()))"]) ++ "\n")
  | _ => .error "its last line is not main()"

/-- The module that the Python text `text`, after `reportMain`, translates to, after ref-to-reg;
the file `name.py` in `tmpDir` holds the text. -/
private meta def moduleOfText (pythonCmd tmpDir : System.FilePath) (name text : String) :
    IO (Except String (Module StrataPython.Dyn.Py.env Info)) := do
  match reportMain text with
  | .error e => return .error e
  | .ok text =>
    let py := tmpDir / s!"{name}.py"
    IO.FS.writeFile py text
    moduleOf pythonCmd tmpDir py

/-- The value of `r`, or an error that names `what`. -/
private meta def orThrow {α : Type} (what : String) (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"{what}: {e}"

/-- A program whose global `D` can't be rendered (the repr of an int with too many digits), so
that the trace of each run has a gap in its globals, and none before them. -/
private meta def globalsGapProgram : String :=
  "D = 10 ** 5000\n\ndef h(x):\n    return x + 1\n\ndef main():\n    print(h(1))\n\nmain()\n"

/-- A program that prints the lines `--- globals` and `--- gap x`, then raises an exception. -/
private meta def headersProgram : String :=
  "def h(x):\n    print('--- globals')\n    print('--- gap x')\n    return x + 1\n\n" ++
  "def main():\n    raise ValueError(h(1))\n\nmain()\n"

/-- A program whose `main` returns a helper's result and prints nothing. -/
private meta def mainValueProgram : String :=
  "def h(x):\n    return x + 1\n\ndef main():\n    return h(1)\n\nmain()\n"

/-- A program whose helper prints a line, then stops with a gap: the repr of an object shows its
address. -/
private meta def gapInHelperProgram : String :=
  "def h(x):\n    print('before')\n    print(object())\n    return x\n\n" ++
  "def main():\n    return h(1)\n\nmain()\n"

/-- A program whose helper compares two lists nested 8,996 deep. A call of a Python function takes
two C levels of Dyn's machine, so the comparison goes over the limit of 9,000 in the helper's frame,
and stays within it in the copy. -/
private meta def depthProgram : String :=
  "def h(a, b):\n    return a == b\n\ndef main():\n    a = []\n    b = []\n" ++
  "    for i in range(8996):\n        a = [a]\n        b = [b]\n    return h(a, b)\n\nmain()\n"

/-- A program whose `main` never ends. -/
private meta def loopProgram : String :=
  "def h(x):\n    return x + 1\n\ndef main():\n    print(h(1))\n    while True:\n        pass\n\n" ++
  "main()\n"

-- The test's own checks: `compare` refuses a gap in the globals and a run out of fuel; the
-- program's output neither ends the compared part early nor counts as a gap; the compared part
-- shows what `main` returns; and both runs stop at the same gap inside a helper and its copy.
#eval withPython fun pythonCmd => do
  IO.FS.withTempDir fun tmpDir => do
    let h : Name := .str (.str .base "__main__") "h"
    let m ← orThrow "globals_gap" (← moduleOfText pythonCmd tmpDir "globals_gap" globalsGapProgram)
    let expected := "globals_gap: a trace has a gap: [--- gap the repr of an int with too many " ++
      "digits, --- gap the repr of an int with too many digits]"
    match compare "globals_gap" m (some #[h]) false with
    | .error e => unless e == expected do throw <| IO.userError s!"globals_gap: {e}"
    | .ok () => throw <| IO.userError "globals_gap: a gap in the globals passed the check"
    let m ← orThrow "headers" (← moduleOfText pythonCmd tmpDir "headers" headersProgram)
    let part := beforeGlobals (run m)
    let expected := "--- stdout 22\n--- globals\n--- gap x\n\n--- outcome\nraised ValueError: 2"
    unless part == expected do throw <| IO.userError s!"headers: the part before the globals: {part}"
    orThrow "headers" (compare "headers" m (some #[h]) false)
    let m ← orThrow "main_value" (← moduleOfText pythonCmd tmpDir "main_value" mainValueProgram)
    let part := beforeGlobals (run m)
    let expected := "--- stdout 2\n2\n\n--- outcome\nok"
    unless part == expected do
      throw <| IO.userError s!"main_value: the part before the globals: {part}"
    orThrow "main_value" (compare "main_value" m (some #[h]) false)
    let m ← orThrow "gap_in_helper" (← moduleOfText pythonCmd tmpDir "gap_in_helper" gapInHelperProgram)
    let part := beforeGlobals (run m)
    let gapMsg := "a repr that shows an object's address is not modelled yet"
    let expected := s!"--- stdout 7\nbefore\n\n--- gap {gapMsg}\n"
    unless part == expected do
      throw <| IO.userError s!"gap_in_helper: the part before the globals: {repr part}"
    orThrow "gap_in_helper" (compare "gap_in_helper" m (some #[h]) false (gap := some gapMsg))
    let m ← orThrow "loop" (← moduleOfText pythonCmd tmpDir "loop" loopProgram)
    match compare "loop" m (some #[h]) false (fuel := 20000) with
    | .error e => unless e == "loop: a run faults: [--- out of fuel, --- out of fuel]" do
        throw <| IO.userError s!"loop: {e}"
    | .ok () => throw <| IO.userError "loop: a run out of fuel passed the check"

-- The difference at the depth limit that the trusted entry allows: the run before inlining stops
-- with a gap, and the copy, a frame shallower, returns the comparison's result.
#eval withPython fun pythonCmd => do
  IO.FS.withTempDir fun tmpDir => do
    let h : Name := .str (.str .base "__main__") "h"
    let m ← orThrow "depth" (← moduleOfText pythonCmd tmpDir "depth" depthProgram)
    let m' ← match StrataPython.Dyn.Inline.stageWith m #[h] #[] with
      | .ok m' _ => pure m'
      | .refused rule _ msg => throw <| IO.userError s!"depth: refused {rule}: {msg}"
      | .internal msg => throw <| IO.userError s!"depth: internal: {msg}"
    let before := beforeGlobals (run m)
    let after := beforeGlobals (run m')
    unless before == "--- stdout 0\n\n--- gap a C recursion depth over 9000\n" do
      throw <| IO.userError s!"depth: the run before inlining: {repr before}"
    unless after == "--- stdout 5\nTrue\n\n--- outcome\nok" do
      throw <| IO.userError s!"depth: the run after inlining: {after}"

#eval withPython fun pythonCmd => do
  let mut failures : Array String := #[]
  let mut runs := 0
  -- The inlined programs of the corpus.
  let inlined := ((← readInlineList (inlineDir / "inline_tests.txt")).filter
    (inlinesHelpers ·.2)).map (·.1)
  let tmpls := (← diffDir.readDir).filter (·.path.toString.endsWith ".stubs.tmpl")
  let results ← IO.FS.withTempDir fun tmpDir => do
    let mut tasks : Array (Task (Except IO.Error (Except String Unit))) := #[]
    for name in inlined do
      let text ← IO.FS.readFile (inlineDir / s!"{name}.py")
      tasks := tasks.push (← IO.asTask do
        match ← moduleOfText pythonCmd tmpDir name text with
        | .error e => return .error s!"{name}: {e}"
        | .ok m => return compare name m none false (stopsAtImport.contains name))
    for t in tmpls do
      let stubs ← IO.FS.readFile t.path
      let helpers := helpersOf stubs
      let some scenarios := (field? stubs "scenarios").bind (·.toNat?)
        | throw <| IO.userError s!"{t.fileName}: no line # scenarios: N"
      let some callsFrom := callsFrom? stubs
        | throw <| IO.userError s!"{t.fileName}: no line # calls from scenario N: P"
      let stem := (t.fileName.dropEnd ".stubs.tmpl".length).toString
      -- The script without its imports, which the stubs stand in for.
      let script ← IO.FS.readFile (inlineDir / s!"{stem}.py")
      let body := "\n".intercalate <| (script.splitOn "\n").filter fun l =>
        !(l.startsWith "from " || l.startsWith "import ")
      let text := stubs ++ "\n" ++ body
      for s in List.range scenarios do
        tasks := tasks.push (← IO.asTask do
          match ← moduleOfText pythonCmd tmpDir s!"{stem}_s{s}" (text.replace "@SCEN@" (toString s)) with
          | .error e => return .error s!"{stem} scenario {s}: {e}"
          | .ok m =>
            let needs := if s ≥ callsFrom.1 then [callsFrom.2] else []
            return compare s!"{stem} scenario {s}" m (some helpers) true (needs := needs))
    tasks.mapM fun t => (IO.wait t : IO (Except IO.Error (Except String Unit)))
  for r in results do
    runs := runs + 1
    match r with
    | .ok (.ok ()) => pure ()
    | .ok (.error e) => failures := failures.push e
    | .error e => failures := failures.push (toString e)
  IO.println s!"DynInlineDiffTest: {runs - failures.size}/{runs} runs agree"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"DynInlineDiffTest: {failures.size} failure(s)"

end StrataPython.DynInlineDiffTest
