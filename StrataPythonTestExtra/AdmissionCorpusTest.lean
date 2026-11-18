/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission pass's verdicts on the translator's corpus

Runs `Admission.check` on every program of `StrataPythonTest/Dyn/dyn_tests/` and compares
the verdicts with `StrataPythonTest/Admission/dyn_verdicts.txt`, one line per program:
`NAME | admit` or `NAME | reject | RULES`, the rule IDs sorted. An allowlist change shows here.
It also checks that the pass reports a syntax error exactly when CPython 3.12 refuses to compile
the program, read as bytes as `python3.12 FILE` reads it, also on two admission tests with unusual
encodings (`encodingTests`). So it parses with the parser's compile check off: the parser would
refuse those programs before the pass sees them.
Set `ADMISSION_UPDATE=1` to rewrite the file.
-/

namespace StrataPython.AdmissionCorpusTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython firstDiff)

private meta def corpus : System.FilePath := "StrataPythonTest" / "Dyn" / "dyn_tests"

private meta def verdictFile : System.FilePath :=
  "StrataPythonTest" / "Admission" / "dyn_verdicts.txt"

/-- Two admission tests that `compiles` must read as bytes: one starts with a UTF-8 byte order
mark, and one has a coding line that declares cp1252 before UTF-8 bytes. CPython 3.12 runs both.
AdmissionTest pins their verdicts; here they only get the syntax-error check. -/
private meta def encodingTests : Array System.FilePath :=
  #["a117_utf8_bom", "a118_coding_cp1252"].map fun n =>
    "StrataPythonTest" / "Admission" / "admission_tests" / s!"{n}.py"

/-- Whether CPython 3.12 compiles the program, read as bytes, as `python3.12 FILE` reads it: a
UTF-8 byte order mark or a coding line decides the encoding, and a file that doesn't decode is
refused. -/
private meta def compiles (pythonCmd pyFile : System.FilePath) : IO Bool := do
  let script := "import sys, importlib.util; src = open(sys.argv[1], 'rb').read(); " ++
    "importlib.util.decode_source(src); compile(src, sys.argv[1], 'exec')"
  let args := #["-c", script, pyFile.toString]
  let out ← IO.Process.output { cmd := pythonCmd.toString, args }
  pure (out.exitCode == 0)

/-- One program's verdict line. It fails if the pass reports a syntax error exactly when
CPython 3.12's compiler doesn't refuse the program. -/
private meta def verdictLine (pythonCmd tmpDir pyFile : System.FilePath) : IO String := do
  let ionPath ← compilePython pythonCmd pyFile tmpDir (compileCheck := false)
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  let stmts ← match StrataPython.readPythonStrataBytes ionPath.toString bytes with
    | .ok stmts => pure stmts
    | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"
  let name := pyFile.fileStem.getD ""
  let v := StrataPython.Admission.check #[{ name, stmts, source := ← IO.FS.readFile pyFile }]
  let syntaxError := v.rejections.any (·.rule == .syntaxError)
  if syntaxError == (← compiles pythonCmd pyFile) then
    throw <| IO.userError s!"AdmissionCorpusTest: {name}: the pass {if syntaxError then "reports" else "misses"} a syntax error, but CPython {if syntaxError then "compiles" else "refuses"} it"
  if v.admitted then return s!"{name} | admit"
  let rules := (v.rejections.toList.map (·.rule.id)).eraseDups.mergeSort (· ≤ ·)
  return s!"{name} | reject | {", ".intercalate rules}"

#eval withPython fun pythonCmd => do
  let mut files : Array System.FilePath := #[]
  for f in ← corpus.readDir do
    if f.path.extension == some "py" then files := files.push f.path
  files := files.qsort (·.toString < ·.toString)
  let lines ← IO.FS.withTempDir fun tmpDir => do
    let tasks ← files.zipIdx.mapM fun (f, i) => do
      let dir := tmpDir / toString i
      IO.FS.createDirAll dir
      IO.asTask (verdictLine pythonCmd dir f)
    tasks.mapM fun t => do
      match ← IO.wait t with
      | .ok l => pure l
      | .error err => throw err
  IO.FS.withTempDir fun tmpDir => do
    for (f, i) in encodingTests.zipIdx do
      let dir := tmpDir / toString i
      IO.FS.createDirAll dir
      discard <| verdictLine pythonCmd dir f
  let text := "\n".intercalate lines.toList ++ "\n"
  let admitted := (lines.filter (·.endsWith "| admit")).size
  IO.println s!"AdmissionCorpusTest: {admitted}/{lines.size} admitted"
  if (← IO.getEnv "ADMISSION_UPDATE").isSome then
    IO.FS.writeFile verdictFile text
  else if let some d := firstDiff text (← IO.FS.readFile verdictFile) then
    throw <| IO.userError s!"AdmissionCorpusTest: verdicts differ from {verdictFile} at {d}"

end StrataPython.AdmissionCorpusTest
