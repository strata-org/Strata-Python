/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.PythonDialect
public meta import StrataDDM.Ion
public meta import StrataDyn.WF
meta import StrataDyn.Env.WF

/-! # Helpers for the Python-on-Dyn golden runners

The Python-on-Dyn tests share these:

* `compilePython`: parse a `.py` file to a Strata Ion file through CPython;
* `firstDiff`: the first line where an output and its golden differ;
* `dottedNames`: the names of a module with a `.` inside a string segment, which no name may
  have;
* `readInlineList`: the programs of the inline corpus list and their expected outcomes;
* `inlinesHelpers`: whether an outcome in that list says that the inlining stage inlined helpers;
* `runTestExe`: run a test executable and check its exit code, stderr and stdout.
-/

namespace StrataPython.Dyn.TestUtil

public meta section

/-- Parse `pyFile` to a Strata Ion file in `outDir`. The parser refuses a module that CPython's
compiler refuses; `compileCheck := false` turns that off, only for the tests that need the AST
of such a module: DynTranslateTest and PyScopeTest (the translator's errors on such modules),
AdmissionCorpusTest (the `syntax-error` rule against CPython), AdmissionWalkTest (the walk on
every AST) and AdmissionTest's refuse tests (what the pass says on the module's AST). Outside
this function, CpythonDiffTest and `run_test.sh` pass `--no-compile-check` for the parser's round
trip of CPython's test files, and `check_ast` parses without the check. -/
def compilePython (pythonCmd pyFile outDir : System.FilePath) (compileCheck : Bool := true) :
    IO System.FilePath := do
  let some stem := pyFile.fileStem | throw <| .userError s!"No stem for {pyFile}"
  let ionPath := outDir / s!"{stem}.python.st.ion"
  let dialectFile := outDir / s!"{stem}.dialect.st.ion"
  IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
  let out ← IO.Process.output {
    cmd := toString pythonCmd
    args := #["-m", "strata_python.gen", "py_to_strata", "--dialect", dialectFile.toString] ++
      (if compileCheck then #[] else #["--no-compile-check"]) ++
      #[pyFile.toString, ionPath.toString] }
  if out.exitCode ≠ 0 then
    throw <| .userError s!"py_to_strata failed for {pyFile} (exit {out.exitCode}): {out.stderr}"
  return ionPath

/-- The first line where `actual` and `expected` differ, or `none` if they agree. -/
def firstDiff (actual expected : String) : Option String := Id.run do
  let a := actual.trimAscii.toString.splitOn "\n"
  let e := expected.trimAscii.toString.splitOn "\n"
  for i in [:max a.length e.length] do
    let al := a[i]?.getD "<EOF>"
    let el := e[i]?.getD "<EOF>"
    if al != el then
      return some s!"line {i + 1}:\n    expected: {el}\n    actual:   {al}"
  return none

/-- The lines `NAME | OUTCOME` of the inline corpus list `listFile`
(`StrataPythonTest/Dyn/inline/inline_tests.txt`), trimmed, without blank lines and `#` comments;
throws on any other line. -/
def readInlineList (listFile : System.FilePath) : IO (Array (String × String)) := do
  let mut entries := #[]
  for line in (← IO.FS.readFile listFile).splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " | " with
    | [name, outcome] => entries := entries.push (name.trimAscii.toString, outcome.trimAscii.toString)
    | _ => throw <| IO.userError s!"{listFile}: malformed line: {line}"
  return entries

/-- Whether `outcome`, from a line of `StrataPythonTest/Dyn/inline/inline_tests.txt`, says that the
inlining stage inlined helpers (`inline 2; ...`). Such a program, and no other, has the golden
`NAME.expected.inline.dyn` and runs on Dyn's machine before and after the stage. -/
def inlinesHelpers (outcome : String) : Bool :=
  match outcome.dropPrefix? "inline " with
  | some rest => rest.toString.front.isDigit
  | none => false

/-- Run the test executable `.lake/build/bin/EXE` with the arguments `args`, from the current
directory, which must be the package root, with this process's environment, and throw unless it
exits with 0, writes nothing to stderr, and writes to stdout exactly the text that `expected` gives
when it runs after the executable. With `lastLine`, only the last line of stdout, with its newline,
must be that text: the lines before it, e.g. measured times, may vary from run to run. With
`output`, it also writes the whole stdout to that file, because the test driver doesn't show the
output of a test file that passes. -/
def runTestExe (exe : String) (expected : IO String) (args : Array String := #[])
    (lastLine : Bool := false) (output : Option System.FilePath := none) : IO Unit := do
  let path : System.FilePath := ".lake" / "build" / "bin" / exe
  unless ← path.pathExists do
    throw <| .userError s!"{path} is missing: build it with `lake build {exe}`"
  let out ← IO.Process.output { cmd := path.toString, args }
  if let some file := output then
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file out.stdout
  let want ← expected
  let agrees := if lastLine then out.stdout == want || out.stdout.endsWith ("\n" ++ want)
    else out.stdout == want
  unless out.exitCode == 0 && out.stderr.isEmpty && agrees do
    throw <| .userError s!"{exe} exited with {out.exitCode}; expected this \
      {if lastLine then "last line of " else ""}stdout:\n{want}\nstdout:\n{out.stdout}\n\
      stderr:\n{out.stderr}"

open Strata.Dyn

/-- Whether a string segment of `n` contains `.`. -/
def hasDottedSegment : Name → Bool
  | .base => false
  | .num p _ => hasDottedSegment p
  | .str p s => s.contains '.' || hasDottedSegment p

/-- The names of `m`, of functions, labels and values, with a `.` inside a string segment. -/
def dottedNames {env : Env Unit} [base ≼ env] {α : Type} (m : Module.Raw env α) : Array Name :=
  m.funcs.flatMap fun f =>
    (#[f.name] ++ (f.allBlocks.map (·.label.name)).toArray ++ f.names).filter hasDottedSegment

end

end StrataPython.Dyn.TestUtil
