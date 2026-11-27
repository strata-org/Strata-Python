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
* `inlinesHelpers`: whether an outcome in that list says that the inlining stage inlined helpers.
-/

namespace StrataPython.Dyn.TestUtil

public meta section

/-- Parse `pyFile` to a Strata Ion file in `outDir`. -/
def compilePython (pythonCmd pyFile outDir : System.FilePath) : IO System.FilePath := do
  let some stem := pyFile.fileStem | throw <| .userError s!"No stem for {pyFile}"
  let ionPath := outDir / s!"{stem}.python.st.ion"
  let dialectFile := outDir / s!"{stem}.dialect.st.ion"
  IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
  let out ← IO.Process.output {
    cmd := toString pythonCmd
    args := #["-m", "strata_python.gen", "py_to_strata", "--dialect", dialectFile.toString,
              pyFile.toString, ionPath.toString] }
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
