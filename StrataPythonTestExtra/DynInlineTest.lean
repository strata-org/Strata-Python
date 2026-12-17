/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.CompEffects
meta import StrataPython.Dyn.Inline
meta import StrataDyn.RefToReg
meta import StrataPython.Dyn.Env
meta import StrataDyn.Env.WF
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataDyn.DDM

/-! # Scripts through the inlining stage and the comprehension-effects check

Translates every program listed in `StrataPythonTest/Dyn/inline/inline_tests.txt` as the module
`__main__`, runs ref-to-reg, then `Inline.stage`, then `CompEffects.check` on its result (on the
stage's input when the stage refuses it), and compares the outcome with the list. The list has one
line per program:

```
e01_len_get | effects accepted 2
e02_append | effects refused: a call in a comprehension or as its source of ...
p1_kwonly | inline refused inline-helper-signature: ...; effects refused: ...
d02_repair | inline 2; effects accepted 7
```

A program with no helper prints only the check's outcome; one whose helpers are inlined prints the
number of copies first, and its inlined module is compared with `NAME.expected.inline.dyn`, which
`DYN_UPDATE=1` rewrites; one that the stage refuses prints the refusal first.

The model modules are `_pyhard_aws` and `demo_task`, and the AWS model functions are the names
that a program imports from `_pyhard_aws` and that start with `_pyhard_call_` or `_pyhard_read_`, as
the runtime's call and read records name them. Every `.py` file of the directory must be listed,
and each golden `NAME.expected.inline.dyn` needs `NAME` listed with an `inline N; ` outcome. -/

namespace StrataPython.DynInlineTest

open StrataPython.Dyn.PyTranslate (translate)
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython inlinesHelpers readInlineList)

private meta def testDir : System.FilePath := "StrataPythonTest" / "Dyn" / "inline"

private meta def listFile : System.FilePath := testDir / "inline_tests.txt"

/-- The names that `source` imports from `_pyhard_aws` and that are AWS model functions. -/
private meta def awsFunctions (source : String) : List (String × String) :=
  (source.splitOn "\n").flatMap fun line =>
    match line.trimAscii.toString.dropPrefix? "from _pyhard_aws import " with
    | some rest => (rest.toString.splitOn ",").filterMap fun n =>
        let n := ((n.trimAscii.toString.splitOn " as ").headD "").trimAscii.toString
        if n.startsWith "_pyhard_call_" || n.startsWith "_pyhard_read_" then
          some ("_pyhard_aws", n)
        else none
    | none => []

/-- The suffix of an inlined module's golden. -/
private meta def goldenSuffix : String := ".expected.inline.dyn"

#guard ["inline 2; effects accepted 7", "inline refused r: m; effects refused: x",
  "inline internal: m", "effects accepted 2"].map inlinesHelpers == [true, false, false, false]

/-- The outcome of one program, as the list writes it. -/
private meta def runCase (pythonCmd tmpDir : System.FilePath) (update : Bool) (name : String) :
    IO String := do
  let pyFile := testDir / s!"{name}.py"
  let ionPath ← compilePython pythonCmd pyFile tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  let stmts ← match StrataPython.readPythonStrataBytes ionPath.toString bytes with
    | .ok stmts => pure stmts
    | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"
  let r := translate "__main__" stmts
  unless r.diagnostics.isEmpty do
    return s!"translation: {"; ".intercalate (r.diagnostics.map (·.message)).toList}"
  let m ← match Strata.Dyn.refToReg r.module with
    | .ok m => pure m
    | .error es => return s!"ref-to-reg: {es.map (·.2)}"
  let aws := awsFunctions (← IO.FS.readFile pyFile)
  let effectsOf (m : Strata.Dyn.Module StrataPython.Dyn.Py.env Strata.Dyn.Info) : String :=
    match StrataPython.Dyn.CompEffects.check m ["_pyhard_aws", "demo_task"] aws with
    | .ok c => s!"effects accepted {c.comprehensions}"
    | .error (_, msg) => s!"effects refused: {msg}"
  let (m, copies) ← match StrataPython.Dyn.Inline.stage m #[] with
    | .refused rule _ msg => return s!"inline refused {rule}: {msg}; {effectsOf m}"
    | .internal msg => return s!"inline internal: {msg}"
    | .ok m' record =>
      if !record.copies.isEmpty then
        let golden := testDir / s!"{name}{goldenSuffix}"
        let text := toString m' ++ "\n"
        if update then IO.FS.writeFile golden text
        else if !(← golden.pathExists) then return s!"missing {golden}"
        else if let some d := StrataPython.Dyn.TestUtil.firstDiff text (← IO.FS.readFile golden) then
          return s!"differs from {golden} at {d}"
      pure (m', record.copies.size)
  let effects := effectsOf m
  return if copies == 0 then effects else s!"inline {copies}; {effects}"

#eval withPython fun pythonCmd => do
  let update := (← IO.getEnv "DYN_UPDATE").isSome
  let entries ← readInlineList listFile
  -- The failures of the directory's files, then of the listed programs.
  let mut fileFailures : Array String := #[]
  let listed := entries.map (·.1)
  let inlined := (entries.filter (inlinesHelpers ·.2)).map (·.1)
  for f in ← testDir.readDir do
    if f.path.extension == some "py" then
      unless listed.contains (f.path.fileStem.getD "") do
        fileFailures := fileFailures.push s!"{f.path}: not listed"
    else if let some stem := f.fileName.dropSuffix? goldenSuffix then
      unless inlined.contains stem.toString do
        fileFailures := fileFailures.push
          s!"{f.path}: stale: {stem} is not listed with an `inline N; ` outcome"
  let mut failures : Array String := #[]
  -- The tasks finish inside `withTempDir`, which removes the directory when it returns.
  let results ← IO.FS.withTempDir fun tmpDir => do
    let tasks ← entries.mapM fun (name, _) => IO.asTask (runCase pythonCmd tmpDir update name)
    tasks.mapM fun t => (IO.wait t : IO (Except IO.Error String))
  for ((name, expected), r) in entries.zip results do
    match r with
    | .ok got => unless got == expected do
        failures := failures.push s!"{name}: expected `{expected}`, got `{got}`"
    | .error err => failures := failures.push s!"{name}: {err}"
  IO.println s!"DynInlineTest: {entries.size - failures.size}/{entries.size} as expected"
  let all := fileFailures ++ failures
  if !all.isEmpty then
    for f in all do IO.println f
    throw <| IO.userError s!"DynInlineTest: {all.size} failure(s)"

end StrataPython.DynInlineTest
