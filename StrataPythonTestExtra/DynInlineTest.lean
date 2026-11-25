/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.CompEffects
meta import StrataDyn.RefToReg
meta import StrataPython.Dyn.Env
meta import StrataDyn.Env.WF
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # Scripts through the comprehension-effects check

Translates every program listed in `StrataPythonTest/Dyn/inline/inline_tests.txt` as the module
`__main__`, runs ref-to-reg, then `CompEffects.check`, and compares the outcome with the list. The
list has one line per program:

```
e01_len_get | effects accepted 2
e02_append | effects refused: a call in a comprehension or as its source of ...
```

The model modules are `_pyhard_aws` and `demo_task`, and the AWS model functions are the names
that a program imports from `_pyhard_aws` and that start with `_pyhard_call_` or `_pyhard_read_`, as
the runtime's call and read records name them. Every `.py` file of the directory must be listed. -/

namespace StrataPython.DynInlineTest

open StrataPython.Dyn.PyTranslate (translate)
open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

private meta def testDir : System.FilePath := "StrataPythonTest" / "Dyn" / "inline"

private meta def listFile : System.FilePath := testDir / "inline_tests.txt"

/-- The list: each program's name and its expected outcome. -/
private meta def readList : IO (Array (String × String)) := do
  let mut entries := #[]
  for line in (← IO.FS.readFile listFile).splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " | " with
    | [name, outcome] => entries := entries.push (name.trimAscii.toString, outcome.trimAscii.toString)
    | _ => throw <| IO.userError s!"{listFile}: malformed line: {line}"
  return entries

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

/-- The outcome of one program, as the list writes it. -/
private meta def runCase (pythonCmd tmpDir : System.FilePath) (name : String) : IO String := do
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
  return match StrataPython.Dyn.CompEffects.check m ["_pyhard_aws", "demo_task"] aws with
    | .ok c => s!"effects accepted {c.comprehensions}"
    | .error (_, msg) => s!"effects refused: {msg}"

#eval withPython fun pythonCmd => do
  let entries ← readList
  let mut failures : Array String := #[]
  let listed := entries.map (·.1)
  for f in ← testDir.readDir do
    if f.path.extension == some "py" then
      unless listed.contains (f.path.fileStem.getD "") do
        failures := failures.push s!"{f.path}: not listed"
  -- The tasks finish inside `withTempDir`, which removes the directory when it returns.
  let results ← IO.FS.withTempDir fun tmpDir => do
    let tasks ← entries.mapM fun (name, _) => IO.asTask (runCase pythonCmd tmpDir name)
    tasks.mapM fun t => (IO.wait t : IO (Except IO.Error String))
  for ((name, expected), r) in entries.zip results do
    match r with
    | .ok got => unless got == expected do
        failures := failures.push s!"{name}: expected `{expected}`, got `{got}`"
    | .error err => failures := failures.push s!"{name}: {err}"
  IO.println s!"DynInlineTest: {entries.size - failures.size}/{entries.size} as expected"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"DynInlineTest: {failures.size} failure(s)"

end StrataPython.DynInlineTest
