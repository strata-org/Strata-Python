/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataPython.Dyn.PySpec.Load
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission pass on trees that a rewrite made

A caller may hand the pass a tree that a rewrite made from the exporter's parse of a module, with
the module's source text. The pass trusts nothing about a tree's positions: the nesting check
rejects a tree whose positions don't nest as the tree does, or don't follow its order. This test
runs the pass on such trees, each an Ion file that the exporter or a rewrite wrote, beside
the module's text:
- trees whose added nodes lie, by their ranges, in another scope than the tree puts them in, e.g.
  an import alias inside a comprehension's first iterable, which the nesting check rejects;
- the tree of one text with another text, and the exporter's tree of a text with bare carriage
  returns;
- the trees that the call rewrite made of the demo scripts and of scripts with calls in other
  places, which stay admitted.

`StrataPythonTest/Admission/tree_tests.txt` lists the tests, one per line: `NAME | admit|reject |
rules | models`. `tree_tests/NAME.py` is the module's text, and `tree_tests/NAME.ion` its tree;
without one, the exporter parses the text. `models` names a folder of `tree_tests/models/` whose
PySpec models the pass reads, if any. A test passes when the pass rejects with exactly the listed
rules, and its rejections equal `NAME.expected.admission`. Set `ADMISSION_UPDATE=1` to rewrite the
goldens.
-/

namespace StrataPython.AdmissionTreesTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

private meta def root : System.FilePath := "StrataPythonTest" / "Admission"

/-- A line of the list: the test's name, whether the pass admits it, the rules that reject it and
the folder of its models. -/
private structure Entry where
  name : String
  admit : Bool
  rules : List String
  models : String

private meta def readList : IO (Array Entry) := do
  let mut out := #[]
  for line in (← IO.FS.readFile (root / "tree_tests.txt")).splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let cols := (line.splitOn "|").map (·.trimAscii.toString)
    match cols with
    | [name, verdict, rules, models] =>
      let rules := ((rules.splitOn ",").map (·.trimAscii.toString)).filter (!·.isEmpty)
      out := out.push { name, admit := verdict == "admit", rules, models }
    | _ => throw <| IO.userError s!"tree_tests.txt: {line}"
  return out

/-- The models of the folder `dir`, each module read by PySpec. -/
private meta def loadSet (py : System.FilePath) (dir : System.FilePath) :
    IO (Array StrataPython.Admission.Model.ModelInput) := do
  let files := ((← dir.readDir).filter (·.path.extension == some "py")).map (·.fileName)
    |>.qsort (· < ·)
  let mut inputs : Array StrataPython.Admission.Model.ModelInput := #[]
  for f in files do
    let (set, _) ←
      StrataPython.Dyn.PySpec.loadModels (toString py) dir (dir / f) (f.dropEnd 3).toString
    for s in set do
      unless inputs.any (·.module == s.module) do
        inputs := inputs.push { module := s.module, version := s.version, sigs := s.sigs }
  return inputs

/-- The failure of test `e`, if any. -/
private meta def run (py tmp : System.FilePath) (update : Bool) (e : Entry) : IO (Option String) := do
  let dir := root / "tree_tests"
  let pyFile := dir / s!"{e.name}.py"
  let ionFile := dir / s!"{e.name}.ion"
  let ion ← if ← ionFile.pathExists then pure ionFile else do
    let d := tmp / e.name
    IO.FS.createDirAll d
    compilePython py pyFile d
  let stmts ← match StrataPython.readPythonStrataBytes ion.toString
      (← StrataDDM.Util.readBinInputSource ion.toString) with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"{e.name}: {err}"
  let source := (String.fromUTF8? (← IO.FS.readBinFile pyFile)).getD ""
  let inputs ← if e.models.isEmpty then pure #[]
    else loadSet py (dir / "models" / e.models)
  let v := StrataPython.Admission.check #[{ name := "__main__", stmts, source }] inputs
  let fm := Lean.FileMap.ofString source
  let lines := (v.rejections.toList.map fun r =>
    let p := fm.toPosition r.range.start
    s!"{p.line}:{p.column} {r.rule.id}: {r.message}").mergeSort (· ≤ ·)
  let got := (v.rejections.toList.map (·.rule.id)).eraseDups.mergeSort (· ≤ ·)
  if got != e.rules.mergeSort (· ≤ ·) || (e.admit != v.rejections.isEmpty) then
    return some s!"{e.name}: rejected by {got}, expected {e.rules}"
  let dump := "".intercalate (lines.map (· ++ "\n"))
  let golden := dir / s!"{e.name}.expected.admission"
  if update then
    IO.FS.writeFile golden dump
    return none
  if dump != (← IO.FS.readFile golden) then
    return some s!"{e.name}: the rejections differ from {golden}:\n{dump}"
  return none

#eval withPython fun py => IO.FS.withTempDir fun tmp => do
  let update := (← IO.getEnv "ADMISSION_UPDATE").isSome
  let entries ← readList
  let mut failures : Array String := #[]
  for e in entries do
    if let some f ← run py tmp update e then failures := failures.push f
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionTreesTest: {"\n".intercalate failures.toList}"
  IO.println s!"AdmissionTreesTest: {entries.size}/{entries.size} pass"

end StrataPython.AdmissionTreesTest
