/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.Specs
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission pass on the servicelib dispatch tests

The dispatch tests (`StrataPythonTestExtra/Specs/dispatch_test/test_*.py`) are programs that
call the PySpec models of `servicelib`. PySpec translates the models, and the pass checks each
program against them. The golden, `StrataPythonTest/Admission/dispatch_tests.expected`, pins
each program's verdict: `admit`, or the rule IDs of its rejections. Set `ADMISSION_UPDATE=1` to
rewrite it.
-/

namespace StrataPython.AdmissionDispatchTest
open StrataPython
open StrataPython.Dyn.TestUtil (compilePython)

private meta def testDir : System.FilePath := "StrataPythonTestExtra/Specs/dispatch_test"
private meta def golden : System.FilePath := "StrataPythonTest/Admission/dispatch_tests.expected"

/-- The module name of the model file `rel` under the model root. -/
private meta def modName (rel : String) : String :=
  let segs := ((rel.dropEnd 3).toString).splitOn "/"
  ".".intercalate (if segs.getLast? == some "__init__" then segs.dropLast else segs)

#eval withPython fun pythonCmd => IO.FS.withTempFile fun _ dialectFile => IO.FS.withTempDir fun tmp => do
  IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
  let root := (← IO.currentDir) / testDir
  let modelFiles := ((← (root / "servicelib").readDir).filter (·.path.extension == some "py")).map
    (·.fileName) |>.qsort (· < ·)
  let mut inputs : Array Admission.Model.ModelInput := #[]
  for f in modelFiles do
    let rel := s!"servicelib/{f}"
    let m := modName rel
    match ← Specs.translateFile (pythonCmd := toString pythonCmd) (dialectFile := dialectFile)
        (strataDir := tmp / "strata") (pythonFile := root / rel) (searchPath := root)
        (ModuleName.ofString! m) |>.toBaseIO with
    | .ok (sigs, _) => inputs := inputs.push { module := ModuleName.ofString! m, version := none, sigs }
    | .error e => throw <| IO.userError s!"PySpec can't translate the model {m}: {e}"
  let progs := ((← root.readDir).filter fun e =>
    e.fileName.startsWith "test_" && e.path.extension == some "py").map (·.fileName) |>.qsort (· < ·)
  let mut lines : Array String := #[]
  let mut admitted := 0
  for (p, i) in progs.zipIdx do
    let d := tmp / toString i
    IO.FS.createDirAll d
    let ion ← compilePython pythonCmd (root / p) d
    let bytes ← StrataDDM.Util.readBinInputSource ion.toString
    let stmts ← match StrataPython.readPythonStrataBytes ion.toString bytes with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"{p}: {e}"
    let source ← IO.FS.readFile (root / p)
    let name := ((p : System.FilePath).fileStem.getD "m")
    let v := Admission.check #[{ name, stmts, isPackage := false, source }] inputs
    if v.admitted then admitted := admitted + 1
    let rules := (v.rejections.map (·.rule.id)).toList.eraseDups.mergeSort (· ≤ ·)
    lines := lines.push s!"{p} | {if v.admitted then "admit" else "reject | " ++ ", ".intercalate rules}"
  let text := "\n".intercalate lines.toList ++ "\n"
  if (← IO.getEnv "ADMISSION_UPDATE").isSome then
    IO.FS.writeFile golden text
  else
    let expected ← IO.FS.readFile golden
    unless expected == text do
      let diff := (lines.toList.filter fun l => !(expected.splitOn "\n").contains l)
      throw <| IO.userError s!"{golden} differs: {diff}"
  IO.println s!"AdmissionDispatchTest: {admitted}/{progs.size} admitted"

end StrataPython.AdmissionDispatchTest
