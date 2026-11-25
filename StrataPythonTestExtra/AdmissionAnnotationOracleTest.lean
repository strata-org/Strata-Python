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

/-! # The annotation rule against CPython 3.12

For each form of `StrataPythonTest/Admission/annotation_forms.txt`, builds a module whose function
`f` has the form as a parameter's annotation, after a header (`header`). The test passes when the
`annotations` rule rejects the annotation, by design, exactly when CPython 3.12 raises while it
runs the module. An alias's problem is reported where the annotation reads it.
-/

namespace StrataPython.AdmissionAnnotationOracleTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

/-- The module before a form: the typing names; a plain class `K`, its subclass `KK`, and
subclasses of `list`, `dict` and `Exception`; a function; aliases of a value, of `List`, of `K` and
of `int`; and, when the form names them, the aliases `XO` and `XS` of expressions that raise. -/
private meta def header (form : String) : String :=
  "from typing import Optional, Union, List, Dict, Set, Tuple, Literal, Annotated, Callable, " ++
  "ClassVar, Any, Required, NotRequired, NoReturn, Never, Sequence, Final, TypeAlias, TypedDict\n\n\n" ++
  "class K:\n    x: int\n\n\nclass KK(K):\n    pass\n\n\nclass KL(list):\n    pass\n\n\n" ++
  "class KD(dict):\n    pass\n\n\nclass KE(Exception):\n    pass\n\n\ndef g() -> int:\n" ++
  "    return 1\n\n\nX = 5\nL = List\nKA = K\nXN = int\n" ++
  (if (form.splitOn "XO").length > 1 then "XO = Optional[int, str]\n" else "") ++
  (if (form.splitOn "XS").length > 1 then "XS = int | \"K\"\n" else "") ++ "\n\n"

private meta def formsFile : System.FilePath :=
  "StrataPythonTest" / "Admission" / "annotation_forms.txt"

#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let forms := ((← IO.FS.readFile formsFile).splitOn "\n").filter fun l =>
    !l.trimAscii.isEmpty && !l.startsWith "#"
  let mut failures : Array String := #[]
  for (form, i) in forms.toArray.zipIdx do
    let source := header form ++ s!"def f(x: {form}) -> int:\n    return 1\n"
    let file := tmpDir / s!"m{i}.py"
    IO.FS.writeFile file source
    let run ← IO.Process.output { cmd := pythonCmd.toString, args := #["-I", file.toString] }
    let raises := run.exitCode != 0
    let dir := tmpDir / toString i
    IO.FS.createDirAll dir
    let ion ← compilePython pythonCmd file dir
    let bytes ← StrataDDM.Util.readBinInputSource ion.toString
    let stmts ← match StrataPython.readPythonStrataBytes ion.toString bytes with
      | .ok stmts => pure stmts
      | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"
    let v := StrataPython.Admission.check #[{ name := "m", stmts, source }]
    -- The rejections inside the form's annotation, the last function's first parameter.
    let line := ((header form).splitOn "\n").length
    let fileMap := Lean.FileMap.ofString source
    let rejects := v.rejections.any fun r =>
      r.rule == .annotations && (fileMap.toPosition r.range.start).line == line
    if raises != rejects then
      failures := failures.push s!"{form}: CPython {if raises then "raises" else "runs it"}, but \
        the rule {if rejects then "rejects" else "admits"} it"
  IO.println s!"AdmissionAnnotationOracleTest: {forms.length - failures.size}/{forms.length} forms agree with CPython 3.12"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"AdmissionAnnotationOracleTest: {failures.size} failure(s)"

end StrataPython.AdmissionAnnotationOracleTest
