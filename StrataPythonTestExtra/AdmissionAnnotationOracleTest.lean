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
`f` has the form as a parameter's annotation, after a header (`header`), and runs it in CPython
3.12. The rule must be sound: it rejects every form on which CPython raises, by design
(`annotations`). It may also reject a form that CPython evaluates, but only on purpose: such a
form must be in `rejectedOnPurpose`, with the reason. A form that the rule rejects although
CPython evaluates it, and that the list doesn't name, fails the test, and so does a listed form
that the rule admits or that CPython doesn't evaluate. An alias's problem is reported where the
annotation reads it.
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

/-- The forms that CPython 3.12 evaluates but that the `annotations` rule rejects on purpose,
because an annotation is read as a spec and these denote no type (docs/PythonToDyn.md,
"Annotations as specs"), each with the reason. -/
private meta def rejectedOnPurpose : List (String × String) :=
  [("Annotated", "a bare special form"),
   ("Annotated | int", "a bare special form"),
   ("int | Annotated", "a bare special form"),
   ("List[Annotated]", "a bare special form"),
   ("Optional[Annotated]", "a bare special form"),
   ("Union[int, Annotated]", "a bare special form"),
   ("List[\"K.x\"]", "an attribute of a class, not of a module"),
   ("Union[int, \"None.x\"]", "an attribute of None, not of a module"),
   ("List[\"match\"]", "a forward reference to a name that nothing binds"),
   ("List[int] | X", "an alias of a value, X = 5"),
   ("X | List[int]", "an alias of a value, X = 5"),
   ("Optional[X]", "an alias of a value, X = 5"),
   ("List[g]", "a function"),
   ("List[int] | g", "a function"),
   ("List[int] | abs", "a builtin function"),
   ("Annotated[Required[int], \"m\"]", "Required outside the top of a TypedDict's item"),
   ("Required[int]", "Required outside the top of a TypedDict's item"),
   ("Tuple[...]", "... other than as the second of two arguments of a tuple type"),
   ("tuple[...]", "... other than as the second of two arguments of a tuple type"),
   ("List[...]", "... other than as the second of two arguments of a tuple type"),
   ("Optional[...]", "... other than as the second of two arguments of a tuple type"),
   ("List[[int]]", "a list other than as Callable's parameters"),
   ("Dict[str, [int]]", "a list other than as Callable's parameters"),
   ("dict[(str, int), int]", "a tuple as an argument"),
   ("Literal[()]", "a Literal without values"),
   ("List[\"Optional\"]", "a string that names a bare special form"),
   ("list[Optional]", "a bare special form"),
   ("list[Literal]", "a bare special form"),
   ("dict[str, Union]", "a bare special form"),
   ("tuple[Optional, ...]", "a bare special form"),
   ("list[Required]", "a bare special form")]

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
    let onPurpose := rejectedOnPurpose.lookup form
    if raises && !rejects then
      failures := failures.push s!"{form}: CPython raises, but the rule admits it"
    else if !raises && rejects && onPurpose.isNone then
      failures := failures.push s!"{form}: CPython runs it, but the rule rejects it, and \
        rejectedOnPurpose doesn't list it"
    else if onPurpose.isSome && (raises || !rejects) then
      failures := failures.push s!"{form}: rejectedOnPurpose lists it, but \
        {if raises then "CPython raises on it" else "the rule admits it"}"
  for (form, _) in rejectedOnPurpose do
    unless forms.contains form do
      failures := failures.push s!"{form}: rejectedOnPurpose lists it, but the forms file doesn't"
  IO.println s!"AdmissionAnnotationOracleTest: {forms.length - failures.size}/{forms.length} forms agree with CPython 3.12 ({rejectedOnPurpose.length} rejected on purpose)"
  if !failures.isEmpty then
    for f in failures do IO.println f
    throw <| IO.userError s!"AdmissionAnnotationOracleTest: {failures.size} failure(s)"

end StrataPython.AdmissionAnnotationOracleTest
