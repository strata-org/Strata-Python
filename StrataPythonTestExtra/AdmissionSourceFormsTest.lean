/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission pass on one program in several source forms

The AST's exporter counts lines at line feeds and adds CPython's columns, which count the UTF-8
bytes of the decoded line. A carriage return that no line feed follows, which CPython reads as a
line end, and a coding declaration of another encoding make these positions differ from CPython's,
and the rules compare positions to tell nodes apart and to nest them. This test runs the exporter
and the pass on one program, which the module-value rule rejects, in these forms:
- with line feeds, with carriage returns and line feeds, and with a byte order mark, which get the
  same rejection, at the same line and column;
- with bare carriage returns, and as Latin-1 text with a coding declaration, also with three more
  lines, which the pass rejects for their forms (`sourceFormProblems`): with the exporter's
  positions, the read `y = d` would lie inside `f`'s body, where `d` is a parameter, so the
  module-value rule would miss it; the nesting check (`nestingProblem?`) finds that assignment out
  of place too;
- the longer text declared as UTF-8, which gets the module-value rejection one line later.
-/

namespace StrataPython.AdmissionSourceFormsTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

/-- The program's forms, each as a name and the file's bytes. `f`'s body is long, so that the
exporter's wrong positions of its last line reach past the read of `d` after it. -/
private meta def forms : List (String × ByteArray) :=
  let imp := "import dataclasses as d"
  let def_ := "def f(d):"
  let ret := "    return d or 0 or 0 or 0 or 0 or 0 or 0"
  let read := "y = d"
  let lf := s!"{imp}\n{def_}\n{ret}\n{read}\n"
  let eight := s!"    return d or \"{String.join (List.replicate 8 "é")}\""
  let prints := "print(y)\nprint(y)\nprint(y)\n"
  [("lf", lf.toUTF8),
   ("crlf", s!"{imp}\r\n{def_}\r\n{ret}\r\n{read}\r\n".toUTF8),
   -- Bare carriage returns end the first and the third lines; line feeds at the end keep as many
   -- lines for the exporter as CPython reads.
   ("cr", s!"{imp}\r{def_}\n{ret}\r{read}\n\n\n\n".toUTF8),
   -- The UTF-8 bytes of "é", which CPython decodes as Latin-1 into two characters, each of two
   -- UTF-8 bytes: the columns after them on that line grow by two for each.
   ("latin-1", s!"# coding: latin-1\n{imp}\n{def_}\n{eight}\n{read}\n".toUTF8),
   -- With more lines after it, `f`'s shifted end lies inside the text; the coding declaration
   -- still rejects it.
   ("latin-1, longer", s!"# coding: latin-1\n{imp}\n{def_}\n{eight}\n{read}\n{prints}".toUTF8),
   ("utf-8, longer", s!"# coding: utf-8\n{imp}\n{def_}\n{eight}\n{read}\n{prints}".toUTF8),
   ("bom", ByteArray.mk #[0xef, 0xbb, 0xbf] ++ lf.toUTF8)]

/-- The pass's rejections of the program in form `bytes`, each as its rule, its message, and its
line and column in the source text, sorted. -/
private meta def rejections (pythonCmd dir : System.FilePath) (name : String) (bytes : ByteArray) :
    IO (List (String × String × Nat × Nat)) := do
  let sub := dir / name
  IO.FS.createDirAll sub
  let file := sub / "m.py"
  IO.FS.writeBinFile file bytes
  let ion ← compilePython pythonCmd file sub
  let stmts ← match StrataPython.readPythonStrataBytes ion.toString
      (← StrataDDM.Util.readBinInputSource ion.toString) with
    | .ok s => pure s
    | .error e => throw <| .userError s!"{name}: {e}"
  -- The text as the admission tests read it.
  let source ← IO.FS.readFile file
  let fm := Lean.FileMap.ofString source
  let v := StrataPython.Admission.check #[{ name := "m", stmts, source }]
  return (v.rejections.toList.map fun r =>
    let p := fm.toPosition r.range.start
    (r.rule.id, r.message, p.line, p.column)).mergeSort (fun a b => toString a ≤ toString b)

/-- What each form gets: its rejections, as `rejections` gives them. -/
private meta def expected : List (String × List (String × String × Nat × Nat)) :=
  let value := ("module-value", "the module d used as a value", 4, 4)
  let form (why : String) (line col : Nat) :=
    ("unmodelled-syntax", s!"{why}, so the pass can't trust the AST's positions", line, col)
  let latin1 := "the coding declaration latin-1: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8"
  let misplaced (place : String) :=
    s!"an assignment lies, by its range, in {place}, but the tree puts it in the module"
  [("lf", [value]),
   ("crlf", [value]),
   ("cr", [form "a carriage return that no line feed follows: CPython ends a line there, but the AST's positions count lines only at line feeds" 1 23,
     form (misplaced "the def statement f") 4 0]),
   ("latin-1", [form (misplaced "a constant") 5 0, form latin1 1 0]),
   ("latin-1, longer", [form (misplaced "a constant") 5 0, form latin1 1 0]),
   ("utf-8, longer", [("module-value", "the module d used as a value", 5, 4)]),
   ("bom", [value])]

#eval withPython fun pythonCmd => IO.FS.withTempDir fun dir => do
  let mut failures : Array String := #[]
  for (name, bytes) in forms do
    let got ← rejections pythonCmd dir name bytes
    unless some got == expected.lookup name do
      failures := failures.push s!"{name}: {got}"
  if !failures.isEmpty then
    throw <| .userError s!"AdmissionSourceFormsTest: {"; ".intercalate failures.toList}"
  IO.println "AdmissionSourceFormsTest: lf, crlf and bom get the same rejections; cr and latin-1 are rejected for their forms"

end StrataPython.AdmissionSourceFormsTest
