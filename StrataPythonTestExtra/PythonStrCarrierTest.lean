/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all StrataPythonTest.TestExamples
meta import StrataPythonTest.Util.Python -- shake: keep
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataPython.ReadPython
meta import StrataPython.PythonToCore
meta import StrataPython.CorePrelude
meta import StrataPython.FunctionSignatures
meta import Strata.Languages.Core

/-! # Python `str` literals with a lone surrogate

Each program here goes from Python source through the exporter (`strata_python.gen
py_to_strata`) to Core.

* The exporter writes `'\ud800'` as its one code point (`ConStringCp`), not as the six characters
  of `'\\ud800'`.
* The direct translation (`pythonToCore`) types a Python `str` as an SMT-LIB string, which holds a
  lone surrogate: the literal is the SMT-LIB string of exactly its code points, so `'\ud800'` and
  `'\\ud800'` are different strings, which the SMT back end proves.
* The Laurel translation keeps Python strings as SMT-LIB strings: an emoji (below U+30000) goes
  through it as an ASCII character does, a code point at or above U+30000 is reported, and a lone
  surrogate, which a Laurel string literal (a Lean `String`) can't hold, is a translation
  error.
-/

open Strata
open StrataDDM.Parser (stringInputContext)
open StrataPython

meta section

/-- Export the Python program `program` to the Ion of the Python dialect, read it back, and
    give its statements. -/
def pythonStmts (pythonCmd : System.FilePath) (program : String) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) :=
  IO.FS.withTempDir fun tmpDir => do
    let pyFile := tmpDir / "test.py"
    IO.FS.writeFile pyFile program
    let ionFile ← StrataPython.Dyn.TestUtil.compilePython pythonCmd pyFile tmpDir
    match readPythonStrataBytes ionFile.toString (← IO.FS.readBinFile ionFile) with
    | .ok stmts => pure stmts
    | .error e => throw <| .userError e

/-- The direct translation of `program` with its prelude, and the verdict of each of the
    program's assertions (the prelude's own obligations are left out). -/
def directVerdicts (pythonCmd : System.FilePath) (program : String) :
    IO (List (String × String)) := do
  let stmts ← pythonStmts pythonCmd program
  let prelude := StrataPython.Core.prelude
  let pgm := StrataPython.pythonToCore coreSignatures stmts prelude "test.py"
  let full : Core.Program := { decls := prelude.decls ++ pgm.decls }
  let results ← IO.FS.withTempDir fun vcDir =>
    EIO.toIO (fun f => IO.Error.userError (toString f))
      (_root_.Core.verify full vcDir Core.VerifyOptions.quiet)
  return (results.toList.filter (·.obligation.label == "py_assertion")).map fun r =>
    (r.obligation.label, r.formatOutcome)

/-- Whether `t` occurs in `s`. -/
def hasSub (s t : String) : Bool := (s.splitOn t).length > 1

end

/-! ## The exporter and the direct translation -/

-- `'a\udc80😀'` and `'\\udc80'`: a `ConStringCp` of three code points, and a `ConString` of six
-- characters.
#guard_msgs in
#eval withPython fun pythonCmd => do
  let stmts ← pythonStmts pythonCmd "x = 'a\\udc80😀'\ny = '\\\\udc80'\n"
  let lits : List (StrataPython.constant StrataDDM.SourceRange) := stmts.toList.filterMap fun
    | .Assign _ _ (.Constant _ c _) _ => some c
    | _ => none
  match lits with
  | [.ConStringCp _ v, .ConString _ w] =>
    unless v.val.kind == .cp && v.val.elems == #[0x61, 0xDC80, 0x1F600] do
      throw <| .userError s!"Unexpected code points {v.val.elems}"
    unless w.val == "\\udc80" do
      throw <| .userError s!"Unexpected string {w.val.quote}"
    let some s := Strata.Str.StrOf.ofList? .smt [0x61, 0xDC80, 0x1F600]
      | throw <| .userError "not an SMT-LIB string"
    unless PyConstToCore default (lits[0]!) == .strConstOf default .smt s do
      throw <| .userError s!"Unexpected literal {PyConstToCore default (lits[0]!)}"
  | _ => throw <| .userError s!"Unexpected constants {lits.map toString}"

-- `'\ud800'` (one code point) and `'\\ud800'` (six characters) are different strings: `a`
-- equals its own literal, and `a == b` is not proved (reported unknown, not refuted, as this
-- path reports a script's failed assertion).
#guard_msgs in
#eval withPython fun pythonCmd => do
  let program :=
"a: str = '\\ud800'
b: str = '\\\\ud800'
assert a == '\\ud800'
assert a == b
"
  let verdicts ← directVerdicts pythonCmd program
  unless verdicts == [("py_assertion", "✅ pass"), ("py_assertion", "❓ unknown")] do
    throw <| .userError s!"Unexpected verdicts {verdicts}"

-- A docstring holding a lone surrogate is skipped as any docstring is: the program translates to
-- the same Core program as its escaped twin, and the direct translation (`strataPy
-- pyAnalyzeToGoto`, in a subprocess, so a panic's stderr is seen) runs without a panic.
#guard_msgs in
#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let pyFile := tmpDir / "doc.py"
  IO.FS.writeFile pyFile "\"\"\"doc \\ud800\"\"\"\nx: int = 1\n"
  let ionFile ← StrataPython.Dyn.TestUtil.compilePython pythonCmd pyFile tmpDir
  let out ← IO.Process.output {
    cmd := ((← IO.currentDir) / ".lake" / "build" / "bin" / "strataPy").toString
    args := #["pyAnalyzeToGoto", ionFile.toString], cwd := some tmpDir }
  if hasSub out.stderr "PANIC" then
    throw <| .userError s!"The docstring made the translation panic:\n{out.stderr}"
  let core (program : String) : IO String := do
    let stmts ← pythonStmts pythonCmd program
    let pgm := StrataPython.pythonToCore coreSignatures stmts StrataPython.Core.prelude "test.py"
    return toString (Std.format pgm)
  let lone ← core "\"\"\"doc \\ud800\"\"\"\nx: int = 1\n"
  let escaped ← core "\"\"\"doc \\\\ud800\"\"\"\nx: int = 1\n"
  unless lone == escaped && hasSub lone "x" do
    throw <| .userError s!"The docstring changed the program:\n{lone}\n---\n{escaped}"

-- A list literal of strings holding a lone surrogate is a `ListStr`: it translates to `ListStr_nil`,
-- as its escaped twin does (the `List[str]` annotation alone produces no `ListStr_nil`).
#guard_msgs in
#eval withPython fun pythonCmd => do
  let stmts ← pythonStmts pythonCmd "l: List[str] = ['\\ud800']\n"
  let pgm := StrataPython.pythonToCore coreSignatures stmts StrataPython.Core.prelude "test.py"
  let core := toString (Std.format pgm)
  unless hasSub core "ListStr_nil" do
    throw <| .userError s!"The list literal is not a ListStr:\n{core}"

/-! ## The Laurel translation: `str` as an SMT-LIB string -/

-- An emoji is in SMT-LIB's alphabet: a program over one gets the verdicts of the same program over
-- an ASCII character. (The Laurel model proves none of these `len`, `in` and indexing facts on a
-- `str`, ASCII or not: they are `unknown` either way.)
#guard_msgs in
#eval withPython fun pythonCmd => do
  let program (ch : String) :=
s!"def main() -> None:
    s: str = 'a{ch}b'
    e: str = '{ch}'
    t: str = s + e
    assert t != s
    assert len(s) == 3
    assert e in s
    assert s[1] == e
    assert s[-1] == 'b'
    assert len(t) == 4
"
  let verdicts (ch : String) : IO (List (Nat × String)) := do
    let diags ← processPythonFile pythonCmd (stringInputContext "test.py" (program ch))
    return diags.toList.map fun d => (d.start.line, d.message)
  let emoji ← verdicts "😀"
  let ascii ← verdicts "x"
  unless emoji == ascii do
    throw <| .userError s!"An emoji and an ASCII character differ: {emoji} vs {ascii}"
  if emoji.any (hasSub ·.2 "U+30000") then
    throw <| .userError s!"The emoji was refused: {emoji}"

-- A code point at or above U+30000 has no SMT-LIB string: the literal is reported. (The Laurel
-- literal carries no source location, so the message is read from the translation itself.)
#guard_msgs in
#eval withPython fun pythonCmd => do
  let program :=
"def main() -> None:
    c: str = '\\U000E007F'
    assert len(c) == 1
"
  let msgs ← withPythonToLaurel pythonCmd (stringInputContext "test.py" program) fun laurel _ => do
    let (_, msgs) ← translateCombinedLaurel laurel
    pure msgs
  unless msgs.any (·.message.startsWith "string literals with a code point at or above U+30000") do
    throw <| .userError s!"Expected the literal to be reported, got: {msgs.map (·.message)}"

-- A lone surrogate has no Lean `String`, so no Laurel string literal: a translation error.
#guard_msgs in
#eval withPython fun pythonCmd => do
  let program :=
"def main() -> None:
    a: str = '\\ud800'
    assert a != '\\\\ud800'
"
  match ← (processPythonFile pythonCmd (stringInputContext "test.py" program)).toBaseIO with
  | .ok diags =>
    unless diags.any (hasSub ·.message "lone surrogate") do
      throw <| .userError s!"Expected the literal to be refused, got: {diags.map (·.message)}"
  | .error e =>
    unless hasSub (toString e) "lone surrogate" do
      throw <| .userError s!"Expected the literal to be refused, got: {e}"
