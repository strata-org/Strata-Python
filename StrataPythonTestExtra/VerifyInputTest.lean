/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Dyn.Verify.Input
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The verify command's syntax tree, on trees that `strata_python.gen` writes

A script with non-ASCII text, CRLF line ends, tabs, a lambda and comprehensions has no refusal of
its bytes, and every range of its tree fits them; a node's position counts columns in characters.
An empty module reads too. An Ion file that holds no Python module is refused. The categories that
the range checks treat as located are exactly those whose CPython 3.12 nodes have a line number.
CPython 3.12 reads every script that the input checks accept, among thousands of first and second
lines that may declare an encoding, as UTF-8 or not at all, and reads none of the refused ones as
UTF-8 (`verify_input/coding_check.py`). -/

namespace StrataPython.VerifyInputExtraTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)
open StrataPython.Dyn.Verify StrataDDM

/-- Writes the bytes of `text` as `name.py` in `dir`, compiles them to Ion, and reads the tree. -/
private meta def load (python dir : System.FilePath) (name text : String) :
    IO (Source × Array (StrataPython.stmt SourceRange)) := do
  let src := Source.ofText text
  unless src.refusals.isEmpty do throw <| .userError s!"{name}: the bytes were refused"
  let py := dir / s!"{name}.py"
  IO.FS.writeBinFile py src.bytes
  let ion ← compilePython python py dir
  match readTree ion.toString (← IO.FS.readBinFile ion) with
  | .ok stmts => return (src, stmts)
  | .error e => throw <| .userError s!"{name}: {e}"

/-- The script of the first test. -/
private meta def script : String :=
  "import os\r\ns = 'é'\r\nf = lambda x: [y for y in x]\r\nif s:\r\n\tprint(f(s), {k: 1 for k in s})\r\n"

/-- Where `print` is in `script`: line 5, after a tab. -/
private meta def printAt : Position := { line := 5, col := 2, endLine := 5, endCol := 7 }

#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let (src, stmts) ← load python dir "script" script
  if let some why := checkRanges src stmts then throw <| .userError s!"script: {why}"
  -- The name `print`, on line 5 after a tab: column 2.
  let nodes := (treeNodes stmts).toList
  let some (_, r) := nodes.find? fun (n, r) =>
      (n.map (·.name == "Name")).getD false && r.stop.byteIdx - r.start.byteIdx == 5 &&
        (String.fromUTF8? (src.bytes.extract r.start.byteIdx r.stop.byteIdx)) == some "print"
    | throw <| .userError "script: no Name node for print"
  let pos := src.position r.start.byteIdx r.stop.byteIdx
  unless pos == some printAt do
    throw <| .userError s!"script: print is at {repr pos}"
  -- An empty module reads, and fits.
  let (esrc, estmts) ← load python dir "empty" ""
  unless estmts.isEmpty && (checkRanges esrc estmts).isNone do
    throw <| .userError "empty: not an empty module that fits"
  -- An Ion file that holds no Python module: the Python dialect itself.
  let dialect := dir / "dialect.st.ion"
  IO.FS.writeBinFile dialect StrataPython.Python.toIon
  match readTree dialect.toString (← IO.FS.readBinFile dialect) with
  | .ok _ => throw <| .userError "dialect: read as a module"
  | .error e =>
    unless e.startsWith s!"Error reading {dialect}: " do throw <| .userError s!"dialect: {e}"

-- The located categories are the AST categories whose CPython 3.12 nodes have a line number.
#eval show IO Unit from withPython fun python => do
  let out ← IO.Process.output { cmd := python.toString, args := #["-c",
    "import ast\n" ++
    "cats = set()\n" ++
    "for b in ast.AST.__subclasses__():\n" ++
    "  if 'lineno' in getattr(b, '_attributes', ()) or any('lineno' in getattr(c, '_attributes', ()) for c in b.__subclasses__()):\n" ++
    "    cats.add(b.__name__)\n" ++
    "print(' '.join(sorted(cats)))"] }
  let cpython := (out.stdout.trimAscii.toString.splitOn " ").toArray.qsort (· < ·)
  let ours := locatedCategories.toArray.qsort (· < ·)
  unless cpython == ours do
    throw <| .userError s!"located categories: CPython has {cpython}, the check has {ours}"

/-! ## The coding check against CPython 3.12 -/

/-- First lines that may declare an encoding: whitespace, then a comment, a comment after code, or
the text of a declaration in a string constant, which declares nothing; with text before the word,
the word, a separator, an encoding name and an ending, each combined with every other. -/
private meta def codingLines : List String := Id.run do
  let mut out := []
  for pre in ["", " ", "\t", "\x0c", "\x0b", " \x0c\t"] do
    for (start, stop) in [("#", ""), ("x = 1 #", ""), ("s = \"", "\"")] do
      for mid in ["", "-*- ", "vim: set file"] do
        for kw in ["coding", "Coding", "encoding"] do
          for sep in [":", "=", " :", ":\t", "=  "] do
            for name in ["latin-1", "utf-8", "utf8", "UTF_8", "utf-8-sig", "ascii", "utf-8-xyz", "cp1252"] do
              for suf in ["", " -*-"] do
                out := (pre ++ start ++ mid ++ kw ++ sep ++ name ++ suf ++ stop) :: out
  return out.reverse

/-- The scripts of the differential: each line of `codingLines` as line 1, and every 13th as line 2
after a first line that is empty, holds whitespace, a comment, code, code and a comment, or a
declaration of UTF-8, with LF and with CRLF line ends. Each script assigns `x = 'é'` last. -/
private meta def codingScripts : List String :=
  let last := "x = 'é'"
  let firsts := ["#!/usr/bin/env python3", "pass", "\x0c", "# a comment", " \t# a comment", "", " \t", "\x0b",
    "x = 1  # a comment", "# coding:", "# coding: utf-8", "# -*- coding: utf8 -*-"]
  codingLines.map (· ++ "\n" ++ last ++ "\n") ++
    ((codingLines.zipIdx.filter (·.2 % 13 == 0)).flatMap fun (l, _) => firsts.flatMap fun f =>
      [f ++ "\n" ++ l ++ "\n" ++ last ++ "\n", f ++ "\r\n" ++ l ++ "\r\n" ++ last ++ "\r\n"])

/-- The hex of the bytes `b`. -/
private meta def hexOf (b : ByteArray) : String :=
  b.foldl (init := "") fun s x =>
    let d (n : UInt8) := "0123456789abcdef".toList[n.toNat]!
    (s.push (d (x >>> 4))).push (d (x &&& 0xF))

-- CPython 3.12 reads every script whose bytes the input checks accept safely, by both of its
-- tokenizers (`coding_check.py`): as UTF-8, or not at all, with a SyntaxError. Every script that it
-- reads in another encoding, e.g. with spaces, a tab or a form feed before a '#' that declares
-- latin-1, is refused, and no script that both tokenizers read as UTF-8 is, e.g. one whose line 2
-- declares latin-1 after a line 1 of code.
#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  let cases := dir / "cases.txt"
  let lines := codingScripts.map fun t =>
    let flag := if (Source.ofText t).refusals.isEmpty then "1" else "0"
    s!"{flag} {hexOf t.toUTF8}"
  IO.FS.writeFile cases ("\n".intercalate lines ++ "\n")
  let args := #["StrataPythonTestExtra/verify_input/coding_check.py", cases.toString]
  let out ← IO.Process.output { cmd := python.toString, args }
  unless out.exitCode == 0 do throw <| .userError s!"coding_check.py failed: {out.stderr}"
  let ls := (out.stdout.splitOn "\n").filter (!·.isEmpty)
  let bad := ls.filter (·.startsWith "ACCEPTED-UNSAFE")
  unless bad.isEmpty do throw <| .userError s!"accepted, but CPython reads it in another encoding: {bad.take 5}"
  let strict := ls.filter (·.startsWith "REFUSED-UTF8")
  unless strict.isEmpty do throw <| .userError s!"refused, but CPython reads it as UTF-8: {strict.take 5}"
  match (ls.getLast?.getD "").splitOn " " with
  | ["accepted", a, "unsafe", n, "refused-unsafe", r, "refused-utf8", "0"] =>
    unless a.toNat! > 0 && n.toNat! > 0 && n == r do
      throw <| .userError s!"coding_check.py: {ls.getLast?}"
  | _ => throw <| .userError s!"coding_check.py: {out.stdout}"

end StrataPython.VerifyInputExtraTest
