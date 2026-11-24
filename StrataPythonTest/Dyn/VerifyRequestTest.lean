/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Request
meta import StrataPython.Dyn.Verify.Request

set_option autoImplicit false

/-! # The verify command's request and the script's bytes

The request: a valid one; each key missing, extra or given twice, also with an escape; an object or
an array inside it; wrong types and budgets out of range; numbers with a fraction or an exponent,
and long numbers; stdin that isn't UTF-8, isn't JSON or isn't an object; the escapes of lone
surrogates, each a refusal, and those that aren't lone; the runtime names that aren't safe relative
paths. The script's bytes: what they accept (CRLF, tabs, text that isn't ASCII), each of their
refusals at its place, the bytes that the escapes give, and their sha256. The positions of byte
ranges; the refusals in a report; and a report's null sha256 when the source holds a lone
surrogate. -/

namespace StrataPython.Dyn.VerifyRequestTest

open Strata.Dyn.Verify StrataPython.Dyn.Verify

/-- A request's JSON text with the members `fields` (each a key and the JSON text of its value), in
order. -/
def req (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => s!"\"{k}\": {v}") ++ "}"

/-- The members of a valid request. -/
def good : List (String × String) :=
  [("runtime", "\"pyhard-demo/1\""), ("budgetSeconds", "120"), ("filename", "\"task.py\""),
   ("source", "\"x = 1\\n\"")]

/-- `good` with the value of `k` replaced by the JSON text `v`. -/
def with_ (k v : String) : List (String × String) := good.map fun (k', v') => (k', if k' == k then v else v')

/-- What `Request.read` says of the text `t`: why it can't be read, or the request's runtime,
budget, file name and source, and the rule and message of each refusal. -/
def readOf (t : String) : String :=
  match Request.read t.toUTF8 with
  | .error e => s!"usage: {e}"
  | .ok rr =>
    let r := rr.request
    let src := match rr.source with
      | some s => repr ((String.fromUTF8? s.bytes).getD "")
      | none => "(no bytes)"
    s!"{r.runtime} {r.budgetSeconds} {r.filename} {src}" ++
      String.join (rr.refusals.toList.map fun f => s!" | {f.rule.getD ""}: {f.message}")

/-- The rules of the refusals of the request text `t`, or none if it can't be read. -/
def rulesOf (t : String) : Option (List String) :=
  match Request.read t.toUTF8 with
  | .error _ => none
  | .ok rr => some (rr.refusals.toList.map (·.rule.getD ""))

/-! ## The request -/

/-- The request of `good`. -/
def goodRequest : Request :=
  { runtime := "pyhard-demo/1", budgetSeconds := 120, filename := "task.py" }

/-- The request that `Request.read` reads from `t`, whether it gives the script's bytes, and the
number of its refusals. -/
def requestOf (t : String) : Option (Request × Bool × Nat) :=
  match Request.read t.toUTF8 with
  | .error _ => none
  | .ok rr => some (rr.request, rr.source.isSome, rr.refusals.size)

#guard requestOf (req good) == some (goodRequest, true, 0)
-- The keys may come in any order.
#guard requestOf (req good.reverse) == some (goodRequest, true, 0)
#guard (match Request.read (req good).toUTF8 with
  | .ok { source := some s, .. } => s.bytes == "x = 1\n".toUTF8
  | _ => false)

/--
info: usage: the request has no field 'runtime'
usage: the request has no field 'budgetSeconds'
usage: the request has no field 'filename'
usage: the request has no field 'source'
usage: the request has an unknown field 'models'
usage: the request gives the key 'runtime' twice in one object, the second time at byte 95
usage: the request gives the key 'budgetSeconds' twice in one object, the second time at byte 95
usage: the request gives the key 'filename' twice in one object, the second time at byte 95
usage: the request gives the key 'source' twice in one object, the second time at byte 95
usage: the request gives the key 'source' twice in one object, the second time at byte 95
-/
#guard_msgs in
#eval do
  -- Each key missing.
  for k in ["runtime", "budgetSeconds", "filename", "source"] do
    IO.println (readOf (req (good.filter (·.1 != k))))
  -- An extra key.
  IO.println (readOf (req (good ++ [("models", "\"m\"")])))
  -- Each key twice.
  for (k, v) in good do
    IO.println (readOf (req (good ++ [(k, v)])))
  -- "source" twice, once written with an escape: keys are compared after decoding.
  IO.println (readOf (req (good ++ [("\\u0073ource", "\"y\"")])))

/--
info: usage: the request has an object or an array inside it, at byte 84, and its fields hold only strings and a number
usage: the request has an object or an array inside it, at byte 84, and its fields hold only strings and a number
usage: the request has an object or an array inside it, at byte 105, and its fields hold only strings and a number
usage: the request gives the key 'runtime' twice in one object, the second time at byte 95
-/
#guard_msgs in
#eval do
  -- An object or an array inside the request is refused before Lean's reader sees it, also when
  -- it holds a key twice, and also as an extra field.
  IO.println (readOf (req (with_ "source" "{\"a\": 1, \"a\": 2}")))
  IO.println (readOf (req (with_ "source" "[\"x = 1\"]")))
  IO.println (readOf (req (good ++ [("models", "{}")])))
  -- The problem that comes first in the text is the one reported.
  IO.println (readOf (req (good ++ [("runtime", "\"x\""), ("models", "[]")])))

/--
info: usage: the field 'runtime' of the request is not a string
usage: the field 'budgetSeconds' of the request is not an integer
usage: the field 'budgetSeconds' of the request is not an integer
usage: the field 'filename' of the request is not a string
usage: the field 'source' of the request is not a string
usage: the field 'budgetSeconds' of the request must be from 1 to 3600
usage: the field 'budgetSeconds' of the request must be from 1 to 3600
usage: the field 'budgetSeconds' of the request must be from 1 to 3600
pyhard-demo/1 1 task.py "x = 1\n"
pyhard-demo/1 3600 task.py "x = 1\n"
-/
#guard_msgs in
#eval do
  -- Wrong types.
  IO.println (readOf (req (with_ "runtime" "1")))
  IO.println (readOf (req (with_ "budgetSeconds" "\"120\"")))
  IO.println (readOf (req (with_ "budgetSeconds" "true")))
  IO.println (readOf (req (with_ "filename" "null")))
  IO.println (readOf (req (with_ "source" "1")))
  -- Budgets out of range, and the two ends of the range.
  IO.println (readOf (req (with_ "budgetSeconds" "0")))
  IO.println (readOf (req (with_ "budgetSeconds" "3601")))
  IO.println (readOf (req (with_ "budgetSeconds" "-5")))
  IO.println (readOf (req (with_ "budgetSeconds" "1")))
  IO.println (readOf (req (with_ "budgetSeconds" "3600")))

/--
info: usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number with a fraction or an exponent, at byte 46
usage: the request has a number of more than 10 characters
usage: the request has a number of more than 10 characters
usage: the field 'budgetSeconds' of the request must be from 1 to 3600
-/
#guard_msgs in
#eval do
  -- A number with a fraction or an exponent is refused before Lean's reader sees it, whatever its
  -- value, so a huge exponent costs nothing.
  for b in ["1e2", "120.0", "1.2e2", "12000e-2", "1.5", "1e300000"] do
    IO.println (readOf (req (with_ "budgetSeconds" b)))
  -- So is a number of more than 10 characters, also in an extra field.
  IO.println (readOf (req (with_ "budgetSeconds" (String.ofList (List.replicate 300000 '9')))))
  IO.println (readOf (req (good ++ [("x", "-1234567890")])))
  -- A number of 10 characters reaches the reader.
  IO.println (readOf (req (with_ "budgetSeconds" "1234567890")))

/--
info: usage: the request is not JSON: it goes wrong at byte 0
usage: the request is not JSON: it goes wrong at byte 1
usage: the request is not JSON: it goes wrong at byte 94
usage: the request is not an object
usage: the request is not an object
-/
#guard_msgs in
#eval do
  IO.println (readOf "")
  IO.println (readOf "{")
  IO.println (readOf (req good ++ ","))
  IO.println (readOf "[]")
  IO.println (readOf "\"x\"")

-- Bytes that aren't UTF-8: a byte that no character starts with, an encoded surrogate, an
-- overlong encoding, and a cut character.
#guard [#[0xFF], #[0xED, 0xA0, 0x80], #[0xC0, 0xAF], #[0xC3]].all fun b =>
  match Request.read ("{\"source\": \"".toUTF8 ++ ByteArray.mk b ++ "\"}".toUTF8) with
  | .error e => e == "the request is not UTF-8"
  | .ok _ => false

/-! ## Lone surrogates -/

/--
info: pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \ud800 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \uD800 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \udc00 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \ud800 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \ud800 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py (no bytes) | lone-surrogate: the request holds the escape \udc00 of a lone surrogate, at byte 85
pyhard-demo/1 120 task.py "😀"
pyhard-demo/1 120 task.py "\\ud800"
pyhard-demo/1 120 t�.py "x = 1\n" | lone-surrogate: the request holds the escape \udfff of a lone surrogate, at byte 65
-/
#guard_msgs in
#eval do
  -- High, upper case, low, before a character, two highs in a row, a low before a high.
  for s in ["\\ud800", "\\uD800", "\\udc00", "\\ud800A", "\\ud800\\ud800", "\\udc00\\ud800"] do
    IO.println (readOf (req (with_ "source" s!"\"{s}\"")))
  -- A valid pair is one character; an escaped backslash before "ud800" is no escape of a surrogate.
  IO.println (readOf (req (with_ "source" "\"\\ud83d\\ude00\"")))
  IO.println (readOf (req (with_ "source" "\"\\\\ud800\"")))
  -- In another field.
  IO.println (readOf (req (with_ "filename" "\"t\\udfff.py\"")))

-- A request that can't be read is a usage error, even when it also holds a lone surrogate.
#guard rulesOf (req ((good.filter (·.1 != "filename")).map fun (k, v) =>
  (k, if k == "source" then "\"\\ud800\"" else v))) == none

/-! ## Runtime names -/

-- Safe relative paths.
#guard ["pyhard-demo/1", "a", "A-Z_09.x/y", "a.b/c..d", "...a"].all (runtimeNameProblem · == none)

/--
info: the runtime name is empty
the runtime name '../x' has a part '..'
the runtime name 'a/../b' has a part '..'
the runtime name 'a/..' has a part '..'
the runtime name './a' has a part '.'
the runtime name 'a/.' has a part '.'
the runtime name '.' has a part '.'
the runtime name '/abs' starts with '/'
the runtime name 'a//b' has an empty part
the runtime name 'a/' has an empty part
the runtime name 'a b' holds the character ' ', and a runtime name holds only ASCII letters and digits, '.', '_', '/' and '-'
the runtime name 'a\b' holds the character '\\', and a runtime name holds only ASCII letters and digits, '.', '_', '/' and '-'
the runtime name 'é' holds the character 'é', and a runtime name holds only ASCII letters and digits, '.', '_', '/' and '-'
the runtime name '~/x' holds the character '~', and a runtime name holds only ASCII letters and digits, '.', '_', '/' and '-'
-/
#guard_msgs in
#eval for n in ["", "../x", "a/../b", "a/..", "./a", "a/.", ".", "/abs", "a//b", "a/", "a b", "a\\b", "é", "~/x"] do
  IO.println ((runtimeNameProblem n).getD "safe")

-- An unsafe runtime name is a refusal of the request, with rule "unknown-runtime"; with a lone
-- surrogate too, the request has both refusals.
#guard rulesOf (req (with_ "runtime" "\"../x\"")) == some ["unknown-runtime"]
#guard rulesOf (req ((with_ "runtime" "\"../x\"").map fun (k, v) => (k, if k == "source" then "\"\\ud800\"" else v))) ==
  some ["lone-surrogate", "unknown-runtime"]

/-! ## The script's bytes -/

/-- The rule and site of each refusal of the bytes of `t`. -/
def bytesOf (t : String) : List (String × Nat × Nat) :=
  (Source.ofText t).refusals.toList.map fun f =>
    (f.rule.getD "", (f.site.map (·.start)).getD 0, (f.site.map (·.stop)).getD 0)

-- LF and CRLF line ends, tabs and characters that aren't ASCII are fine, and so is no text.
#guard bytesOf "x = 1\n\ty = 'é'\r\nprint(x)\n" == []
#guard bytesOf "" == []
#guard bytesOf "\uFEFFx = 1\n" == [("bom", 0, 3)]
#guard bytesOf "x = 1\ny = 2\rz = 3\n" == [("lone-cr", 11, 12)]
#guard bytesOf "x = 1\r" == [("lone-cr", 5, 6)]
#guard bytesOf "x\x00\n" == [("nul", 1, 2)]
-- A coding declaration on line 1, or on line 2 after a line 1 that holds nothing but spaces, tabs
-- and form feeds, maybe followed by a comment, must name UTF-8; its refusal covers its line.
#guard bytesOf "# -*- coding: latin-1 -*-\nx = 1\n" == [("coding", 0, 25)]
#guard bytesOf "#!/usr/bin/env python3\n# vim: set fileencoding=latin-1 :\n" == [("coding", 23, 56)]
#guard bytesOf "# coding: utf-8\n" == []
#guard bytesOf "# coding=UTF_8\n" == []
#guard bytesOf "  # coding: utf-8-sig\n" == []
-- Spaces, a tab or a form feed before the '#' still make a coding declaration, as CPython reads it.
#guard bytesOf "  # coding: latin-1\n" == [("coding", 0, 19)]
#guard bytesOf "\t# coding: latin-1\n" == [("coding", 0, 18)]
#guard bytesOf "\x0c# coding: latin-1\n" == [("coding", 0, 18)]
-- The site of a declaration on a CRLF line leaves the line end out.
#guard bytesOf "# coding: latin-1\r\n" == [("coding", 0, 17)]
-- Line 2's declaration counts after a line 1 that holds nothing but spaces, tabs and form feeds,
-- maybe followed by a comment that declares no encoding, as CPython reads it.
#guard bytesOf "\n# coding: latin-1\n" == [("coding", 1, 18)]
#guard bytesOf " \t\x0c\r\n# coding: latin-1\n" == [("coding", 5, 22)]
#guard bytesOf "# coding:\n# coding: latin-1\n" == [("coding", 10, 27)]
-- After a line 1 with any other character, such as code or a vertical tab, or a line 1 that
-- declares an encoding, CPython doesn't read line 2's declaration, so it declares nothing.
#guard bytesOf "x = 1\n# coding: latin-1\n" == []
#guard bytesOf "x = 1  # a comment\n# coding: latin-1\n" == []
#guard bytesOf "\x0b\n# coding: latin-1\n" == []
#guard bytesOf "# coding: utf-8\n# coding: latin-1\n" == []
#guard bytesOf "# coding: latin-1\n# coding: ascii\n" == [("coding", 0, 17)]
-- Line 1's byte-order mark isn't part of the line: the text after the mark is a comment that declares
-- latin-1.
#guard bytesOf "\uFEFF# coding: latin-1\n" == [("bom", 0, 3), ("coding", 0, 20)]
-- The name is the longest run of name characters, "coding" included, as CPython reads it: CPython
-- knows no encoding "utf-8coding" and refuses the script. After a "coding=" that no name follows,
-- the scan goes on to the next "coding".
#guard bytesOf "# coding: utf-8coding\n" == [("coding", 0, 21)]
#guard bytesOf "# coding=:utf-8 coding: latin-1\n" == [("coding", 0, 31)]
-- On line 3, or outside a comment, it is no declaration.
#guard bytesOf "x = 1\ny = 2\n# coding: latin-1\n" == []
#guard bytesOf "s = 'coding: latin-1'\n" == []
-- Each rule that the bytes break gives one refusal, at the first place that breaks it.
#guard bytesOf "\uFEFF#\r\n# coding: latin-1\ry\x00\n" ==
  [("bom", 0, 3), ("lone-cr", 23, 24), ("nul", 25, 26), ("coding", 6, 26)]

/--
info: stage input, rule nul, message the source holds a NUL character
-/
#guard_msgs in
#eval for f in (Source.ofText "x\x00").refusals do
  IO.println s!"stage {f.stage}, rule {f.rule.getD ""}, message {f.message}"

-- Through the request: the escapes of a BOM, a lone CR and a NUL give those bytes, and the
-- request's refusals are those of its bytes.
#guard rulesOf (req (with_ "source" "\"\\ufeffa\\rb\\u0000\"")) == some ["bom", "lone-cr", "nul"]
#guard (match Request.read (req (with_ "source" "\"\\ufeffa\\rb\\u0000\"")).toUTF8 with
  | .ok { source := some s, .. } => s.bytes == ByteArray.mk #[0xEF, 0xBB, 0xBF, 0x61, 0x0D, 0x62, 0x00]
  | _ => false)

-- The sha256 is that of the UTF-8 bytes, and an escape gives the same bytes as the character.
#guard (Source.ofText "abc").sha256 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard (Source.ofText "é").bytes == ByteArray.mk #[0xC3, 0xA9]
#guard (match Request.read (req (with_ "source" "\"\\u00e9\"")).toUTF8,
              Request.read (req (with_ "source" "\"é\"")).toUTF8 with
  | .ok { source := some a, .. }, .ok { source := some b, .. } => a.sha256 == b.sha256
  | _, _ => false)

/-! ## Positions -/

-- Columns count characters: "é" is two bytes and one column.
def accents : Source := Source.ofText "s = \"éé\"; x\ny\n"
#guard accents.position 12 13 == some { line := 1, col := 11, endLine := 1, endCol := 12 }
#guard accents.position 14 15 == some { line := 2, col := 1, endLine := 2, endCol := 2 }
-- CRLF line ends; a range may span lines, and may end at the end of the bytes.
def crlf : Source := Source.ofText "a = 1\r\nb = 2\r\n"
#guard crlf.position 7 12 == some { line := 2, col := 1, endLine := 2, endCol := 6 }
#guard crlf.position 0 12 == some { line := 1, col := 1, endLine := 2, endCol := 6 }
#guard crlf.position 14 14 == some { line := 3, col := 1, endLine := 3, endCol := 1 }
-- A range past the end, or backwards, has no position.
#guard crlf.position 0 99 == none
#guard crlf.position 5 4 == none
-- A site of another module has no position in the script.
#guard crlf.locate scriptModule { module := "models", start := 0, stop := 1 } == none
#guard (crlf.locate scriptModule { module := scriptModule, start := 0, stop := 1 }).map (·.line) == some 1

/-! ## The refusals in a report -/

/-- A report's context for the file `filename` and the script's bytes `s`, if it has bytes. -/
def ctxOf (filename : String) (s : Option Source) : Context :=
  { profile := { properties := [], trusted := [] }, filename, sourceSha256 := s.map (·.sha256),
    runtimeName := "pyhard-demo/1", runtimeSha256 := "m", pyhard := "p",
    solver := { name := "z3", version := "4.12.6", timeoutSeconds := 5, incremental := false },
    locate := fun site => s.bind (·.locate scriptModule site) }

def crSource : Source := Source.ofText "x = 1\ny = 'é'\rz\n"

/--
info: "refused" "refused" [{"col":8,"endCol":9,"endLine":2,"line":2,"message":"the source has a carriage return that doesn't end a line","rule":"lone-cr","stage":"input"}]
-/
#guard_msgs in
#eval do
  let j := report (ctxOf "task.py" crSource) { refusals := crSource.refusals }
  IO.println s!"{j.getObjValD "decision"} {j.getObjValD "reason"} {(j.getObjValD "refusals").compress}"

/-- The report's `source` and `refusals` for the request text `t`, as `Request.read` reads it. -/
def reportOf (t : String) : String :=
  match Request.read t.toUTF8 with
  | .error e => s!"usage: {e}"
  | .ok rr =>
    let j := report (ctxOf rr.request.filename rr.source) { refusals := rr.refusals }
    s!"{(j.getObjValD "source").compress} {(j.getObjValD "refusals").compress}"

/--
info: {"filename":"task.py","sha256":null} [{"col":null,"endCol":null,"endLine":null,"line":null,"message":"the request holds the escape \\ud800 of a lone surrogate, at byte 86","rule":"lone-surrogate","stage":"input"}]
{"filename":"t�.py","sha256":"9e26bf369911c45c243c684147b23fc9e1dcfcf257d299a1c632016a6fcd33f4"} [{"col":null,"endCol":null,"endLine":null,"line":null,"message":"the request holds the escape \\udfff of a lone surrogate, at byte 65","rule":"lone-surrogate","stage":"input"}]
-/
#guard_msgs in
#eval do
  -- A lone surrogate in the source: the script has no bytes, and the report's sha256 is null.
  IO.println (reportOf (req (with_ "source" "\"x\\ud800\"")))
  -- In the file name: the script's bytes are hashed.
  IO.println (reportOf (req (with_ "filename" "\"t\\udfff.py\"")))

-- When the file name holds the first lone surrogate and the source a later one, the script still
-- has no bytes.
#guard (match Request.read (req ((with_ "filename" "\"\\udfff\"").map fun (k, v) =>
    (k, if k == "source" then "\"\\ud800\"" else v))).toUTF8 with
  | .ok rr => rr.source.isNone && rr.refusals.size == 1
  | .error _ => false)

end StrataPython.Dyn.VerifyRequestTest
