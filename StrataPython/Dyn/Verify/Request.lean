/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Report
public import StrataDyn.Util.JsonScan
public import StrataDyn.Util.LineTable
public import StrataDyn.Util.Sha256

set_option autoImplicit false

/-!
# The verify command's request and the script's bytes

`Request.read` reads the request from standard input's bytes: valid UTF-8, and one JSON object with
exactly the keys `runtime` (a string), `budgetSeconds` (an integer from 1 to 3600), `filename` (a
string) and `source` (a string). Before Lean's JSON reader runs, the raw scan of
`StrataDyn/Util/JsonScan.lean` in the StrataDyn package refuses what the reader would read wrongly or slowly:
- a key that one object gives twice, at any depth, since the reader keeps only the last one;
- an object or an array inside the request's object, which is flat, since the reader recurses on
  the native stack;
- a number with a fraction or an exponent, since `budgetSeconds` is an integer, and a number of more
  than 10 characters, since the reader reads digits in time quadratic in their count.
A request that can't be read is the caller's bug, and `Request.read` gives a message that says what
is wrong.

The scan also finds the `\u` escapes of lone surrogates, which the reader replaces with U+FFFD.
One is a refusal of stage "input", rule "lone-surrogate", and so is a runtime name that isn't a safe
relative path (rule "unknown-runtime", `runtimeNameProblem`): the request is read, and the run is
refused. When `source` holds a lone surrogate, the script has no UTF-8 bytes, and `Request.read`
gives none.

Otherwise `Source.ofText` encodes the script's text as UTF-8; these bytes are the ones that PyHard
parses, and `Source.sha256` is their sha256. `Source.refusals` gives one refusal of stage "input"
for each of these rules that the bytes break, at the first place that breaks it:
- "bom": they start with a byte-order mark;
- "lone-cr": they have a carriage return that doesn't end a line (CPython reads it as a line end);
- "nul": they hold a NUL character, which CPython refuses;
- "coding": line 1, or line 2 when CPython reads it, declares an encoding other than UTF-8 (PEP
  263). CPython reads line 2's declaration only when line 1 declares no encoding and holds nothing
  but spaces, tabs and form feeds, maybe followed by a comment.

The script's module is always `__main__`; the file name only labels the report. `Source.position`
turns a byte range of the bytes into 1-based lines and 1-based columns counted in Unicode
characters, by the line table of `StrataDyn/Util/LineTable.lean` in the StrataDyn package.
-/

namespace StrataPython.Dyn.Verify

open Lean Strata.Dyn.Verify Strata.Dyn.Util

public section

@[expose] section

/-- The module of the script, whatever its file name. -/
def scriptModule : String := "__main__"

/-- A refusal of the stage "input" by the rule `rule`. -/
def inputRefusal (rule message : String) (site : Option Site := none) : Refusal :=
  { stage := "input", rule := some rule, message, site }

/-! ## The script's bytes -/

/-- The script's bytes, with their line table. -/
structure Source extends LineTable

/-- The script's bytes: its text `text`, encoded as UTF-8. -/
def Source.ofText (text : String) : Source := { toLineTable := LineTable.ofBytes text.toUTF8 }

/-- The hex sha256 of the script's bytes. -/
def Source.sha256 (s : Source) : String := Sha256.hex s.bytes

/-- The first offset `i` of `bytes` for which `p i` holds, if there is one. -/
def firstOffset (bytes : ByteArray) (p : Nat → Bool) : Option Nat := Id.run do
  for i in [0:bytes.size] do
    if p i then return some i
  return none

/-- The name after the first "coding:" or "coding=" that a name follows, in a line's characters, as
CPython's tokenizer reads it: after spaces and tabs, the longest run of ASCII letters, digits, '-',
'_' and '.', which may hold "coding" too. -/
def codingName : List Char → Option String
  | [] => none
  | x :: rest =>
    match x, rest with
    | 'c', 'o' :: 'd' :: 'i' :: 'n' :: 'g' :: c :: more =>
      if c == ':' || c == '=' then
        let name := String.ofList ((more.dropWhile (fun c => c == ' ' || c == '\t')).takeWhile
          fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')
        if name.isEmpty then codingName rest else some name
      else codingName rest
    | _, _ => codingName rest

/-- The encoding that a coding declaration on line `l` names, if `l` has one (PEP 263: a comment
holding "coding:" or "coding=" followed by the name). -/
def codingOf (l : String) : Option String :=
  let t := l.toList.dropWhile (fun c => c == ' ' || c == '\t' || c == '\x0c')
  if t.head? != some '#' then none else codingName t

/-- Whether the line `l` holds only spaces, tabs and form feeds, then a comment or nothing, so that
CPython reads a coding declaration on the next line (PEP 263). -/
def isBlankOrComment (l : String) : Bool :=
  match l.toList.dropWhile (fun c => c == ' ' || c == '\t' || c == '\x0c') with
  | [] => true
  | c :: _ => c == '#'

/-- Whether `name` is one of the names of UTF-8 that PyHard accepts in a coding declaration: "utf-8"
or "utf8", in any case and with `_` for `-`, or a name that starts with "utf-8-". CPython reads some
other names as UTF-8 too (e.g. "u8" and "cp65001"); PyHard refuses them. -/
def isUtf8Name (name : String) : Bool :=
  let n := (name.toLower.map fun c => if c == '_' then '-' else c)
  n == "utf-8" || n == "utf8" || n.startsWith "utf-8-"

/-- The site of the bytes from `start` to `stop` of the script. -/
def scriptSite (start stop : Nat) : Site := { module := scriptModule, start, stop }

/-- The refusals of the script's bytes `s`: one for each rule that they break, at the first place
that breaks it. -/
def Source.refusals (s : Source) : Array Refusal :=
  let b := s.bytes
  let bom := if b.size ≥ 3 && b[0]! == 0xEF && b[1]! == 0xBB && b[2]! == 0xBF then
      #[inputRefusal "bom" "the source starts with a byte-order mark" (scriptSite 0 3)]
    else #[]
  let cr := (firstOffset b fun i => b[i]! == 13 && (i + 1 ≥ b.size || b[i + 1]! != 10)).toArray.map
    fun i => inputRefusal "lone-cr" "the source has a carriage return that doesn't end a line"
      (scriptSite i (i + 1))
  let nul := (firstOffset b fun i => b[i]! == 0).toArray.map fun i =>
    inputRefusal "nul" "the source holds a NUL character" (scriptSite i (i + 1))
  -- Line `n`'s range and text; line 1's text without a byte-order mark, as CPython reads it.
  let line (n : Nat) : Option (Nat × Nat × String) := do
    let (start, stop) ← s.lineRange n
    let t := (String.fromUTF8? (b.extract start stop)).getD ""
    return (start, stop, if n == 1 && t.startsWith "\uFEFF" then String.ofList (t.toList.drop 1) else t)
  let readsLine2 := match line 1 with
    | some (_, _, t) => (codingOf t).isNone && isBlankOrComment t
    | none => false
  let coding := ((if readsLine2 then [1, 2] else [1]).filterMap fun n => do
    let (start, stop, t) ← line n
    let name ← codingOf t
    if isUtf8Name name then none
    else some (inputRefusal "coding"
      s!"line {n} declares the encoding '{name}', and the source must be UTF-8"
      (scriptSite start stop))).take 1
  bom ++ cr ++ nul ++ coding.toArray

/-- The position of the byte range from `start` to `stop`, if it fits the source. -/
def Source.position (s : Source) (start stop : Nat) : Option Position := do
  if start > stop then none
  let (line, col) ← s.lineCol start
  let (endLine, endCol) ← s.lineCol stop
  return { line, col, endLine, endCol }

/-- The position of a site of the module `module`, the script's; none for another module's. -/
def Source.locate (s : Source) (module : String) (site : Site) : Option Position :=
  if site.module == module then s.position site.start site.stop else none

/-! ## The request -/

/-- The verify command's request. -/
structure Request where
  /-- The name of the runtime to run the script with, e.g. "pyhard-demo/1". -/
  runtime : String
  /-- The run's time budget in seconds, from 1 to 3600. -/
  budgetSeconds : Nat
  /-- The script's file name, which labels the report. -/
  filename : String
  deriving DecidableEq, Repr, Inhabited

/-- The largest time budget that a request may ask for, in seconds. -/
def maxBudgetSeconds : Nat := 3600

/-- The most characters that a number of the request may have. -/
def maxRequestNumberLength : Nat := 10

/-- Whether `c` may be in a runtime's name: an ASCII letter or digit, `.`, `_`, `/` or `-`. -/
def isRuntimeNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == '/' || c == '-'

/-- Why the runtime name `name` isn't a safe relative path, if it isn't: it is empty, holds a
character other than an ASCII letter or digit, `.`, `_`, `/` and `-`, starts with `/`, or has an
empty part, a part `.` or a part `..`. So no two accepted names differ only by `.`, `..` or empty
parts, and no part of the name leads out of the folder of the runtimes (a symbolic link in that
folder still may do both). -/
def runtimeNameProblem (name : String) : Option String :=
  let what := s!"the runtime name '{name}'"
  if name.isEmpty then some "the runtime name is empty"
  else if let some c := name.toList.find? (!isRuntimeNameChar ·) then
    some s!"{what} holds the character {repr c}, and a runtime name holds only ASCII letters and digits, '.', '_', '/' and '-'"
  else if name.startsWith "/" then some s!"{what} starts with '/'"
  else
    let parts := name.splitOn "/"
    if parts.contains "" then some s!"{what} has an empty part"
    else if parts.contains "." then some s!"{what} has a part '.'"
    else if parts.contains ".." then some s!"{what} has a part '..'"
    else none

/-- The text of the request's bytes from `start`, at most `n` bytes. -/
def excerpt (bytes : ByteArray) (start n : Nat) : String :=
  (String.fromUTF8? (bytes.extract start (start + n))).getD ""

/-- The raw scan of the bytes `bytes`, and the JSON value that Lean's reader reads from them. The
reader runs only after these checks pass: the bytes are UTF-8, no object gives a key twice, at most
`depth` objects and arrays are open at once, and no number has a fraction or an exponent or more than
`maxDigits` characters. An error message starts with `what` and names the check that fails;
`tooDeep pos` is the message for an object or an array that opens too deep, at byte `pos`. An escape
of a lone surrogate passes; the scan gives the first one, and the top-level members whose values
hold one. -/
def scanThenParse (what : String) (bytes : ByteArray) (depth maxDigits : Nat)
    (tooDeep : Nat → String := fun pos => s!"{what} nests objects and arrays more than {depth} deep, at byte {pos}") :
    Except String (JsonScan.Scan × Json) := do
  let some text := String.fromUTF8? bytes | throw s!"{what} is not UTF-8"
  let scan ← match JsonScan.scan bytes depth with
    | .ok s => pure s
    | .error (.malformed pos) => throw s!"{what} is not JSON: it goes wrong at byte {pos}"
    | .error (.duplicateKey pos key) => throw s!"{what} gives the key '{key}' twice in one object, the second time at byte {pos}"
    | .error (.tooDeep pos) => throw (tooDeep pos)
  if let some pos := scan.nonInteger then throw s!"{what} has a number with a fraction or an exponent, at byte {pos}"
  if scan.longestNumber > maxDigits then throw s!"{what} has a number of more than {maxDigits} characters"
  match Json.parse text with
  | .ok j => pure (scan, j)
  | .error e => throw s!"{what} is not JSON: {e}"

/-- A request as `Request.read` reads it. -/
structure RequestRead where
  request : Request
  /-- The script's bytes; none when `source` holds a lone surrogate, which no UTF-8 bytes hold. -/
  source : Option Source
  /-- The refusals of stage "input": a lone surrogate, a runtime name that isn't a safe relative
  path, and those of the script's bytes. -/
  refusals : Array Refusal

/-- The request that standard input's bytes `stdin` hold, the script's bytes, and the refusals of
the input checks. An error is a request that can't be read, which is the caller's bug; its message
says why. -/
def Request.read (stdin : ByteArray) : Except String RequestRead := do
  let what := "the request"
  let (scan, j) ← scanThenParse what stdin 1 maxRequestNumberLength fun pos =>
    s!"the request has an object or an array inside it, at byte {pos}, and its fields hold only strings and a number"
  fieldsExactly what j ["runtime", "budgetSeconds", "filename", "source"]
  let runtime ← field what j "runtime" Json.getStr? "a string"
  let budget ← field what j "budgetSeconds" Json.getInt? "an integer"
  unless 1 ≤ budget && budget ≤ (maxBudgetSeconds : Int) do
    throw s!"the field 'budgetSeconds' of the request must be from 1 to {maxBudgetSeconds}"
  let filename ← field what j "filename" Json.getStr? "a string"
  let text ← field what j "source" Json.getStr? "a string"
  let lone := scan.loneSurrogate.toArray.map fun pos =>
    inputRefusal "lone-surrogate"
      s!"the request holds the escape {excerpt stdin pos 6} of a lone surrogate, at byte {pos}"
  let name := (runtimeNameProblem runtime).toArray.map (inputRefusal "unknown-runtime")
  let source := if scan.loneMembers.contains "source" then none else some (Source.ofText text)
  return { request := { runtime, budgetSeconds := budget.toNat, filename }, source,
           refusals := lone ++ name ++ ((source.map (·.refusals)).getD #[]) }

end

end -- public section

end StrataPython.Dyn.Verify
