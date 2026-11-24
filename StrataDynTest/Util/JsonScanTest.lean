/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Util.JsonScan
meta import StrataDyn.Util.JsonScan
import Lean.Data.Json
meta import Lean.Data.Json
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # The raw scan of a JSON text

JSON texts that the scan accepts, and those that it refuses as malformed, each at the byte where it
finds out; and the scan accepts exactly the texts without a repeated key that Lean's JSON reader
accepts. A key that one object gives twice, at any depth, compared after its escapes are decoded as
Lean's reader decodes them; the same key in two objects, or at two depths, is fine. The escapes of
lone surrogates: high, low, upper and lower case, followed by a character, two highs in a row, a low
before a high, a valid pair, and an escaped backslash before `u`; and the members of a top-level
object whose values hold one. The depth bound, the first number with a fraction or an exponent, and
the longest number. On seeded random texts and values, the scan and Lean's reader agree on what is
JSON and on which objects give a key twice. The time is linear in the text's length for a long
string, a long key, many keys and deep nesting. -/

namespace Strata.Dyn.Util.JsonScanTest

open Strata.Dyn.Util.JsonScan Strata.Dyn.ScaleTiming

/-- The scan of the text `t`, with at most 64 objects and arrays open at once: the problem that
refuses it, or what the scan finds. -/
def scanOf (t : String) : Problem ⊕ Scan :=
  match scan t.toUTF8 64 with
  | .ok s => .inr s
  | .error p => .inl p

/-- Whether the scan accepts `t`. -/
def accepts (t : String) : Bool := scanOf t matches .inr _

/-- The first lone surrogate escape of `t`, if the scan accepts `t`. -/
def loneOf (t : String) : Option (Option Nat) :=
  match scanOf t with
  | .inr s => some s.loneSurrogate
  | .inl _ => none

/-! ## Accepted and malformed texts -/

#guard accepts "{}"
#guard accepts " [ ] "
#guard accepts "{\"a\": [1, -0.5e+3, 0, -0, 2E-7, 10, true, false, null, \"x\", {}, []]}\r\n"
#guard accepts "\"s\""
#guard accepts "12"
#guard accepts "{\"a\": {\"b\": {\"c\": [[[]]]}}}"
-- Escapes, and characters that aren't ASCII.
#guard accepts "[\"\\\" \\\\ \\/ \\b \\f \\n \\r \\t \\u00e9 é 😀\"]"

#guard scanOf "" == .inl (.malformed 0)
#guard scanOf "  " == .inl (.malformed 2)
#guard scanOf "{" == .inl (.malformed 1)
#guard scanOf "[1,]" == .inl (.malformed 3)
#guard scanOf "{\"a\":1,}" == .inl (.malformed 7)
#guard scanOf "{\"a\" 1}" == .inl (.malformed 5)
#guard scanOf "{1:2}" == .inl (.malformed 1)
#guard scanOf "[1 2]" == .inl (.malformed 3)
#guard scanOf "{\"a\":1]" == .inl (.malformed 6)
#guard scanOf "[1}" == .inl (.malformed 2)
#guard scanOf "{} {}" == .inl (.malformed 3)
#guard scanOf "01" == .inl (.malformed 1)
#guard scanOf "1." == .inl (.malformed 2)
#guard scanOf "-" == .inl (.malformed 1)
#guard scanOf "-a" == .inl (.malformed 1)
#guard scanOf "1e" == .inl (.malformed 2)
#guard scanOf "1e+" == .inl (.malformed 3)
#guard scanOf ".5" == .inl (.malformed 0)
#guard scanOf "+1" == .inl (.malformed 0)
#guard scanOf "tru" == .inl (.malformed 3)
#guard scanOf "nul1" == .inl (.malformed 3)
#guard scanOf "\"a" == .inl (.malformed 2)
#guard scanOf "\"\\x\"" == .inl (.malformed 2)
#guard scanOf "\"\\u12g4\"" == .inl (.malformed 5)
-- A control character in a string must be escaped.
#guard scanOf "\"a\nb\"" == .inl (.malformed 2)
#guard scanOf "\"a\tb\"" == .inl (.malformed 2)

/-- Texts without a repeated key, valid and malformed, to compare with Lean's reader. -/
def texts : List String := [
  "{}", "[]", "0", "-0", "1.5e3", "1E-2", "\"x\"", "true", "null", " {\"a\" : [ 1 , 2 ] } ",
  "{\"a\":{\"b\":[{\"c\":null}]}}", "\"\\ud800\"", "\"\\ud83d\\ude00\"", "\"\\u00e9\"", "\"é\"",
  "", " ", "{", "}", "[1,]", "{\"a\":1,}", "{\"a\" 1}", "{1:2}", "[1 2]", "{\"a\":1]", "[1}",
  "{} {}", "01", "1.", "-", "1e", "1e+", ".5", "+1", "tru", "nul1", "\"a", "\"\\x\"",
  "\"\\u12g4\"", "\"a\nb\"", "'a'", "[01]", "[-]", "{\"a\":}", "[,1]", "\"\\ud800\\u12g4\""]

-- The scan accepts each of these texts exactly when Lean's reader does.
#guard texts.all fun t => (scanOf t matches .inr _) == (Lean.Json.parse t matches .ok _)

/-! ## Keys given twice -/

#guard scanOf "{\"a\":1,\"a\":2}" == .inl (.duplicateKey 7 "a")
-- Keys are compared after their escapes are decoded.
#guard scanOf "{\"source\":1,\"\\u0073ource\":2}" == .inl (.duplicateKey 12 "source")
#guard scanOf "{\"a/b\":1,\"a\\/b\":2}" == .inl (.duplicateKey 9 "a/b")
#guard scanOf "{\"😀\":1,\"\\ud83d\\ude00\":2}" == .inl (.duplicateKey 10 "😀")
-- At any depth.
#guard scanOf "{\"x\":[{\"a\":1,\"a\":2}]}" == .inl (.duplicateKey 13 "a")
-- The same key in two objects, or at two depths, is fine.
#guard accepts "{\"x\":{\"a\":1},\"y\":{\"a\":2}}"
#guard accepts "[{\"a\":1},{\"a\":1}]"
#guard accepts "{\"a\":{\"a\":{\"a\":1}}}"
-- A key that comes after a closed inner object is compared with its own object's keys.
#guard accepts "{\"a\":{\"b\":1},\"b\":2}"
#guard scanOf "{\"a\":{\"b\":1},\"a\":2}" == .inl (.duplicateKey 13 "a")

/-- Whether Lean's reader keeps one key of the object `{k1: 1, k2: 2}`, where `k1` and `k2` are
the texts of two keys. -/
def leanMerges (k1 k2 : String) : Bool :=
  match Lean.Json.parse s!"\{\"{k1}\":1,\"{k2}\":2}" with
  | .ok (.obj kvs) => kvs.size == 1
  | _ => false

/-- Whether the scan finds a key twice in the object `{k1: 1, k2: 2}`. -/
def scanRepeats (k1 k2 : String) : Bool :=
  scanOf s!"\{\"{k1}\":1,\"{k2}\":2}" matches .inl (.duplicateKey ..)

/-- Pairs of key texts, as they are written between the quotes. -/
def keyPairs : List (String × String) := [
  ("a", "a"), ("a", "b"), ("source", "\\u0073ource"), ("\\u00e9", "é"), ("\\u00e9", "e"),
  ("😀", "\\ud83d\\ude00"), ("\\uD83D\\uDE00", "\\ud83d\\ude00"),
  -- Lean's reader decodes every lone surrogate to U+FFFD.
  ("\\ud800", "\\ufffd"), ("\\ud83d", "\\ude00"), ("\\ud800\\ud800", "\\ufffd\\ufffd"),
  ("\\ud800\\ud800", "\\ufffd"), ("\\udc00\\ud800", "\\ufffd\\ufffd"), ("\\ud800x", "\\ufffdx"),
  ("\\ud800\\n", "\\ufffd\\n"), ("\\ud800\\u0041", "\\ufffdA"), ("\\\\ud800", "\\\\ud800"),
  ("\\\\ud800", "\\ufffd")]

-- The scan finds a key twice exactly when Lean's reader keeps one of the two.
#guard keyPairs.all fun (k1, k2) => scanRepeats k1 k2 == leanMerges k1 k2
#guard (keyPairs.filter fun (k1, k2) => scanRepeats k1 k2).length == 13

/-! ## Lone surrogates -/

#guard loneOf "\"\\ud800\"" == some (some 1)
#guard loneOf "\"\\uD800\"" == some (some 1)
#guard loneOf "\"\\udc00\"" == some (some 1)
#guard loneOf "\"\\uDFFF\"" == some (some 1)
#guard loneOf "\"\\ud800A\"" == some (some 1)
-- Two high surrogates in a row: the first one is lone (and so is the second).
#guard loneOf "\"\\ud800\\ud800\"" == some (some 1)
-- The second high surrogate pairs with the low one after it; the first is still lone.
#guard loneOf "\"\\ud800\\ud800\\udc00\"" == some (some 1)
-- A low surrogate before a high one.
#guard loneOf "\"\\udc00\\ud800\"" == some (some 1)
-- A high surrogate before an escape that isn't a low surrogate, or before the string's end.
#guard loneOf "\"\\ud800\\n\"" == some (some 1)
#guard loneOf "\"\\ud800\\u0041\"" == some (some 1)
#guard loneOf "\"x\\ud800\"" == some (some 2)
-- A valid pair, and the characters next to surrogates.
#guard loneOf "\"\\ud83d\\ude00\"" == some none
#guard loneOf "\"\\uDBFF\\uDFFF\"" == some none
#guard loneOf "\"\\ud7ff\\ue000\"" == some none
-- An escaped backslash, then "ud800": no surrogate.
#guard loneOf "\"\\\\ud800\"" == some none
-- An escaped backslash, then a real escape of a lone surrogate.
#guard loneOf "\"\\\\\\ud800\"" == some (some 3)
-- In a key, and deep inside.
#guard loneOf "{\"\\ud800x\":1}" == some (some 2)
#guard loneOf "{\"a\":[\"x\",\"\\udfff\"]}" == some (some 11)
-- The first one of several.
#guard loneOf "[\"\\ud83d\\ude00\",\"\\udc01\",\"\\ud801\"]" == some (some 17)
-- A malformed text is refused as malformed, even after a lone surrogate.
#guard scanOf "[\"\\ud800\", 01]" == .inl (.malformed 12)

/-! ## The members whose values hold a lone surrogate -/

/-- The members of the top-level object of `t` whose values hold a lone surrogate escape. -/
def membersOf (t : String) : Option (List String) :=
  match scanOf t with
  | .inr s => some s.loneMembers.toList
  | .inl _ => none

-- Each member once, in order, also when its value holds the escape deep inside.
#guard membersOf "{\"a\":\"\\ud800\\ud800\",\"b\":\"x\",\"c\":[\"x\\udc00\"],\"d\":{\"e\":\"\\udfff\"}}" ==
  some ["a", "c", "d"]
-- A valid pair, or an escaped backslash, makes no member.
#guard membersOf "{\"a\":\"\\ud83d\\ude00\",\"b\":\"\\\\ud800\"}" == some []
-- An escape in a key belongs to no member, not even the one before it.
#guard membersOf "{\"a\":\"\\ud800\",\"\\udc00\":1}" == some ["a"]
#guard membersOf "{\"\\udc00\":\"x\"}" == some []
-- A nested object's key belongs to the member whose value holds it.
#guard membersOf "{\"a\":{\"\\udc00\":1}}" == some ["a"]
-- The key is decoded.
#guard membersOf "{\"\\u0073ource\":\"\\ud800\"}" == some ["source"]
-- A text that isn't an object has no members.
#guard membersOf "[\"\\ud800\"]" == some []
#guard membersOf "\"\\ud800\"" == some []

/-! ## Depth -/

/-- The problem that refuses `t` when at most `d` objects and arrays may be open at once, the
outermost included. -/
def depthOf (t : String) (d : Nat) : Option Problem :=
  match scan t.toUTF8 d with
  | .error p => some p
  | .ok _ => none

#guard (scan "1".toUTF8 0).toOption == some { longestNumber := 1 }
#guard (scan "[]".toUTF8 0).toOption.isNone
#guard depthOf "[]" 0 == some (.tooDeep 0)
#guard (scan "{\"a\":1}".toUTF8 1).toOption == some { longestNumber := 1 }
#guard depthOf "{\"a\":{}}" 1 == some (.tooDeep 5)
#guard depthOf "{\"a\":1,\"b\":[1]}" 1 == some (.tooDeep 11)
#guard (scan "[[[]],[[]]]".toUTF8 3).toOption == some {}
#guard depthOf "[[[]],[[[]]]]" 3 == some (.tooDeep 8)
-- The first problem is the one that the scan meets first.
#guard depthOf "{\"a\":1,\"a\":{}}" 1 == some (.duplicateKey 7 "a")
#guard depthOf "{\"a\":{},\"a\":1}" 1 == some (.tooDeep 5)

/-! ## Numbers -/

/-- The first number of `t` with a fraction or an exponent, and the length of its longest number. -/
def numbersOf (t : String) : Option (Option Nat × Nat) :=
  match scanOf t with
  | .inr s => some (s.nonInteger, s.longestNumber)
  | .inl _ => none

#guard numbersOf "[1, -12, 0, 3600]" == some (none, 4)
#guard numbersOf "[1, 2.5, 3e1]" == some (some 4, 3)
#guard numbersOf "{\"a\":1e2}" == some (some 5, 3)
#guard numbersOf "[12000e-2, 1.2e2, 120.0, 1E+2]" == some (some 1, 8)
-- A number at the end of the text, and a string of digits, which is no number.
#guard numbersOf "123456" == some (none, 6)
#guard numbersOf "1.5" == some (some 0, 3)
#guard numbersOf "[\"12345\"]" == some (none, 0)
#guard numbersOf "{}" == some (none, 0)

/-! ## Random texts, against Lean's reader -/

/-- The next number of a xorshift sequence. -/
def nextRandom (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- Pieces of JSON texts. -/
def pieces : Array String := #["{", "}", "[", "]", ",", ":", " ", "\"", "\"a\"", "\"b\"",
  "\"\\u0061\"", "\\", "\\u", "d800", "dc00", "\\ud800", "\\udc00", "\\ufffd", "\\\\", "0", "1",
  "-", ".", "e", "E", "+", "true", "null", "\t", "\n", "\r", "é", "x", "\"\\ud83d\\ude00\"",
  "\"😀\"", "\"\\ufffd\"", "\"\\ud800\"", "\"\\udc00\""]

/-- A text of `n` random pieces, and the sequence's next state. -/
def randomText (x : UInt64) (n : Nat) : String × UInt64 := Id.run do
  let mut s := ""
  let mut x := x
  for _ in [0:n] do
    x := nextRandom x
    s := s ++ pieces[(x % pieces.size.toUInt64).toNat]!
  return (s, x)

/-- Of `count` random texts of 1 to 12 pieces: how many the scan and Lean's reader treat alike
(the scan accepts the text or finds a key twice in it exactly when the reader accepts it), how many
the scan accepts, and how many it refuses for a key given twice. -/
def randomTexts (count : Nat) : Nat × Nat × Nat := Id.run do
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  let mut alike := 0
  let mut accepted := 0
  let mut twice := 0
  for i in [0:count] do
    let (t, x') := randomText x (1 + i % 12)
    x := x'
    let sc := scan t.toUTF8 64
    let ours := sc matches .ok _ || sc matches .error (.duplicateKey ..)
    if ours == (Lean.Json.parse t matches .ok _) then alike := alike + 1
    if sc matches .ok _ then accepted := accepted + 1
    if sc matches .error (.duplicateKey ..) then twice := twice + 1
  return (alike, accepted, twice)

#guard randomTexts 40000 == (40000, 1338, 0)

/-- Keys, as they are written between the quotes, that decode alike or almost alike. -/
def randomKeys : Array String := #["a", "\\u0061", "b", "\\ud800", "\\udc00", "\\ufffd", "\uFFFD",
  "\\ud83d\\ude00", "😀", "\\uD83D\\uDE00", "\\ud83d", "\\ude00", "\\ud83dx", "\\\\ud800",
  "\\u005cud800", "\\ud800\\u005cudc00", "\\ufffd\\\\udc00", "\\ud800\\ud800", "\\ufffd\\ufffd",
  "\\ud800\\ufffd", "\\u00e9", "é", "e\\u0301", "\\/", "/", "\\u0000", "\\b", "\\u0008",
  "\\udbff\\udfff", top, "\\ud800\\udbff\\udfff", "\\ufffd" ++ top]
where
  /-- The last code point, U+10FFFF. -/
  top : String := String.singleton (Char.ofNat 0x10FFFF)

/-- A random JSON value of objects and arrays inside at most `depth` others, the number of object
members that it writes, and the sequence's next state. -/
def randomValue (x : UInt64) : Nat → String × Nat × UInt64
  | 0 => ("1", 0, nextRandom x)
  | depth + 1 => Id.run do
    let x := nextRandom x
    let kind := (x % 4).toNat
    if kind == 0 then return ("1", 0, x)
    let n := (nextRandom x % (if kind == 1 then 3 else 4)).toNat
    let mut x := nextRandom x
    let mut parts : Array String := #[]
    let mut members := 0
    for _ in [0:n] do
      x := nextRandom x
      let key := randomKeys[(x % randomKeys.size.toUInt64).toNat]!
      let (v, m, x') := randomValue x depth
      x := x'
      members := members + m
      if kind == 1 then parts := parts.push v
      else
        parts := parts.push ("\"" ++ key ++ "\":" ++ v)
        members := members + 1
    if kind == 1 then return ("[" ++ ",".intercalate parts.toList ++ "]", members, x)
    return ("{" ++ ",".intercalate parts.toList ++ "}", members, x)

/-- The number of object members that Lean's reader keeps in `j`, looking at most `depth` levels
deep. -/
def keptMembers : Nat → Lean.Json → Nat
  | 0, _ => 0
  | depth + 1, .obj kvs => kvs.foldl (fun acc _ v => acc + 1 + keptMembers depth v) 0
  | depth + 1, .arr a => a.foldl (fun acc v => acc + keptMembers depth v) 0
  | _, _ => 0

/-- Of `count` random JSON values: how many the scan and Lean's reader treat alike (the reader
accepts the value; the scan finds a key twice exactly when the reader keeps fewer members than the
text writes, and accepts it otherwise), and how many have a key twice. -/
def randomValues (count : Nat) : Nat × Nat := Id.run do
  let mut x : UInt64 := 0x243F6A8885A308D3
  let mut alike := 0
  let mut twice := 0
  for _ in [0:count] do
    let (t, members, x') := randomValue x 4
    x := x'
    if let .ok j := Lean.Json.parse t then
      let merged := keptMembers 6 j < members
      let sc := scan t.toUTF8 64
      if (merged && sc matches .error (.duplicateKey ..)) || (!merged && sc matches .ok _) then
        alike := alike + 1
      if merged then twice := twice + 1
  return (alike, twice)

#guard randomValues 10000 == (10000, 1312)

/-! ## Scale -/

/-- An object with one string member of `n` bytes. -/
def longString (n : Nat) : ByteArray :=
  ("{\"source\": \"" ++ String.ofList (List.replicate n 'x') ++ "\"}").toUTF8

/-- An object with `n` keys. -/
def manyKeys (n : Nat) : ByteArray :=
  ("{" ++ ",".intercalate ((List.range n).map fun i => s!"\"k{i}\":{i}") ++ "}").toUTF8

/-- `n` arrays, each inside the one before. -/
def deep (n : Nat) : ByteArray :=
  (String.ofList (List.replicate n '[') ++ String.ofList (List.replicate n ']')).toUTF8

#guard_msgs in
#eval scalesLinearly "the scan of a long string" 50000 (fourfold longString) fun b => (scan b 64).toOption.isSome

#guard_msgs in
#eval scalesLinearly "the scan of many keys" 5000 (fourfold manyKeys) fun b => (scan b 64).toOption.isSome

#guard_msgs in
#eval scalesLinearly "the scan of deep nesting" 20000 (fourfold deep) fun b => (scan b b.size).toOption.isSome

/-- An object with one key of `n` bytes, which the scan decodes byte by byte. -/
def longKey (n : Nat) : ByteArray :=
  ("{\"" ++ String.ofList (List.replicate n 'x') ++ "\": 1}").toUTF8

#guard_msgs in
#eval scalesLinearly "the scan of a long key" 50000 (fourfold longKey) fun b => (scan b 64).toOption.isSome

end Strata.Dyn.Util.JsonScanTest
