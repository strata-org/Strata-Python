/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# A raw scan of a JSON text

`scan` reads a JSON text (RFC 8259) byte by byte, before a JSON reader turns it into a value, and
finds what the value no longer shows, or what the reader shouldn't be given:
- a key that one object gives twice, at any depth. Lean's JSON reader (`Lean.Json.parse`) keeps the
  last value of such a key, so a reader of the value can't see the first one. Keys are compared
  after their escapes are decoded, as Lean's reader decodes them, so `"a"` and `"\u0061"` clash.
  The same key in two different objects is fine;
- more than `maxDepth` objects and arrays open at once, the outermost included. Lean's reader
  recurses on the native stack, so a deep enough text stops the process;
- the `\u` escapes of lone surrogates: values from D800 to DFFF that aren't a high surrogate (D800 to
  DBFF) right before a low one (DC00 to DFFF). They encode no character, and Lean's reader replaces
  each with U+FFFD. In `"\\ud800"` the backslash is escaped, so it holds no escape of a surrogate.
  The scan gives the first one, and the members of a top-level object whose values hold one;
- the first number with a fraction or an exponent, and the length of the longest number. Lean's
  reader turns a number's digits into a natural number one digit at a time, in time quadratic in
  their count, so a caller can refuse long numbers first.

A text that isn't one JSON value is refused, at the byte where the scan finds that out. The scan
accepts what RFC 8259's grammar accepts, as Lean's reader does: whitespace is space, tab, line feed
and carriage return; a string holds no byte below 0x20; a number has no leading zero, no lone sign,
and digits after its point and its exponent.

The scan reads each byte once and keeps one hash set of keys per object that it is inside, so its
time is linear in the text's length. It keeps its stack of open objects and arrays as data, so a
deeply nested text doesn't grow the call stack. It reads the text as bytes: a caller checks that the
text is UTF-8 first, and the decoded keys are then UTF-8 too.
-/

namespace Strata.Dyn.Util.JsonScan

@[expose] public section

/-- Why a text is refused. -/
inductive Problem where
  /-- The text isn't one JSON value; the scan finds that out at byte `pos`. -/
  | malformed (pos : Nat)
  /-- An object gives the key `key` (decoded) a second time, in the string that starts at byte
  `pos`. -/
  | duplicateKey (pos : Nat) (key : String)
  /-- An object or an array opens at byte `pos` inside `maxDepth` others. -/
  | tooDeep (pos : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What the scan of a JSON text finds. -/
structure Scan where
  /-- The byte offset of the first `\u` escape of a lone surrogate, if the text has one: the offset
  of its backslash. -/
  loneSurrogate : Option Nat := none
  /-- The keys (decoded) of the members of the top-level object whose values hold an escape of a
  lone surrogate, in order; empty when the text isn't an object. -/
  loneMembers : Array String := #[]
  /-- The byte offset of the first number with a fraction or an exponent, if the text has one. -/
  nonInteger : Option Nat := none
  /-- The length in bytes of the longest number, or 0 if the text has none. -/
  longestNumber : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- An object or an array that the scan is inside. -/
inductive Frame where
  | arr
  /-- An object, with the decoded keys that it has given so far. -/
  | obj (keys : Std.HashSet ByteArray)
  deriving Inhabited

/-- The part of a number that the scan is in. -/
inductive Num where
  /-- After the minus sign. -/
  | minus
  /-- After an integer part that is a single 0. -/
  | zero
  /-- In the digits of an integer part that doesn't start with 0. -/
  | int
  /-- After the decimal point. -/
  | point
  /-- In the digits after the decimal point. -/
  | frac
  /-- After the `e` or `E`. -/
  | exp
  /-- After the exponent's sign. -/
  | expSign
  /-- In the exponent's digits. -/
  | expDigits
  deriving DecidableEq, Repr, Inhabited

/-- Whether a number may end in part `n`. -/
def Num.complete : Num → Bool
  | .zero | .int | .frac | .expDigits => true
  | _ => false

/-- A string that the scan is in: for a key, the byte offset of its opening quote and its decoded
bytes so far; and a high surrogate escape that has just ended, with its value and its offset, if
the next escape may still pair with it. -/
structure Str where
  key : Option (Nat × ByteArray)
  high : Option (Nat × Nat)
  deriving Inhabited

/-- What the scan expects at the next byte. -/
inductive Mode where
  /-- A value; `close` when a `]` may come instead, right after `[`. -/
  | value (close : Bool)
  /-- A key; `close` when a `}` may come instead, right after `{`. -/
  | key (close : Bool)
  /-- The colon after a key. -/
  | colon
  /-- What follows a value: a comma, a closing bracket or brace, or the end of the text. -/
  | after
  /-- Inside a string. -/
  | str (s : Str)
  /-- After a backslash inside a string. -/
  | esc (s : Str)
  /-- Inside the `\u` escape whose backslash is at byte `start`, after `n` hex digits of value `v`. -/
  | hex (s : Str) (start n v : Nat)
  /-- Inside `true`, `false` or `null`: the next byte, and the bytes after it. -/
  | lit (next : UInt8) (rest : List UInt8)
  /-- Inside the number that starts at byte `start`. -/
  | num (n : Num) (start : Nat)
  deriving Inhabited

/-- The state of the scan. -/
structure State where
  /-- What the scan expects. -/
  mode : Mode
  /-- The objects and arrays that the scan is inside, innermost first. -/
  stack : List Frame
  /-- The length of `stack`. -/
  depth : Nat
  /-- The key of the top-level object's member whose value the scan is in. -/
  top : Option ByteArray
  /-- Whether `loneMembers` ends with `top` already. -/
  topNoted : Bool
  /-- The fields of `Scan`, so far. -/
  lone : Option Nat
  loneMembers : Array ByteArray
  nonInteger : Option Nat
  longestNumber : Nat

/-- The state before the first byte. -/
def State.initial : State where
  mode := .value false
  stack := []
  depth := 0
  top := none
  topNoted := false
  lone := none
  loneMembers := #[]
  nonInteger := none
  longestNumber := 0

/-- The state `st` without its mode, which the caller holds and is about to change. -/
def State.released (st : State) : State := { st with mode := .after }

/-- Whether `b` is JSON whitespace. -/
@[inline] def isWs (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- Whether `b` is an ASCII digit. -/
@[inline] def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- The value of the hex digit `b`, if it is one. -/
def hexValue (b : UInt8) : Option Nat :=
  if isDigit b then some (b - 0x30).toNat
  else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x61 + 10).toNat
  else if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x41 + 10).toNat
  else none

/-- `out` followed by the UTF-8 encoding of the code point `c`, for `c ≤ 0x10FFFF`. -/
def pushUtf8 (out : ByteArray) (c : Nat) : ByteArray :=
  if c < 0x80 then out.push c.toUInt8
  else if c < 0x800 then (out.push (0xC0 + c / 64).toUInt8).push (0x80 + c % 64).toUInt8
  else if c < 0x10000 then
    ((out.push (0xE0 + c / 4096).toUInt8).push (0x80 + c / 64 % 64).toUInt8).push (0x80 + c % 64).toUInt8
  else
    (((out.push (0xF0 + c / 262144).toUInt8).push (0x80 + c / 4096 % 64).toUInt8).push
      (0x80 + c / 64 % 64).toUInt8).push (0x80 + c % 64).toUInt8

/-- The replacement character U+FFFD, which Lean's reader gives for a lone surrogate. -/
def replacement : Nat := 0xFFFD

/-- The string `s` with the code point `c` added to its key's decoded bytes, if it is a key. -/
def Str.add (s : Str) (c : Nat) : Str :=
  { s with key := s.key.map fun (p, k) => (p, pushUtf8 k c) }

/-- The state after a lone surrogate escape whose backslash is at byte `at'`: the first one, and
the member of the top-level object whose value holds it. -/
def State.noteLone (st : State) (at' : Nat) : State :=
  let st := { st with lone := st.lone <|> some at' }
  match st.top with
  | some k =>
    if st.topNoted then st
    else
      -- The state lets go of the members first, so that `push` changes them in place.
      let members := st.loneMembers
      let st := { st with loneMembers := #[] }
      { st with loneMembers := members.push k, topNoted := true }
  | none => st

/-- The string `s` and the state `st`, after a high surrogate that was waiting for a low one gets
none: it is lone, and decodes to U+FFFD. -/
def Str.dropHigh (s : Str) (st : State) : Str × State :=
  match s.high with
  | some (_, at') => ({ s.add replacement with high := none }, st.noteLone at')
  | none => (s, st)

/-- The next state after the byte `b` at offset `pos`, when the scan expects what follows a value. -/
def afterByte (st : State) (b : UInt8) (pos : Nat) : Except Problem State :=
  if isWs b then .ok st
  else if b == 0x2C then -- ,
    match st.stack with
    | .arr :: _ => .ok { st with mode := .value false }
    | .obj _ :: _ => .ok { st with mode := .key false }
    | [] => .error (.malformed pos)
  else if b == 0x5D then -- ]
    match st.stack with
    | .arr :: rest => .ok { st with mode := .after, stack := rest, depth := st.depth - 1 }
    | _ => .error (.malformed pos)
  else if b == 0x7D then -- }
    match st.stack with
    | .obj _ :: rest => .ok { st with mode := .after, stack := rest, depth := st.depth - 1 }
    | _ => .error (.malformed pos)
  else .error (.malformed pos)

/-- The next state after the byte `b` at offset `pos`, when the scan expects a value, and at most
`maxDepth` objects and arrays may be open at once, the outermost included. -/
def valueByte (maxDepth : Nat) (st : State) (b : UInt8) (pos : Nat) : Except Problem State :=
  if isWs b then .ok st
  else if b == 0x7B || b == 0x5B then -- { [
    if st.depth ≥ maxDepth then .error (.tooDeep pos)
    else if b == 0x7B then
      .ok { st with mode := .key true, stack := .obj {} :: st.stack, depth := st.depth + 1 }
    else .ok { st with mode := .value true, stack := .arr :: st.stack, depth := st.depth + 1 }
  else if b == 0x22 then .ok { st with mode := .str ⟨none, none⟩ } -- "
  else if b == 0x74 then .ok { st with mode := .lit 0x72 [0x75, 0x65] } -- true
  else if b == 0x66 then .ok { st with mode := .lit 0x61 [0x6C, 0x73, 0x65] } -- false
  else if b == 0x6E then .ok { st with mode := .lit 0x75 [0x6C, 0x6C] } -- null
  else if b == 0x2D then .ok { st with mode := .num .minus pos } -- -
  else if b == 0x30 then .ok { st with mode := .num .zero pos }
  else if isDigit b then .ok { st with mode := .num .int pos }
  else .error (.malformed pos)

/-- The next state after the closing quote of the string `s`: for a key, its object gets the key,
unless the object has it already. -/
def endString (st : State) (s : Str) : Except Problem State :=
  let (s, st) := s.dropHigh st
  match s.key with
  | none => .ok { st with mode := .after }
  | some (start, k) =>
    -- The state lets go of its stack first, so that `insert` changes the object's keys in place.
    let stack := st.stack
    let st := { st with stack := [] }
    match stack with
    | .obj keys :: rest =>
      if keys.contains k then .error (.duplicateKey start ((String.fromUTF8? k).getD ""))
      else
        .ok { st with mode := .colon, stack := .obj (keys.insert k) :: rest,
                      top := if st.depth == 1 then some k else st.top }
    -- Keys start only inside objects.
    | _ => .error (.malformed start)

/-- The next state after a `\u` escape of value `v`, whose backslash is at offset `start`, in the
string `s`. -/
def endEscape (st : State) (s : Str) (start v : Nat) : State :=
  -- A low surrogate right after a high one: the pair is one character.
  if let some (h, _) := s.high then
    if 0xDC00 ≤ v && v < 0xE000 then
      { st with mode := .str { s.add (0x10000 + (h - 0xD800) * 1024 + (v - 0xDC00)) with high := none } }
    else go (s.dropHigh st)
  else go (s, st)
where
  /-- The next state for `v` alone, after any waiting high surrogate is dropped. -/
  go : Str × State → State
  | (s, st) =>
    if 0xD800 ≤ v && v < 0xDC00 then { st with mode := .str { s with high := some (v, start) } }
    else if 0xDC00 ≤ v && v < 0xE000 then { st.noteLone start with mode := .str (s.add replacement) }
    else { st with mode := .str (s.add v) }

/-- The code point that the one-character escape `\b` stands for, if `b` is one. -/
def simpleEscape (b : UInt8) : Option Nat :=
  if b == 0x22 || b == 0x5C || b == 0x2F then some b.toNat -- " \ /
  else if b == 0x62 then some 0x08 -- b
  else if b == 0x66 then some 0x0C -- f
  else if b == 0x6E then some 0x0A -- n
  else if b == 0x72 then some 0x0D -- r
  else if b == 0x74 then some 0x09 -- t
  else none

/-- The state after the number that starts at byte `start` ends at byte `stop`. -/
def State.endNumber (st : State) (start stop : Nat) : State :=
  { st with longestNumber := max st.longestNumber (stop - start) }

/-- The next state after the byte `b` at offset `pos`, when at most `maxDepth` objects and arrays may
be open at once, the outermost included. -/
def step (maxDepth : Nat) (st : State) (b : UInt8) (pos : Nat) : Except Problem State :=
  match st.mode with
  | .value close =>
    if close && b == 0x5D then afterByte st b pos else valueByte maxDepth st b pos
  | .key close =>
    if isWs b then .ok st
    else if close && b == 0x7D then afterByte st b pos
    else if b == 0x22 then
      let st := { st with mode := .str ⟨some (pos, .empty), none⟩ }
      -- A key of the top-level object starts a new member.
      .ok (if st.depth == 1 then { st with top := none, topNoted := false } else st)
    else .error (.malformed pos)
  | .colon =>
    if isWs b then .ok st
    else if b == 0x3A then .ok { st with mode := .value false }
    else .error (.malformed pos)
  | .after => afterByte st b pos
  -- Where the string `s` changes, the state lets go of its mode first (`released`), so that the
  -- key's bytes change in place.
  | .str s =>
    if b == 0x22 then endString st.released s
    else if b == 0x5C then .ok { st with mode := .esc s }
    else if b < 0x20 then .error (.malformed pos)
    else match s with
      -- A byte of a value's string, with no high surrogate waiting: nothing changes.
      | ⟨none, none⟩ => .ok st
      | _ =>
        let (s, st) := s.dropHigh st.released
        .ok { st with mode := .str { s with key := s.key.map fun (p, k) => (p, k.push b) } }
  | .esc s =>
    if b == 0x75 then .ok { st with mode := .hex s (pos - 1) 0 0 } -- u
    else match simpleEscape b with
      | some c =>
        let (s, st) := s.dropHigh st.released
        .ok { st with mode := .str (s.add c) }
      | none => .error (.malformed pos)
  | .hex s start n v =>
    match hexValue b with
    | some d =>
      if n + 1 < 4 then .ok { st with mode := .hex s start (n + 1) (16 * v + d) }
      else .ok (endEscape st.released s start (16 * v + d))
    | none => .error (.malformed pos)
  | .lit c rest =>
    if b != c then .error (.malformed pos)
    else match rest with
      | [] => .ok { st with mode := .after }
      | c :: rest => .ok { st with mode := .lit c rest }
  | .num n start =>
    let next (m : Num) : Except Problem State := .ok (if m == n then st else { st with mode := .num m start })
    -- A fraction or an exponent starts.
    let nonInt (m : Num) : Except Problem State :=
      .ok { st with mode := .num m start, nonInteger := st.nonInteger <|> some start }
    -- A byte that can't go on a complete number ends it, and follows it as a value's next byte.
    let ends : Except Problem State := afterByte { st.endNumber start pos with mode := .after } b pos
    match n with
    | .minus => if b == 0x30 then next .zero else if isDigit b then next .int else .error (.malformed pos)
    | .zero | .int | .frac =>
      if isDigit b && n != .zero then next n
      else if b == 0x2E && n != .frac then nonInt .point -- .
      else if b == 0x65 || b == 0x45 then nonInt .exp -- e E
      else ends
    | .point => if isDigit b then next .frac else .error (.malformed pos)
    | .exp =>
      if b == 0x2B || b == 0x2D then next .expSign else if isDigit b then next .expDigits
      else .error (.malformed pos)
    | .expSign => if isDigit b then next .expDigits else .error (.malformed pos)
    | .expDigits => if isDigit b then next .expDigits else ends

/-- The scan of `bytes` from offset `pos` on, in state `st`. -/
def run (maxDepth : Nat) (bytes : ByteArray) (pos : Nat) (st : State) : Except Problem State :=
  if h : pos < bytes.size then
    match step maxDepth st bytes[pos] pos with
    | .ok st => run maxDepth bytes (pos + 1) st
    | .error e => .error e
  else .ok st
termination_by bytes.size - pos

/-- The scan of the JSON text `bytes`, in which at most `maxDepth` objects and arrays may be open at
once, the outermost included: refused if it isn't one JSON value, if an object gives a key twice,
or if it nests deeper; otherwise what it finds. -/
def scan (bytes : ByteArray) (maxDepth : Nat) : Except Problem Scan := do
  let st ← run maxDepth bytes 0 State.initial
  let st ← match st.mode with
    | .after => pure st
    | .num n start => if n.complete then pure (st.endNumber start bytes.size) else throw (.malformed bytes.size)
    | _ => throw (.malformed bytes.size)
  unless st.stack.isEmpty do throw (.malformed bytes.size)
  return { loneSurrogate := st.lone, loneMembers := st.loneMembers.map fun k => (String.fromUTF8? k).getD "",
           nonInteger := st.nonInteger, longestNumber := st.longestNumber }

end

end Strata.Dyn.Util.JsonScan
