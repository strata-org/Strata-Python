/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Verifier
public import Std.Data.HashMap
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# A program's obligations against an inventory of its sites

An inventory says, by label, what the verifier must conclude of a program's obligations, one
line each: a bare label must be refuted or unknown, `+label` must be proved, `=STATUS label` must
have exactly that status (`pass`, `refuted`, `unknown` or `incomplete`), and every obligation it
does not list must be proved.  No entry admits an error of the encoding or the solver, and only
`=incomplete` a timeout: an error or a timeout is a run that did not finish.

An entry speaks of the verifier's results with its label, as the verifier reports them: it
groups a program's obligations into results, and labels a result as it chooses (the checks of
the loop cut are labelled uniquely only within their procedure, and a result does not say which
procedure it is of).  So a label listed `k` times (with one expectation) must have exactly `k`
results, whatever the program's assertions under that label; an entry without its results is a
difference, and `#obligations N` counts results.

The headers say how to run the verifier and what to expect of the run as a whole: `#route R`,
`#timeout N` (seconds per obligation) and `#obligations N`, the number of results the run
has, without which a run that lost a result nobody lists would still match.  A
line that is `#` alone or `#` and a blank is a comment, and so is a blank line; a label may
start with `#`.  A run with no result never matches.
-/

namespace Strata.Dyn.Lower.Sites

public section

/-- What the verifier concluded of an obligation: proved (✅), refuted (❌), unknown (❓, the
solver answered unknown), incomplete (the solver ran out of time), or an error: of the encoding,
of the solver on either check, a crash, or a mode this comparison does not read. -/
inductive Status where
  | pass | refuted | unknown | incomplete | error
  deriving BEq, Repr, Inhabited

namespace Status

/-- The statuses an entry `=STATUS` may name: every one but `error`. -/
def expectable : List Status := [.pass, .refuted, .unknown, .incomplete]

def name : Status → String
  | .pass => "pass"
  | .refuted => "refuted"
  | .unknown => "unknown"
  | .incomplete => "incomplete"
  | .error => "error"

def ofName? (s : String) : Option Status := expectable.find? (·.name == s)

/-- The status of `r` as Core's deductive mode reads it: an assertion-like property by its
validity check, a cover by its satisfiability check. -/
def of (r : _root_.Core.VCResult) : Status :=
  match r.outcome with
  | .error (.solverTimeout _) => .incomplete
  | .error _ => .error
  | .ok o =>
    if o.hasSMTError || !r.checkMode.isDeductive then .error
    else if r.obligation.property.passWhenUnreachable then
      match o.validityProperty with
      | .unsat => .pass
      | .sat _ => .refuted
      | _ => .unknown
    else
      match o.satisfiabilityProperty with
      | .sat _ => .pass
      | .unsat => .refuted
      | _ => .unknown

end Status

/-- What an inventory expects of each result with a label it lists. -/
inductive Expect where
  /-- Refuted or unknown. -/
  | notProved
  /-- Exactly this status. -/
  | is (s : Status)
  deriving BEq, Repr

namespace Expect

def admits : Expect → Status → Bool
  | .notProved, s => s == .refuted || s == .unknown
  | .is s, s' => s == s'

def text : Expect → String
  | .notProved => "refuted or unknown"
  | .is s => s.name

end Expect

/-- An inventory: its headers, and its entries in its order, a label once per result.  Made only
by `Inventory.make` (or the parser, which goes through it), so that no entry expects an error and
no label has two expectations. -/
structure Inventory where
  private mk ::
  route : Option String := none
  timeout : Option Nat := none
  obligations : Option Nat := none
  entries : Array (String × Expect) := #[]
  deriving BEq, Repr

namespace Inventory

/-- The inventory with no header and no entry: every result must be proved. -/
def empty : Inventory := {}

/-- **The inventory of these headers and entries, or why there is none**: an entry that expects an
error, which no run that finished has, or a label listed with two expectations.  Each label's
expectation is looked up once. -/
def make (route : Option String) (timeout obligations : Option Nat)
    (entries : Array (String × Expect)) : Except String Inventory := do
  discard <| entries.foldlM (init := ({} : Std.HashMap String Expect)) fun seen (label, expect) => do
    if expect == .is .error then
      throw s!"{label}: an error is a run that did not finish, which no entry expects"
    if seen[label]?.any (· != expect) then throw s!"{label}: listed with two expectations"
    return seen.insert label expect
  return { route, timeout, obligations, entries }

/-- The value of the header on `line`, its one word `values` read by `read?`, unless it is set
already. -/
private def header {α : Type} (line : String) (current : Option α) (values : List String)
    (read? : String → Option α) : Except String (Option α) := do
  if current.isSome then throw s!"`{line}`: given twice"
  match values with
  | [value] => match read? value with
    | some v => return some v
    | none => throw s!"`{line}`: not a value of this header"
  | _ => throw s!"`{line}`: this header takes one value"

/-- The entry `line` writes, `line` without blanks at its ends.  A label keeps its inner blanks:
a call-elimination label holds its clause's message. -/
private def entry (line : String) : Except String (String × Expect) := do
  let (label, expect) ← match line.front with
    | '+' => pure ((line.drop 1).trimAscii.toString, Expect.is .pass)
    | '=' =>
      let rest := (line.drop 1).toString
      let status := (rest.takeWhile fun (c : Char) => !c.isWhitespace).toString
      let label := (rest.drop status.length).trimAscii.toString
      if label.isEmpty then throw s!"`{line}`: =STATUS takes a label"
      match Status.ofName? status with
      | some s => pure (label, Expect.is s)
      | none => throw s!"`{line}`: {status} is not one of \
          {", ".intercalate (Status.expectable.map (·.name))}"
    | _ => pure (line, Expect.notProved)
  if label.isEmpty then throw s!"`{line}`: no label"
  return (label, expect)

/-- The inventory `text` writes (`make`), or its first malformed line: a header given twice or
without one value, or an entry with no label or an unknown status; or what `make` refuses, a
label listed with two expectations.  Each line is read without the blanks at its ends, a carriage
return included, and a header's words may be separated by any blanks. -/
def parse (text : String) : Except String Inventory := do
  let inv ← (text.splitOn "\n").foldlM (init := empty) fun inv raw => do
    let line := raw.trimAscii.toString
    match (line.splitToList Char.isWhitespace).filter (· ≠ "") with
    | "#route" :: v => return { inv with route := ← header line inv.route v some }
    | "#timeout" :: v => return { inv with timeout := ← header line inv.timeout v String.toNat? }
    | "#obligations" :: v =>
      return { inv with obligations := ← header line inv.obligations v String.toNat? }
    | _ =>
      -- A comment's `#` is followed by a blank or nothing, so a label that starts with `#`, of a
      -- procedure whose name is a number, is an entry.
      if line.isEmpty || line == "#" || line.startsWith "# " || line.startsWith "#\t" then
        return inv
      return { inv with entries := inv.entries.push (← entry line) }
  make inv.route inv.timeout inv.obligations inv.entries

end Inventory

/-- How the results with one label compare with the inventory: what it expects of each, how many
it expects (none for a label it does not list, whose results must all pass) and their statuses. -/
structure Line where
  label : String
  expect : Expect
  count : Option Nat
  got : Array Status

namespace Line

def ok (l : Line) : Bool := l.count.all (· == l.got.size) && l.got.all l.expect.admits

def text (l : Line) : String :=
  let got := if l.got.isEmpty then "missing" else ", ".intercalate (l.got.toList.map (·.name))
  let times := match l.count with
    | some 1 => ""
    | some k => s!"{k} × "
    | none => "unlisted, "
  s!"SITE {l.label}: {got} (expected {times}{l.expect.text}) {if l.ok then "ok" else "DIFF"}"

end Line

/-- The listed labels in the inventory's order, then each label it does not list that has a
result not proved, in the results' order.  The results' statuses and the entries' counts
are grouped by label once, in one pass each. -/
def compare (inv : Inventory) (results : Array (String × Status)) : Array Line :=
  let got : Std.HashMap String (Array Status) := results.foldl (init := {}) fun m (l, s) =>
    m.insert l ((m.getD l #[]).push s)
  let counts : Std.HashMap String Nat := inv.entries.foldl (init := {}) fun m (l, _) =>
    m.insert l (m.getD l 0 + 1)
  let line (label : String) (expect : Expect) (count : Option Nat) : Line :=
    { label, expect, count, got := got.getD label #[] }
  let firsts {β : Type} (xs : Array (String × β)) (keep : String → β → Bool) :
      Array (String × β) :=
    (xs.foldl (init := ((#[] : Array (String × β)), ({} : Std.HashSet String)))
      fun (acc, seen) (l, b) =>
        if seen.contains l || !keep l b then (acc, seen) else (acc.push (l, b), seen.insert l)).1
  let listed := firsts inv.entries fun _ _ => true
  let unlisted := firsts results fun l s => s != .pass && !counts.contains l
  listed.map (fun (l, e) => line l e (some (counts.getD l 0))) ++
    unlisted.map fun (l, _) => line l (.is .pass) none

/-- What a comparison of a run's results with an inventory concludes: the results by
status, the count the inventory pins, and the lines that differ. -/
structure Verdict where
  byStatus : List (Status × Nat)
  pinned : Option Nat
  differing : Array Line

namespace Verdict

/-- The number of obligations. -/
def total (v : Verdict) : Nat := v.byStatus.foldl (· + ·.2) 0

/-- Whether the number of obligations is the one the inventory pins, if it pins one. -/
def countOk (v : Verdict) : Bool := v.pinned.all (· == v.total)

/-- Whether the run matches: it has results, as many as pinned, and no line differs. -/
def ok (v : Verdict) : Bool := v.total > 0 && v.countOk && v.differing.isEmpty

/-- The closing line: the obligations by status against the count pinned, then `OK`, `DIFF`
and what differs, or that there is no result. -/
def text (v : Verdict) : String :=
  let tally := ", ".intercalate (v.byStatus.map fun (s, n) => s!"{s.name} {n}")
  let pinned := match v.pinned with
    | some n => s!"of {n} pinned"
    | none => "(count not pinned)"
  let head := s!"SITES {v.total} obligations {pinned}: {tally}"
  if v.total == 0 then s!"{head}: no result"
  else if v.ok then s!"{head}: OK"
  else
    let parts := (if v.countOk then [] else ["count"]) ++
      (if v.differing.isEmpty then [] else [s!"{v.differing.size} site difference(s)"])
    s!"{head}: DIFF {", ".intercalate parts}"

end Verdict

/-- The verdict on `results`, compared by `lines` under `inv`. -/
def verdict (inv : Inventory) (results : Array (String × Status)) (lines : Array Line) :
    Verdict :=
  { byStatus := (Status.expectable ++ [Status.error]).map fun s =>
      (s, (results.filter (·.2 == s)).size)
    pinned := inv.obligations, differing := lines.filter (!·.ok) }

end

end Strata.Dyn.Lower.Sites
