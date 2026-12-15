/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert
public import StrataDyn.Lower.Premises

set_option autoImplicit false

/-!
# The statements table, against the program it describes

A conversion returns a Core program with the table of its statements (`Converted.statements`),
from which what the program trusts is read.  `Audit.check` checks the table against the program:
each row has a role the conversion gives a row of its place, each command's the kind or the
justification its label is written for, and, for the statements the program labels itself, each
command (an assertion, an assumption, a marker, which must assume `true`, or a cover),
precondition and postcondition (checked or free) of each procedure occurs as often in the table
as in the program, by kind and label.  An assumption labelled with Core's
marker prefix is classified by the prefix first: the prefix reserves the label for a marker, so
one that assumes anything but `true` is refused whatever the table says of it.  A disagreement
is a value of its own
(`Audit.Mismatch`), not a reason of the conversion's: the chain's end checks the pair it returns
(`Pipeline.toCore`), and a bare conversion (`Lower.toCore`) is not checked.

The table's other rows, which the program does not label (an invariant is an expression of its
head's metadata, a domain or a definition a function's, a path condition is within another
statement), are checked only for their place and role, and the origin of each row is not
checked.

`Audit.checkCatalog` checks the catalog of the program's loop invariants (`Converted.invariants`),
which a consumer reads by procedure, head and position (`Lower.attribution`), against the program
and the table: at each entry's position the program's head holds an invariant of the expression
the head asserts under the entry's label, the entry has its row, of its supplier, and each
invariant of a head has one entry.  Entries are matched by label and expression, not by
occurrence, so two equal invariants of one head can be exchanged undetected.

`Audit.checkPremises` checks the table as `Audit.check` does, so that the table's word of each
command is its label's, and then that each assumption on the lowering's word is a gap's, after
its own check, or names a premise of the registry (`Lower.Premise`), which says what discharges
it: its label's value, read back by the segments of its name, is named after the premise's kind.
The tests run it on what the chain emits; the chain does not.
-/

namespace Strata.Dyn.Lower.Audit

public section

/-- What a statement the program labels itself is, as the program and the table both say it: an
assertion, an assumption, a marker (the assumption of `true` after a model's call, labelled with
Core's marker prefix) or a cover, each a command; a precondition, checked at each call or free;
a postcondition Core checks, or a free one it only assumes. -/
inductive Labelled where
  | assertion | assumption | marker | cover
  | precondition (free : Bool)
  | postcondition (free : Bool)
deriving BEq, Hashable, Repr

/-- The kind, as a word. -/
def Labelled.word : Labelled → String
  | .assertion => "assertion"
  | .assumption => "assumption"
  | .marker => "marker"
  | .cover => "cover"
  | .precondition free => if free then "free precondition" else "precondition"
  | .postcondition free => if free then "free postcondition" else "postcondition"

/-- How the statements table and the program it describes disagree: the table lists a
statement of a procedure, a kind and a label more often than the program has it (`missing`) or
less often (`extra`); it gives a row a role the conversion gives no row of its place (`role`: a
marker or an assumed precondition, a postcondition assumed as a downcast, a receipt as a
command), or a command a kind or a justification other than the one its label is written for
(`labelWord`); or the program assumes, under a label with Core's marker prefix, a
condition that is not `true` (`markerCondition`), which may cut the path where Core reads a
marker.  Of the catalog: an entry gives `label` as the invariant at `index` of `head` that the
program's head does not hold there under that label (`catalog`), or a second entry gives that
invariant (`catalogTwice`); an entry has no row placing its invariant as its supplier's
(`catalogRow`); or an invariant of a head has no entry (`uncatalogued`). -/
inductive Mismatch where
  | missing (procedure : String) (kind : Labelled) (label : String)
  | extra (procedure : String) (kind : Labelled) (label : String)
  | role (procedure : String) (place : Convert.Place) (label : String)
  | labelWord (procedure : String) (word : String) (label : String)
  | markerCondition (procedure : String) (label : String)
  | catalog (procedure head : String) (index : Nat) (label : String)
  | catalogTwice (procedure head : String) (index : Nat)
  | catalogRow (procedure label : String) (supplier : Core.Supplier)
  | uncatalogued (procedure head : String) (index : Nat)
deriving BEq, Repr

/-- `m` as a sentence. -/
def Mismatch.text : Mismatch → String
  | .missing p k l => s!"the statements table lists the {k.word} {l} of {p} more often than the program has it"
  | .extra p k l => s!"the program has the {k.word} {l} of {p} more often than the statements table lists it"
  | .role p c l => s!"the statements table gives the {c.word} {l} of {p} a role no {c.word} has"
  | .labelWord p w l => s!"the statements table gives the command {l} of {p} the word {w}, which its \
      label is not written for"
  | .markerCondition p l =>
    s!"the program's assumption {l} of {p} has Core's marker prefix but does not assume true"
  | .catalog p h k l =>
    s!"the catalog gives {l} as the invariant {k} at {h} of {p}, which the program's head does not hold there under that label"
  | .catalogTwice p h k => s!"the catalog gives the invariant {k} at {h} of {p} twice"
  | .catalogRow p l s =>
    s!"the catalog holds {l} of {p} as the {s.word}'s, which no row of the statements table places so"
  | .uncatalogued p h k => s!"the program's invariant {k} at {h} of {p} is not in the catalog"

instance : ToString Mismatch := ⟨Mismatch.text⟩

/-- Whether the conversion gives a row of the place `place` the role `role`: a command what it does,
never a receipt; a precondition an assertion of a property or of a fault, which the caller
checks (Dyn's well-formedness has no free one); a postcondition an assertion of a property, or,
free, the assumption of its specification; an invariant the assertion of its supplier's kind; a
definition no row, only path conditions within it; and a path condition, within anything but
another, a downcast taken as known or a guard's receipt. -/
private def admissible : Convert.Place → Convert.Role → Bool
  | .command, .command _ => true
  | .precondition, .asserts .property | .precondition, .asserts .fault => true
  | .postcondition, .asserts .property | .postcondition, .assumes .specification => true
  | .invariant supplier, .asserts kind => kind == supplier.kind
  | .pathCondition (.pathCondition _), _ => false
  | .pathCondition _, .assumes .downcast | .pathCondition _, .receipt .downcast => true
  | _, _ => false

/-- The word a command of the role `r` is labelled with after its procedure: its kind's or its
justification's (`Convert.CmdRole.label`).  None for a marker, labelled with Strata's prefix. -/
private def wordOf : Convert.CmdRole → Option String
  | .asserts kind => some kind.word
  | .assumes why => some why.word
  | .marks => none

/-- What the table row `st` says of a statement the program labels itself: a command its role's
kind, a clause checked or free.  None for a row the program does not label; the mismatch of a row
whose role the conversion gives no row of its place (`admissible`), or of a command whose label
is written for another kind or justification than its role's (`wordOf`), so that what the table
says a command rests on is what the program's label says. -/
private def kind {α : Type} (st : Convert.Statement α) : Except Mismatch (Option Labelled) := do
  unless admissible st.place st.role do throw (.role st.procedure st.place st.label)
  if let (.command, .command r) := (st.place, st.role) then
    if let some w := wordOf r then
      unless (Convert.withinProcedure st.label).any (·.startsWith w) do
        throw (.labelWord st.procedure w st.label)
  return match st.place, st.role with
    | .command, .asserts _ => some .assertion
    | .command, .assumes _ => some .assumption
    | .command, .marks => some .marker
    | .precondition, _ => some (.precondition false)
    | .postcondition, .asserts _ => some (.postcondition false)
    | .postcondition, _ => some (.postcondition true)
    | _, _ => none

/-- Whether `e` is the constant `true`. -/
private def isTrue (e : Core.Expression.Expr) : Bool :=
  match e with
  | .const _ (.boolConst true) => true
  | _ => false

/-- What the assumption of `e` labelled `l` in `procedure` is, by its label first: under Core's
marker prefix, which reserves the label for a marker, a marker if `e` is `true` and refused
otherwise; else an assumption. -/
private def assumed (procedure l : String) (e : Core.Expression.Expr) : Except Mismatch Labelled :=
  if l.startsWith Core.externalAssumePrefix then
    if isTrue e then pure .marker else throw (.markerCondition procedure l)
  else pure .assumption

/-- The statements `program` labels itself, each by procedure, kind and label: each command of
each procedure's body, an assumption classified by its label (`assumed`), and each clause, free
or checked; or the first assumption under a marker's label that is no marker. -/
private def labelled (program : Core.Program) : Except Mismatch (List (String × Labelled × String)) :=
  program.decls.flatMapM fun
    | .proc p _ => do
      let name := p.header.name.name
      let cmds ← (Core.bodyCmds p.body).filterMapM fun
        | .cmd (.assert l _ _) => pure (some (name, .assertion, l))
        | .cmd (.assume l e _) => return some (name, ← assumed name l e, l)
        | .cmd (.cover l _ _) => pure (some (name, .cover, l))
        | _ => pure none
      return cmds ++ p.spec.preconditions.map (fun (l, c) => (name, .precondition (c.attr == .Free), l)) ++
        p.spec.postconditions.map (fun (l, c) => (name, .postcondition (c.attr == .Free), l))
    | _ => pure []

/-- How many times each element of `xs` occurs. -/
private def counts (xs : List (String × Labelled × String)) : Std.HashMap (String × Labelled × String) Nat :=
  xs.foldl (fun m x => m.alter x fun n => some (n.getD 0 + 1)) {}

/-- Check the statements table `statements` against the program `program` it describes, for the
statements the program labels itself (`labelled`): no assumption under a marker's label is other
than a marker, each row has a role the conversion gives a row of its place, each command's the
kind or justification its label is written for, and each procedure, kind and label occurs as
often in the table as in the program.  The first disagreement, otherwise. -/
def check {α : Type} (program : Core.Program) (statements : Array (Convert.Statement α)) :
    Except Mismatch Unit := do
  let had := counts (← labelled program)
  let rows ← statements.toList.filterMapM fun st => return (← kind st).map (st.procedure, ·, st.label)
  let listed := counts rows
  for ((p, k, l), n) in listed.toList do
    if had.getD (p, k, l) 0 < n then throw (.missing p k l)
  for ((p, k, l), n) in had.toList do
    if listed.getD (p, k, l) 0 < n then throw (.extra p k l)

/-- The invariants of each loop head of `program`, in order of procedure, head and position, each
with the labels under which its head asserts it: the head's invariants, which Core's loop cut reads
(`loopInvariantValues`), and the head's assertions of the same expression, one of which the
conversion states of each. -/
private def headInvariants (program : Core.Program) :
    List ((String × String × Nat) × List String) :=
  program.decls.flatMap fun
    | .proc p _ => match p.body with
      | .cfg g _ => g.blocks.flatMap fun (head, b) =>
        let asserted := b.cmds.filterMap fun
          | .cmd (.assert l e _) => some (l, e)
          | _ => none
        b.md.loopInvariantValues.zipIdx.filterMap fun (v, k) => match v with
          | .expr e => some ((p.header.name.name, head, k), (asserted.filter (·.2 == e)).map (·.1))
          | _ => none
      | _ => []
    | _ => []

/-- Check the catalog `invariants` of the program `program`, with its statements table
`statements`: at each entry's procedure, head and position the program's head holds an invariant
of the expression the head asserts under the entry's label (`catalog`), and no other entry names
that position (`catalogTwice`); each has the row placing its invariant as its supplier's
(`catalogRow`); and each invariant of a head has an entry (`uncatalogued`).  So what a consumer
reads by position is an invariant the table and the program name, up to an exchange of two equal
invariants of one head, which matching by label and expression does not see.  The first
disagreement, otherwise. -/
def checkCatalog {α : Type} (program : Core.Program) (statements : Array (Convert.Statement α))
    (invariants : Array Convert.Invariant) : Except Mismatch Unit := do
  let heads := headInvariants program
  let held : Std.HashMap (String × String × Nat) (List String) := .ofList heads
  let placed : Std.HashMap (String × String) (Array Core.Supplier) :=
    statements.foldl (init := {}) fun m st => match st.place with
      | .invariant s => m.alter (st.procedure, st.label) fun ss => some ((ss.getD #[]).push s)
      | _ => m
  let mut seen : Std.HashSet (String × String × Nat) := {}
  for i in invariants do
    let key := (i.procedure, i.head, i.index)
    unless (held[key]?).any (·.contains i.label) do
      throw (.catalog i.procedure i.head i.index i.label)
    if seen.contains key then throw (.catalogTwice i.procedure i.head i.index)
    unless (placed[(i.procedure, i.label)]?).any (·.contains i.supplier) do
      throw (.catalogRow i.procedure i.label i.supplier)
    seen := seen.insert key
  for ((p, h, k), _) in heads do
    unless seen.contains (p, h, k) do throw (.uncatalogued p h k)

/-! ## The premises -/

/-- The segments of the text `s` of a name (`Name.escaped`), each its mark, `.` or `#`, with its
body, the escapes undone; none for a text that does not start with a mark or ends in an escape. -/
private def segments (s : String) : Option (Array (Char × String)) := do
  let step (acc : Option (Array (Char × String) × Bool)) (c : Char) := do
    let (segs, escaping) ← acc
    if !escaping && (c == '.' || c == '#') then return (segs.push (c, ""), false)
    if !escaping && c == '\'' then return (segs, true)
    let (mark, body) ← segs.back?
    return (segs.pop.push (mark, body.push c), false)
  let (segs, escaping) ← s.foldl step (some (#[], false))
  if escaping then none else some segs

/-- The name whose text (`Name.escaped`) is `s`, if one's is: read by segment, then checked to be
written back as `s`, so that a text that is no name's, as a number with a leading zero, reads as
none. -/
private def unescape? (s : String) : Option Name := do
  let n ← (← segments s).foldlM (init := Name.base) fun n (mark, body) =>
    if mark == '.' then some (.str n body) else body.toNat?.map (.num n ·)
  if n.escaped == s then some n else none

/-- The value of the lower-case hexadecimal digit `c` (`Convert.hexDigit`), if it is one. -/
private def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The characters `cs` with their percent escapes undone (`Convert.percentChars`), if each `%`
starts one. -/
private def unpercent? : List Char → Option (List Char)
  | '%' :: 'u' :: a :: b :: c :: d :: rest => do
    let n ← [a, b, c, d].foldlM (init := 0) fun n x => (n * 16 + ·) <$> hexValue? x
    return Char.ofNat n :: (← unpercent? rest)
  | '%' :: a :: b :: rest => do
    return Char.ofNat ((← hexValue? a) * 16 + (← hexValue? b)) :: (← unpercent? rest)
  | '%' :: _ => none
  | c :: rest => (c :: ·) <$> unpercent? rest
  | [] => some []

/-- The justification and the name of the value the label `l` of an assumption names
(`Lower.Premise.name`): its site, after its procedure, is a justification's word and then the
name of a value named after a premise's kind, below what it speaks of if anything, with its
number, as the conversion writes an assumption's label (`Convert.CmdRole.label`).  Read with the
site's percent escapes undone, once, then by the name's segments, and checked to be written back
as `l`'s site, so that a segment holding `.` or a second number names no kind.  None for any
other label. -/
def premiseName? (l : String) : Option (Core.Justification × Name) := do
  let site ← Convert.withinProcedure l
  let text := String.ofList (← unpercent? site.toList)
  [Core.Justification.fact, .lowering, .specification, .downcast].findSome? fun j => do
    let rest ← text.dropPrefix? j.word
    let n ← unescape? rest.toString
    let .num (.str _ _) _ := n | none
    if Convert.siteText (Convert.assumeLabel j n.escaped) == site then some (j, n) else none

/-- The justification and kind of the premise the label `l` of an assumption names, the last
string of its value's name (`premiseName?`).  The kind says what the assumption is justified as,
not what it is about: a label of a kind alone, as `call#0` with no subject before it, names a
premise of the registry but no formula or call site. -/
def kindOf? (l : String) : Option (Core.Justification × String) := do
  let (j, .num (.str _ kind) _) ← premiseName? l | none
  return (j, kind)

/-- The labels of the assumptions of `program` that follow their own check: just before each in
its block, an assertion of kind `unmodelled` of the same condition, a gap's
(`Lower.modelledOnly`, `Lower.unmodelled`). -/
private def gapLabels (program : Core.Program) : Std.HashSet String :=
  let gaps (s : Std.HashSet String) (cmds : List Core.Command) :=
    (cmds.zip cmds.tail).foldl (init := s) fun s pair => match pair with
      | (.cmd (.assert l e _), .cmd (.assume l' e' _)) =>
        if (Convert.withinProcedure l).any (·.startsWith Core.AssertKind.unmodelled.word) && e == e'
        then s.insert l' else s
      | _ => s
  program.decls.foldl (init := {}) fun s d => match d with
    | .proc p _ => match p.body with
      | .cfg g _ => g.blocks.foldl (init := s) fun s (_, b) => gaps s b.cmds
      | body => gaps s (Core.bodyCmds body)
    | _ => s

/-- What the premise check refuses: a statements table that does not describe its program
(`table`), or an assumption of the program on the lowering's word that is no gap's and names no
premise (`Lower.Premise`), by its procedure and label (`unnamed`). -/
inductive Unbacked where
  | table (m : Mismatch)
  | unnamed (procedure label : String)
deriving BEq, Repr

/-- `u` as a sentence. -/
def Unbacked.text : Unbacked → String
  | .table m => m.text
  | .unnamed p l => s!"the assumption {l} of {p} rests on the lowering's word, follows no check \
      of its own and names no premise"

instance : ToString Unbacked := ⟨Unbacked.text⟩

/-- **The assumptions on the lowering's word that name no premise**: of those the statements
table `statements` lists as commands on the lowering's word, each that is no gap's, after its own
check (`gapLabels`), and names no premise justified so (`kindOf?`, `Lower.Premise.find?`), by its
procedure and label, in the table's order. -/
def unnamed {α : Type} (program : Core.Program) (statements : Array (Convert.Statement α)) :
    Array (String × String) :=
  let gaps := gapLabels program
  statements.filterMap fun st => do
    let .assumes .lowering := st.role | none
    guard (st.place == .command && !gaps.contains st.label)
    let named := match kindOf? st.label with
      | some (.lowering, kind) => (Lower.Premise.find? .lowering kind).isSome
      | _ => false
    if named then none else some (st.procedure, st.label)

/-- Check the statements table `statements` against `program` (`check`), so that each command's
row has the justification its label is written for, and then that each assumption the table
lists as a command on the lowering's word is a gap's or names a premise, whose discharge the
registry gives (`unnamed`).  Every other assumption is a fact's, a downcast's or a
specification's.  The first disagreement or assumption that is neither, otherwise.  A test's
check of what the chain emits: the chain itself does not run it. -/
def checkPremises {α : Type} (program : Core.Program) (statements : Array (Convert.Statement α)) :
    Except Unbacked Unit := do
  (check program statements).mapError .table
  if let some (procedure, label) := (unnamed program statements)[0]? then
    throw (.unnamed procedure label)

end

end Strata.Dyn.Lower.Audit
