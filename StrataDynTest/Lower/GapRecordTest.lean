/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
import all StrataDyn.Core.Table
import all StrataDyn.Lower.Pipeline
meta import StrataDynTest.Lower.ToyCore
meta import all StrataDyn.Core.Table
meta import all StrataDyn.Lower.Pipeline
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The record of the gaps before a check, against an oracle

Each check of the statements table records the gaps its proof may depend on, by procedure
(`Convert.Statement.gapsBefore`, `Lower.Pipeline.toCore`).  A gap stops Core's path where the
source's run goes on, so the record must hold every gap that comes before the check on a path
of the source: in its own procedure, or in a procedure called before it; for a precondition,
before a call of its procedure.  A call may be the source's or one a fragment makes for an
operation of the source, and the lowering drops the blocks only a gap's path reaches, calls and
all.

The test runs every small module of two functions through the chain to Core.  `@toy.need`
has a `requires` clause, and, in turn, no gap or a gap first in its body.  `@toy.f` has blocks,
block 0 the entry, which no edge enters, each other block without parameters; each holds a
sequence of items, each a gap, a call of `@toy.need` in the source, an operation the table lowers
to a call of `@toy.need`, or a check, and ends in a return, a jump or a branch.  A module with a
block the entry does not reach is skipped, as the reader refuses it, and one with a loop of two
blocks each entered from the entry is irreducible, which the conversion refuses, and is counted
apart.  The oracle walks the
source's positions, both edges of each branch: a gap or a call comes before a position if a path
leads from it to the position.  It gives each check of `@toy.f` the gaps of `@toy.f` before it,
by their own checks, and `@toy.need`'s gap if a call comes before it; and `@toy.need`'s
precondition the same of each call.  A gap the lowering drops has no check, and a path to it
passes the gap that cut it, so the oracle counts the gaps that have one.  The test counts the
modules, the checks, the gaps the oracle needs recorded, those the record misses, which must be
none, and those it records besides, since it records by procedure; and the gaps a record over
the calls of the source and of the module converted alone would miss, which some must be, for
the test to reach a call the lowering removed.  Every build runs `@toy.f` of one block of up to
three items and of two blocks of one; the modules of two blocks of up to two items and of three
blocks of one run with `DYN_GAP_FULL=1`.
-/

namespace Strata.Dyn.GapRecordTest

open LowerTest
open ToyCore (nm)

/-- What a block of `@toy.f` holds: a gap, `core.add`, which the table lowers to
`Lower.unmodelled`; a call of `@toy.need`; `core.sub`, which the table lowers to a call of
`@toy.need`; and a check, `core.assertProperty`. -/
private inductive Item where
  | gap | call | made | check
deriving BEq, Inhabited

/-- The policy's table over `CoreToy`, each operation as itself but `core.add`, a gap, and
`core.sub`, a call of `@toy.need` with its first operand. -/
private def tbl : Lower.Table CoreToy.env CoreToy.env :=
  let std := Lower.Table.ofPolicy CoreToy.env CoreToy.env
  { std with type := pure, insn := fun ls i => match i with
    | .apply _ _ r ts args _ _ =>
      if r.name == nm ["core", "add"] then
        Fragment.buildRaw #[Base.Int, Base.Int] 1 (approximate := true) fun _ _ => Lower.unmodelled
      else if r.name == nm ["core", "sub"] then
        Fragment.build [Base.Int, Base.Int] [[Base.Int]] fun a _ ok => do
          let g := Base.Fn [Base.Int] Base.Int
          let f := Val.ofId g (← Build.emitFunc (nm ["toy", "need"]) g)
          Base.jump (ok.bind (← Base.callCode f (.cons a .nil)))
      else Fragment.sameOp r.name ts.args args.size
    | _ => std.insn ls i }

/-- A graph: each block's items and the blocks it goes to, none for a return, one for a jump and
two for a branch; block 0 the entry. -/
private abbrev Graph := Array (Array Item × Array Nat)

/-- The module of `g`, `@toy.need` with a gap first in its body if `needGap`, and, by block and
position, the offset in the text at which each item's instruction starts. -/
private def text (g : Graph) (needGap : Bool) : String × Array (Array Nat) := Id.run do
  let mut s := "module toy {
  func @toy.need(%n.0 : base.Int) -> base.Int
    requires {
      req.0():
        %ok.0 : base.Bool = core.gt(%n.0, 0)
        ret(%ok.0)
    }
  {
    entry.0(%n.0 : base.Int):\n" ++
    (if needGap then "      %h.0 : base.Int = core.add(%n.0, %n.0)\n" else "") ++ "      ret(%n.0)
  }
  func @toy.f(%p.0 : base.Bool) -> base.Int {\n"
  let mut starts := #[]
  let mut k := 0
  for (items, succs) in g, i in [:g.size] do
    s := s ++ (if i == 0 then "    b.0(%p.0 : base.Bool):\n" else s!"    b.{i}():\n")
    let mut offsets := #[]
    for item in items do
      s := s ++ "      "
      offsets := offsets.push s.utf8ByteSize
      s := s ++ (match item with
        | .gap => s!"%g{k}.0 : base.Int = core.add(0, 0)"
        | .call => s!"%c{k}.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.need, 1)"
        | .made => s!"%m{k}.0 : base.Int = core.sub(1, 0)"
        | .check => s!"%a{k}.0 : base.Unit = core.assertProperty(%p.0)") ++ "\n"
      k := k + 1
    starts := starts.push offsets
    s := s ++ "      " ++ (match succs.toList with
      | [] => "ret(0)"
      | [t] => s!"jump ^b.{t}()"
      | t :: u :: _ => s!"branch(%p.0) ^b.{t}() ^b.{u}()") ++ "\n"
  return (s ++ "  }\n}", starts)

/-- The positions of `g` a path reaches after the position `(b, i)`, the `i`th item of block `b`
or, at `i` its number of items, its end: each block's items in order, then the blocks it goes to. -/
private def after (g : Graph) (b i : Nat) : Std.HashSet (Nat × Nat) := Id.run do
  let next (b i : Nat) : List (Nat × Nat) :=
    if i < (g[b]!).1.size then [(b, i + 1)] else (g[b]!).2.toList.map ((·, 0))
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut todo := next b i
  while h : todo ≠ [] do
    let p := todo.head h
    todo := todo.tail
    unless seen.contains p do
      seen := seen.insert p
      todo := next p.1 p.2 ++ todo
  return seen

/-- The counts over modules: how many, how many the conversion refused as irreducible, how many the
chain refused otherwise, the checks, the gaps the
oracle needs recorded, those the record misses, and those it records besides; and those the
record over the calls of the source and of the module converted alone misses, without the calls
the lowering removed. -/
private structure Counts where
  modules : Nat := 0
  irreducible : Nat := 0
  refused : Nat := 0
  checks : Nat := 0
  needed : Nat := 0
  missed : Nat := 0
  extra : Nat := 0
  missedKept : Nat := 0
  firstMiss : Option String := none

/-- The counts of `acc` with the module of `g` and `needGap` added. -/
private def countOne (acc : Counts) (g : Graph) (needGap : Bool) : IO Counts := do
  let (code, starts) := text g needGap
  let m ← IO.ofExcept (← ToyCore.read code)
  let (stages, c) ← match Lower.Pipeline.toCore tbl m with
    | .ok r => pure r
    | .error (.convert e) =>
      if e.reason matches .irreducible _ then
        return { acc with modules := acc.modules + 1, irreducible := acc.irreducible + 1 }
      else return { acc with modules := acc.modules + 1, refused := acc.refused + 1 }
    | .error _ => return { acc with modules := acc.modules + 1, refused := acc.refused + 1 }
  let kept := Lower.recordGaps (Lower.callEdges m.raw ++
    Lower.callEdges stages.threaded.stage.module.raw) c.statements
  let f := Convert.procedureName (nm ["toy", "f"])
  let need := Convert.procedureName (nm ["toy", "need"])
  let itemAt : Std.HashMap Nat (Nat × Nat) := starts.zipIdx.foldl (init := {}) fun s (offs, b) =>
    offs.zipIdx.foldl (init := s) fun s (o, i) => s.insert o (b, i)
  let place (st : Convert.Statement Info) : Option (Nat × Nat) :=
    itemAt[st.origin.range.start.byteIdx]?
  let gaps := c.statements.filter (·.role matches .asserts .unmodelled)
  let gapLabel : Std.HashMap (Nat × Nat) String := gaps.foldl (init := {}) fun s st =>
    if st.procedure == f then (place st).elim s (s.insert · st.label) else s
  let needGapLabel := (gaps.find? (·.procedure == need)).map (·.label)
  let positions := starts.zipIdx.flatMap fun (offs, b) => (Array.range offs.size).map ((b, ·))
  let kind (p : Nat × Nat) : Item := (g[p.1]!).1[p.2]!
  let isCall (p : Nat × Nat) : Bool := kind p == .call || kind p == .made
  let afters := positions.map fun p => (p, after g p.1 p.2)
  let before (q : Nat × Nat) : Array String :=
    let own := afters.filterMap fun (p, ps) =>
      if kind p == .gap && ps.contains q then gapLabel[p]? else none
    own ++ (if afters.any fun (p, ps) => isCall p && ps.contains q then needGapLabel.toArray
      else #[])
  let calls := positions.filter isCall
  let mut acc := { acc with modules := acc.modules + 1 }
  for st in c.statements, st' in kept do
    unless st.role matches .asserts _ do continue
    -- A gap's own check is not before itself, though a loop may bring the path back to it.
    let oracle := (if st.place == .precondition && st.procedure == need then
        calls.foldl (init := #[]) fun s k => s ++ (before k).filter (!s.contains ·)
      else if st.procedure == f then
        match place st with
        | some q => before q
        | none => #[s!"unplaced {st.label}"]
      else #[]).filter (· != st.label)
    let missed := oracle.filter (!st.gapsBefore.contains ·)
    acc := { acc with checks := acc.checks + 1, needed := acc.needed + oracle.size
                      missed := acc.missed + missed.size
                      extra := acc.extra + (st.gapsBefore.filter (!oracle.contains ·)).size
                      missedKept := acc.missedKept +
                        (oracle.filter (!st'.gapsBefore.contains ·)).size
                      firstMiss := acc.firstMiss <|> if missed.isEmpty then none else
                        some s!"{st.label} misses {missed} in\n{code}" }
  return acc

/-- The sequences of at most `l` items. -/
private def sequences (l : Nat) : Array (Array Item) :=
  (List.range l).foldl (init := #[#[]]) fun acc _ =>
    acc ++ (acc.filter (·.size == acc.back!.size)).flatMap fun s =>
      #[Item.gap, .call, .made, .check].map s.push

/-- The counts over every module of `n` blocks of at most `l` items each, `@toy.need` with a gap
and without, its blocks all reached. -/
private def count (n l : Nat) : IO Counts := do
  let seqs := sequences l
  let targets := (Array.range n).filter (· != 0)
  let ends : Array (Array Nat) := #[#[]] ++ targets.map (#[·]) ++
    targets.flatMap fun t => (targets.filter (t < ·)).map (#[t, ·])
  let choices := seqs.flatMap fun s => ends.map (s, ·)
  let mut acc : Counts := {}
  for code in [:choices.size ^ n] do
    let (g, _) := (List.range n).foldl (init := ((#[] : Graph), code)) fun (g, c) _ =>
      (g.push choices[c % choices.size]!, c / choices.size)
    unless (List.range n).all fun b => b == 0 || (after g 0 0).contains (b, 0) do continue
    for needGap in [false, true] do
      acc ← countOne acc g needGap
  return acc

/-- One line of the counts over the modules of `n` blocks of at most `l` items each. -/
private def line (n l : Nat) (c : Counts) : String :=
  s!"{n} block{if n == 1 then "" else "s"}, up to {l} item{if l == 1 then "" else "s"} each: \
    {c.modules} modules, {c.irreducible} irreducible, {c.refused} refused otherwise, \
    {c.checks} checks, {c.needed} gaps needed, {c.missed} missed, {c.extra} recorded besides; \
    without the removed calls, {c.missedKept} missed"

/--
info: 1 block, up to 3 items each: 170 modules, 0 irreducible, 0 refused otherwise, 610 checks, 130 gaps needed, 0 missed, 307 recorded besides; without the removed calls, 15 missed
2 blocks, up to 1 item each: 100 modules, 0 irreducible, 0 refused otherwise, 308 checks, 42 gaps needed, 0 missed, 120 recorded besides; without the removed calls, 5 missed
-/
#guard_msgs in
#eval show IO Unit from do
  for (n, l) in [(1, 3), (2, 1)] do
    IO.println (line n l (← count n l))

-- The modules of two blocks of up to two items and of three blocks of one, only with
-- `DYN_GAP_FULL=1`.  Lake does not elaborate a module again when only the environment changes,
-- so run them as `DYN_GAP_FULL=1 lake lean StrataDynTest/Lower/GapRecordTest.lean`; it fails on a
-- miss or a refusal but an irreducible loop's.
#eval show IO Unit from do
  unless (← IO.getEnv "DYN_GAP_FULL") == some "1" do return
  for (n, l) in [(2, 2), (3, 1)] do
    let c ← count n l
    IO.println (line n l c)
    if let some m := c.firstMiss then throw (.userError m)
    if c.refused != 0 then throw (.userError s!"the chain refuses {c.refused} modules")

end Strata.Dyn.GapRecordTest
