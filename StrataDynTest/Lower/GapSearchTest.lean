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
# The search for gaps, against an oracle

The policy's table marks a function it lowered approximate if it holds a gap (`Lower.holdsGap`):
an assumption on the lowering's word of a value that may be a literal `false`.  The search is a
may-analysis, a least fixpoint over the blocks: a block parameter may be `false` if some jump to
its block passes a value that may be.  So it must say so of every function where some path
brings a literal `false` to the assumption, and may say so of more, which only marks more
approximate.

First, small cases, each through the chain to Core and Core's run, beside a twin without the gap
that runs: a `false` defined a block before the gap; passed through two block parameters in turn;
carried around a loop, whose head takes it with a flag `true` on entry and passes it on along its
back edge with the flag `false`, going to the gap on the flag `false`; and taken by a block
parameter of an `ensures` region, once and through two, which the conversion then refuses, as it
does any gap in a checked `ensures` clause.  A join of the literal and a value computed `true` is
marked too, though no run passes the `false`: the search does not evaluate.

Then every block graph of up to four blocks, block 0 the entry, without parameters, which no edge
enters, and each other with `k` parameters of `base.Bool`; each block ending in a return, a jump
or a branch (at most two edges), each edge passing each parameter of its target a literal `true`
or `false` or one of its own block's parameters; with a gap, the assumption of one of a block's
parameters or literals, in any block.  Each is a function the search reads as it reads a lowered
one, beside an oracle that runs every path from the entry, both edges of each branch, each
block's parameters valued.  A path's state is a block and the values of its parameters, of which
there are finitely many (`1 + (n - 1) · 2 ^ k` for `n` blocks); what follows a state does not
depend on how the path came to it, so a path that comes back to a state it was at adds nothing:
cutting out the round trip leaves a path to the same states after it.  So the paths that repeat no
state, at most that many states long, reach every state any path does, and the oracle runs those.
The test counts the graphs, their gaps, the gaps to which the oracle brings a `false`, those the
search misses, which must be none, and those it marks where the oracle brings none.  Every build
runs the graphs of one parameter a block up to three blocks and two edges a block, and of two
parameters up to two blocks and two edges and up to three blocks and one edge; the graphs of
four blocks run with `DYN_GAP_FULL=1`.
-/

namespace Strata.Dyn.GapSearchTest

open LowerTest
open ToyCore (nm)

/-! ## The reproducers -/

/-- The policy's table over `CoreToy`, the vocabulary's assumptions and negation as themselves. -/
private def tbl : Lower.Table CoreToy.env CoreToy.env :=
  let std := Lower.Table.ofPolicy CoreToy.env CoreToy.env
  { std with insn := fun ls i => match i with
    | .apply _ _ r _ args _ _ =>
      if [Core.Vocab.assumeLowering.name, Core.Vocab.boolNot.name,
          Core.Vocab.assertUnmodelled.name].contains r.name then
        Fragment.sameOp r.name #[] args.size
      else std.insn ls i
    | _ => std.insn ls i }

/-- `@toy.f` of `body` and `contract` through the chain to Core: whether the lowered stage and
the program are approximate, and what Core's run of `@toy.f` does; or whether the lowered stage
is approximate and the conversion's refusal. -/
private def run (name body : String) (contract := "") : IO Unit := do
  let code := "module toy {\n  func @toy.f() -> base.Int " ++ contract ++ "{\n" ++ body ++
    "\n  }\n}"
  let m ← IO.ofExcept (← ToyCore.read code)
  match Lower.Pipeline.toCore tbl m with
  | .error e =>
    match Lower.Pipeline.run tbl m with
    | .ok stages =>
      IO.println s!"{name}: lowered approximate: {stages.lowered.approximate}; refused: {e}"
    | .error _ => IO.println s!"{name}: refused: {e}"
  | .ok (stages, c) =>
    let res := match Convert.Exec.run c (nm ["toy", "f"]) [] with
      | .error e => e
      | .ok (.returned (.const _ (.intConst n)) _) => s!"Core returned {n}"
      | .ok (.assertionFailed l) => s!"Core ran and failed {l}"
      | _ => "other"
    IO.println s!"{name}: lowered approximate: {stages.lowered.approximate}, \
      converted approximate: {c.approximate}; {res}"

/-- A gap on the parameter of its block. -/
private def gap := "    gap.0(%q.0 : base.Bool):
      %x.0 : base.Unit = core.assertUnmodelled(%q.0)
      %u.0 : base.Unit = core.assumeLowering(%q.0)
      unreachable()"

/--
info: a block before: lowered approximate: true, converted approximate: true; approximate: not executed
two parameters in turn: lowered approximate: true, converted approximate: true; approximate: not executed
around a loop: lowered approximate: true, converted approximate: true; approximate: not executed
an ensures region's parameter: lowered approximate: true; refused: convert: .toy.f: the ensures clause 0 is assumed after each call, and its branches do not decide what the lowering models
an ensures region's two parameters in turn: lowered approximate: true; refused: convert: .toy.f: the ensures clause 0 is assumed after each call, and its branches do not decide what the lowering models
a join with a value computed true: lowered approximate: true, converted approximate: true; approximate: not executed
twin: lowered approximate: false, converted approximate: false; Core returned 7
-/
#guard_msgs in
#eval show IO Unit from do
  run "a block before" "    entry.0():
      %no.0 : base.Bool = const false
      jump ^gap.0()
    gap.0():
      %x.0 : base.Unit = core.assertUnmodelled(%no.0)
      %u.0 : base.Unit = core.assumeLowering(%no.0)
      unreachable()"
  run "two parameters in turn" ("    entry.0():
      jump ^relay.0(false)
    relay.0(%p.0 : base.Bool):
      jump ^gap.0(%p.0)\n" ++ gap)
  run "around a loop" ("    entry.0():
      jump ^head.0(false, true)
    head.0(%p.0 : base.Bool, %again.0 : base.Bool):
      branch(%again.0) ^head.0(%p.0, false) ^gap.0(%p.0)\n" ++ gap)
  run "an ensures region's parameter" "    entry.0():\n      ret(7)" "
    ensures {
      post.0(%res.0 : base.Int):
        jump ^next.0(false)
      next.0(%p.0 : base.Bool):
        %x.0 : base.Unit = core.assertUnmodelled(%p.0)
        %u.0 : base.Unit = core.assumeLowering(%p.0)
        ret(true)
    } "
  run "an ensures region's two parameters in turn" "    entry.0():\n      ret(7)" "
    ensures {
      post.0(%res.0 : base.Int):
        jump ^relay.0(false)
      relay.0(%r.0 : base.Bool):
        jump ^next.0(%r.0)
      next.0(%p.0 : base.Bool):
        %x.0 : base.Unit = core.assertUnmodelled(%p.0)
        %u.0 : base.Unit = core.assumeLowering(%p.0)
        ret(true)
    } "
  run "a join with a value computed true" "    entry.0():
      %yes.0 : base.Bool = core.boolNot(false)
      branch(%yes.0) ^live.0() ^dead.0()
    live.0():
      jump ^join.0(%yes.0)
    dead.0():
      jump ^join.0(false)
    join.0(%q.0 : base.Bool):
      %u.0 : base.Unit = core.assumeLowering(%q.0)
      ret(7)"
  run "twin" "    entry.0():
      %yes.0 : base.Bool = const true
      jump ^relay.0(%yes.0)
    relay.0(%p.0 : base.Bool):
      %u.0 : base.Unit = core.assumeLowering(%p.0)
      ret(7)"

/-! ## Every small graph -/

/-- What an edge passes a parameter of its target: a literal, or the `j`th parameter of its own
block. -/
private inductive Arg where
  | lit (b : Bool)
  | param (j : Nat)
deriving BEq

/-- An edge to the block `target`, passing each of its parameters an argument. -/
private structure Edge where
  target : Nat
  args : Array Arg
deriving Inhabited

/-- A graph: each block's edges, block 0 the entry. -/
private abbrev Graph := Array (Array Edge)

/-- The edges a block of `k` parameters, or none if `entry`, may have in a graph of `n` blocks of
`k` parameters each but the entry: to each block but the entry, each parameter passed a literal or
one of the block's own. -/
private def edgesFrom (n k : Nat) (entry : Bool) : Array Edge :=
  let one : Array Arg := #[.lit false, .lit true] ++
    if entry then #[] else (Array.range k).map Arg.param
  let argss := (List.range k).foldl (init := #[#[]]) fun as _ => as.flatMap fun a => one.map a.push
  (Array.range n).filter (· != 0) |>.flatMap fun t => argss.map (⟨t, ·⟩)

/-- The sets of at most `d` (one or two) of the edges `opts`: a block's return, jump or branch. -/
private def endings (opts : Array Edge) (d : Nat) : Array (Array Edge) :=
  let pairs := (Array.range opts.size).flatMap fun i => (Array.range opts.size).filterMap fun j =>
    if i < j then some #[opts[i]!, opts[j]!] else none
  #[#[]] ++ opts.map (#[·]) ++ (if d ≥ 2 then pairs else #[])

/-- A state of a run: a block and the values of its parameters. -/
private abbrev State := Nat × Array Bool

/-- The states one edge of `g` leads to from `s`. -/
private def next (g : Graph) (s : State) : List State :=
  (g[s.1]!).toList.map fun e => (e.target, e.args.map fun
    | .lit b => b
    | .param j => s.2[j]!)

/-- The states the paths from `s` reach that repeat no state of `path` or their own, `fuel`
states long at most: with `fuel` the number of states, every such path. -/
private def explore (g : Graph) : Nat → List State → State → List State
  | 0, _, _ => []
  | fuel + 1, path, s => s :: (next g s).flatMap fun t =>
    if (s :: path).contains t then [] else explore g fuel (s :: path) t

/-- The id of the value `a` of the block `i` of a graph's function, whose blocks but the entry
have `k` parameters: block `i` has the ids from `i · (k + 3)`, its parameters, `false`, `true`,
and its gap's unit. -/
private def valueOf (k i : Nat) : Arg → ValId
  | .param j => ⟨i * (k + 3) + j⟩
  | .lit b => ⟨i * (k + 3) + k + (if b then 1 else 0)⟩

/-- The function of the graph `g` of blocks of `k` parameters, the entry none, over `CoreToy`:
each block defines `false` and `true`, and ends in a return of `true`, a jump, or a branch on
`true`, a condition the search does not read; and the block `b` of the gap `(b, a)`, if any,
assumes `a` on the lowering's word, one of its parameters or literals. -/
private def funcOf (g : Graph) (k : Nat) (gap : Option (Nat × Arg)) : Func CoreToy.env Unit :=
  let label (i : Nat) : Label := ⟨.num (.str .base "b") i⟩
  let blocks := (Array.range g.size).map fun i =>
    let params : Array (ValDecl CoreToy.env) :=
      if i == 0 then #[] else (Array.range k).map fun j => ⟨valueOf k i (.param j), Base.Bool⟩
    let lits : Array (Instruction CoreToy.env Unit) := #[false, true].map fun b =>
      .const () ⟨valueOf k i (.lit b), Base.Bool⟩ (.bool b)
    let assumes : Array (Instruction CoreToy.env Unit) := match gap with
      | some (b, a) =>
        if b == i then
          #[.apply () ⟨⟨i * (k + 3) + k + 2⟩, Base.Unit⟩
            (Core.Vocab.assumeLowering.ref (e := CoreToy.env)) ⟨#[], rfl⟩ #[valueOf k i a] #[] #[]]
        else #[]
      | none => #[]
    let target (e : Edge) : Target.Raw := ⟨label e.target, e.args.map (valueOf k i)⟩
    let term : Terminator CoreToy.env Unit := match g[i]!.toList with
      | [] => .ret () (valueOf k i (.lit true))
      | [e] => .jump () (target e)
      | e :: f :: _ => .branch () (valueOf k i (.lit true)) (target e) (target f)
    { label := label i, params, instrs := lits ++ assumes, term, info := () }
  { name := nm ["g", "f"], params := #[], retType := Base.Bool, blocks, names := #[], info := () }

/-- The counts over graphs: how many, their gaps, the gaps the oracle brings a `false` to, those
the search misses, those it marks that the oracle brings none to, and, where each gap was also
put alone in its function, the gaps whose function the search marks otherwise than it marks the
gap's value in the graph's function without one. -/
private structure Counts where
  graphs : Nat := 0
  gaps : Nat := 0
  reached : Nat := 0
  missed : Nat := 0
  extra : Nat := 0
  alone : Option Nat := none

/-- The counts over every graph of `n` blocks of `k` parameters, but the entry, and at most `d`
edges a block, with a gap on each parameter and each literal of each block.  The search marks
the function of a gap if the value it assumes may be `false` (`holdsGap`), and the gap's
assumption changes no value's set, so the counts read the set of the graph's function without
a gap, once a graph; with `alone`, they also check that the search marks the function of each
gap alone so. -/
private def count (n k d : Nat) (alone : Bool) : Counts := Id.run do
  let ends := (Array.range n).map fun i => endings (edgesFrom n k (i == 0)) d
  let states := 1 + (n - 1) * 2 ^ k
  let gaps := (Array.range n).flatMap fun b =>
    ((#[.lit false, .lit true] : Array Arg) ++
      if b == 0 then #[] else (Array.range k).map Arg.param).map (b, ·)
  let mut acc : Counts := { alone := if alone then some 0 else none }
  -- Each graph, as the choice of an ending for each block, counted in mixed radix.
  let total := ends.foldl (init := 1) (· * ·.size)
  for code in [:total] do
    let (g, _) := ends.foldl (init := ((#[] : Graph), code)) fun (g, c) opts =>
      (g.push opts[c % opts.size]!, c / opts.size)
    let seen := explore g states [] (0, #[])
    let falses := Lower.falsesOf (funcOf g k none)
    acc := { acc with graphs := acc.graphs + 1, gaps := acc.gaps + gaps.size }
    for (b, a) in gaps do
      let falseThere := seen.any fun s => s.1 == b && match a with
        | .lit v => !v
        | .param j => !s.2[j]!
      let marked := falses.contains (valueOf k b a)
      let other := alone && Lower.holdsGap (funcOf g k (some (b, a))) != marked
      acc := { acc with
        reached := acc.reached + (if falseThere then 1 else 0)
        missed := acc.missed + (if falseThere && !marked then 1 else 0)
        extra := acc.extra + (if !falseThere && marked then 1 else 0)
        alone := acc.alone.map (· + if other then 1 else 0) }
  return acc

/-- One line of the counts over the graphs of `n` blocks of `k` parameters and `d` edges. -/
private def line (n k d : Nat) (c : Counts) : String :=
  let alone := match c.alone with
    | some m => s!"; {m} alone otherwise"
    | none => ""
  s!"{k} parameter{if k == 1 then "" else "s"}, {n} blocks, {d} edge{if d == 1 then "" else "s"}: \
    {c.graphs} graphs, {c.gaps} gaps, {c.reached} a false reaches, {c.missed} missed, \
    {c.extra} marked besides{alone}"

-- Without a gap, the search marks nothing, whatever `false` the function passes.
#guard !Lower.holdsGap (funcOf #[#[⟨1, #[.lit false]⟩], #[]] 1 none)

/--
info: 1 parameter, 2 blocks, 2 edges: 28 graphs, 140 gaps, 66 a false reaches, 0 missed, 10 marked besides; 0 alone otherwise
1 parameter, 3 blocks, 2 edges: 5324 graphs, 42592 gaps, 21076 a false reaches, 0 missed, 2728 marked besides; 0 alone otherwise
2 parameters, 2 blocks, 2 edges: 1507 graphs, 9042 gaps, 5347 a false reaches, 0 missed, 289 marked besides; 0 alone otherwise
2 parameters, 3 blocks, 1 edge: 9801 graphs, 98010 gaps, 39493 a false reaches, 0 missed, 9710 marked besides
-/
#guard_msgs in
#eval show IO Unit from do
  for (n, k, d, alone) in [(2, 1, 2, true), (3, 1, 2, true), (2, 2, 2, true), (3, 2, 1, false)] do
    IO.println (line n k d (count n k d alone))

-- The graphs of four blocks, only with `DYN_GAP_FULL=1`: of one parameter a block and two edges,
-- and of two parameters and one edge.  Lake does not elaborate a module again when only the
-- environment changes, so run them as
-- `DYN_GAP_FULL=1 lake lean StrataDynTest/Lower/GapSearchTest.lean`; it fails on a miss.
#eval show IO Unit from do
  unless (← IO.getEnv "DYN_GAP_FULL") == some "1" do return
  for (n, k, d) in [(4, 1, 2), (4, 2, 1)] do
    let c := count n k d false
    IO.println (line n k d c)
    if c.missed != 0 then throw (.userError s!"the search misses {c.missed} gaps")

end Strata.Dyn.GapSearchTest
