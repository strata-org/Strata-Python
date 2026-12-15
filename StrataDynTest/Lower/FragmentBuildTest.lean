/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Table
public import StrataDyn.Lower.Regions
import StrataDyn.Env.WF
-- The builders run as compiled code below.
meta import StrataDynTest.Lower.Table
meta import StrataDyn.Lower.Regions
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Building open graphs

What `Fragment.build` (`StrataDyn/Lower/Fragment/Build.lean`) gives beyond the builder it runs
in: the entry takes the operands, the exits are labels no block carries, a misuse of the builder
fails the build, and a body of the wrong arity does not elaborate.  The fragments of a table are pinned where the table is used
(`StrataDynTest/Lower/LowerTest.lean`).
-/

namespace Strata.Dyn.FragmentBuildTest

open Strata.Dyn.LowerTest
-- `let%`.
open Strata.Dyn.Emit

/-- A target, by its label and the number of arguments it binds. -/
private def showTarget (k : Target.Raw) : String := s!"^{k.label.name.escaped}/{k.args.size}"

/-- A block's label and parameters, its instructions' results, and where `ends` says it ends. -/
private def showBlock (names : Array Name) (label : Label) (params : Array (ValDecl C))
    (instrs : Array (Instruction C Unit)) (ends : String) : String :=
  let name (v : ValId) : String := (names[v.id]?.map (·.escaped)).getD "?"
  let ps := ", ".intercalate (params.toList.map (name ·.id))
  let is := instrs.toList.map fun i => s!"    {name i.result.id}\n"
  s!"  ^{label.name.escaped}({ps}):\n{"".intercalate is}    {ends}\n"

/-- How a terminator ends its block: its operation and its targets. -/
private def showTerm : Terminator C Unit → String
  | .apply _ r _ _ succs _ => " ".intercalate (r.name.escaped :: succs.toList.map showTarget)

/-- A fragment's exits and blocks, or why it was not built. -/
private def showFragment (f : Except Fragment.Error (Fragment.Shaped C)) : IO Unit :=
  match f with
  | .error e => IO.println s!"error: {e}"
  | .ok f =>
    IO.print (s!"exits: {f.val.exits.toList.map (·.name.escaped)}\n" ++ "".intercalate
      (f.val.blocks.toList.map fun b =>
        showBlock f.val.names b.label b.params b.instrs (showTerm b.term)))

/-! ## A fragment

The operands are the entry's parameters, named `a`; a block of the body labelled `exit` is not
an exit; a result takes its binder's name. -/

/--
info: exits: [.exit#0, .exit#1]
  ^.entry#0(.a, .a):
    .isZero
    .base.branch ^.exit#2/0 ^.exit#1/1
  ^.exit#2():
    .base.jump ^.exit#0/1
-/
#guard_msgs in
#eval showFragment <|
  Fragment.build [Base.Int, CoreRes.Value] [[Base.Int], [CoreRes.Value]] fun n v ok err => do
    let% isZero ← Core.Vocab.eq n n
    let exit ← freshLabel [] "exit"
    Base.branch isZero exit.goto (err.bind v)
    let _ ← startBlock exit
    Base.jump (ok.bind n)

/-! A variadic operation's trailing operands follow the fixed ones, as an array. -/

/--
info: exits: [.exit#0]
  ^.entry#0(.a, .a, .a, .a):
    .sum
    .sum
    .sum
    .base.jump ^.exit#0/1
-/
#guard_msgs in
#eval showFragment <|
  Fragment.buildVariadic [Base.Int] Base.Int 3 [[Base.Int]] fun first rest ok => do
    let sum ← rest.foldlM (init := first) fun acc x => Build.named "sum" (Core.Vocab.add acc x)
    Base.jump (ok.bind sum)

/-! A signature that is data: untyped operands and exits. -/

/--
info: exits: [.exit#0, .exit#1]
  ^.entry#0(.a, .a):
    .base.branch ^.exit#0/0 ^.exit#1/0
-/
#guard_msgs in
#eval showFragment <|
  Fragment.buildRaw #[Base.Bool, Base.Int] 2 fun args exits =>
    args.forM fun cond => do
      if exits.size == 2 && cond.id == 0 then
        Build.terminate Base.branch.ref #[cond] (exits.map (Build.Raw.goto ·))

/-! A fact and a gap as a language's fragment states them (`Lower.assertion`, `Lower.assumption`,
`Lower.modelledOnly`): an assertion then the assumption of the same condition, the pairs the
loop-head pass marks.  Each instruction by its operation. -/

/-- The operations of a fragment's instructions, in order. -/
private def showOps (f : Except Fragment.Error (Fragment.Shaped C)) : IO Unit :=
  match f with
  | .error e => IO.println s!"error: {e}"
  | .ok f => IO.println ((f.val.blocks.flatMap (·.instrs)).toList.filterMap fun
      | .apply _ _ r .. => some r.name.escaped
      | .const .. => none)

/-- info: [.core.eq, .core.assertFault, .core.assumeFact, .core.assertUnmodelled, .core.assumeLowering] -/
#guard_msgs in
#eval showOps <| Fragment.build [Base.Int] [[Base.Unit]] fun n ok => do
  let% p ← Core.Vocab.eq n n
  let u ← Lower.assertion .fault p
  discard <| Lower.assumption .fact p
  Lower.modelledOnly p "gap"
  Base.jump (ok.bind u)

/-! A fragment that is not closed would capture a value or a block of the function it lands in,
or take control of it: refused where it is made.  It uses a value it does not define; it jumps
to a label that is neither its block nor its exit, such as the caller's entry, or back to its
own entry, which is spliced into the caller's block; it returns from the function instead of
leaving by its exit.  Each twin leaves by its exit what it defines. -/

/--
info: error: the graph is not closed: it defines a value or a label twice, uses a value it does not define, names a label that is neither its own block nor its exit, or returns from the function it lands in
error: the graph is not closed: it defines a value or a label twice, uses a value it does not define, names a label that is neither its own block nor its exit, or returns from the function it lands in
error: the graph is not closed: it defines a value or a label twice, uses a value it does not define, names a label that is neither its own block nor its exit, or returns from the function it lands in
exits: [.exit#0]
  ^.entry#0():
    .zero
    .base.jump ^.exit#0/1
-/
#guard_msgs in
#eval do
  let zero : BuildM C Unit ValId := do return (← Emit.int (.str .base "zero") 0).id
  showFragment <| Fragment.buildRaw #[] 1 fun _ exits => Build.Raw.jump (Build.Raw.goto exits[0]! #[⟨0⟩])
  showFragment <| Fragment.buildRaw #[] 1 fun _ _ => do
    Build.Raw.jump (Build.Raw.goto ⟨.num (.str .base "entry") 0⟩ #[← zero])
  showFragment <| Fragment.buildRaw #[] 1 fun _ _ => do
    let back ← Build.Raw.freshLabel
    Build.Raw.jump (Build.Raw.goto back)
    Build.Raw.startBlock back
    Build.Raw.ret (← zero)
  showFragment <| Fragment.buildRaw #[] 1 fun _ exits => do
    Build.Raw.jump (Build.Raw.goto exits[0]! #[← zero])

/-! Closure looks into regions one at a time: a transfer inside a region names a block of that
region or returns from it, never a block of a sibling region. -/

/-- A label. -/
private def lbl (s : String) : Label := ⟨.num (.str .base s) 0⟩

/-- An open graph whose entry leaves by its exit, with two regions; a block of the first jumps
to `target`. -/
private def twoRegions (target : Label) : Fragment.Graph :=
  { blocks := #[lbl "entry"], targets := #[lbl "exit"]
    regions := #[(#[lbl "a", lbl "a2"], #[target]), (#[lbl "b"], #[Label.exit])]
    exits := #[lbl "exit"], defs := #[], uses := #[], size := 0 }

/--
info: to a sibling region's block: false
to a block of its own region: true
returning from its region: true
-/
#guard_msgs in
#eval do
  IO.println s!"to a sibling region's block: {(twoRegions (lbl "b")).closed}"
  IO.println s!"to a block of its own region: {(twoRegions (lbl "a2")).closed}"
  IO.println s!"returning from its region: {(twoRegions Label.exit).closed}"

/-! A graph defines each value once: a run binds a value its entry takes twice to the last
operand, where placing substitutes the first.  Its twin takes two values. -/

/-- A fragment of one block, its parameters the values `ids`, that leaves by its exit with the
last of them. -/
private def ports (ids : Array Nat) : Fragment C Unit :=
  { blocks := #[{ label := lbl "entry", params := ids.map fun i => ⟨⟨i⟩, Base.Int⟩, instrs := #[]
                  term := .jump () ⟨lbl "exit", #[⟨ids.back!⟩]⟩, info := () }]
    exits := #[lbl "exit"], names := #[.str .base "x", .str .base "y"] }

/--
info: entry parameters %0, %0: false
entry parameters %0, %1: true
-/
#guard_msgs in
#eval do
  IO.println s!"entry parameters %0, %0: {(ports #[0, 0]).closed}"
  IO.println s!"entry parameters %0, %1: {(ports #[0, 1]).closed}"

/-! An operation's own fragment (`Fragment.sameOp`) is refused for a name that is no operation of
the environment, for an operation that returns a value and has successors, which no fragment of
Core's shape applies, for type arguments the operation does not take, and for an operand count
it does not; and an emitter (`Fragment.emitter`) for a name that is no operation; each beside an
operation that has one. -/

/-- An environment with an operation that returns and has a successor, and one that only
returns. -/
private environment Exits extends Base where
  namespace x
  open base
  insn both (n : Int) (^err (e : Int)) : Int
  pure insn plain (n : Int) : Int
  end x

/--
info: error: .none is not an operation of the target
error: .x.both returns a value and has successors, so it is not Core-shaped
error: the type arguments of .x.plain do not fit
error: .x.plain does not take 0 operands
exits: 1
error: the target cannot emit .none at these type arguments
emitter
-/
#guard_msgs in
#eval do
  let show' (f : Except Fragment.Error (Fragment.Shaped Exits.env)) : IO Unit :=
    match f with
    | .error e => IO.println s!"error: {e}"
    | .ok f => IO.println s!"exits: {f.val.exits.size}"
  show' (Fragment.sameOp (.str .base "none") #[] 1)
  show' (Fragment.sameOp Exits.both.name #[] 1)
  show' (Fragment.sameOp Exits.plain.name #[.ty Base.Int] 1)
  show' (Fragment.sameOp Exits.plain.name #[] 0)
  show' (Fragment.sameOp Exits.plain.name #[] 1)
  for name in [(.str .base "none" : Name), Exits.plain.name] do
    match Fragment.emitter Exits.env name #[] with
    | .error e => IO.println s!"error: {e}"
    | .ok _ => IO.println "emitter"

/-! ## Misuses

A block left open, an instruction emitted with no block open, and an instruction with a
successor, which a fragment of Core's shape has none of. -/

/-- info: error: the fragment ends with block entry.0 open -/
#guard_msgs in
#eval showFragment <|
  Fragment.build [Base.Int] [[Base.Int]] fun _ _ => pure ()

/-- info: error: instruction %1 emitted with no block open -/
#guard_msgs in
#eval showFragment <|
  Fragment.build [Base.Int] [[Base.Int]] fun n ok => do
    Base.jump (ok.bind n)
    let _ ← Core.Vocab.add n n

/-- info: error: an instruction of the fragment has successors -/
#guard_msgs in
#eval showFragment <|
  Fragment.buildRaw #[Base.Int] 1 fun args exits => do
    let r ← Build.emitApply (.str .base "r") Base.Int Core.Vocab.neg.ref args
      (exits.map (Build.Raw.goto ·))
    exits.forM fun exit => Build.Raw.jump (Build.Raw.goto exit #[r])

/-! A body that binds too few of its operands and exits does not elaborate. -/

/--
error: invalid `do` notation, expected type is not a monad application
  OfVals C (OfTargets C (BuildM C Unit Unit) [[Base.Int]]) []
You can use the `do` notation in pure code by writing `Id.run do` instead of `do`, where `Id` is the identity monad.
-/
#guard_msgs in
example : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [Base.Int] [[Base.Int]] fun n => do
    let _ ← Core.Vocab.add n n

/-! ## Applying a function

`Fragment.applyFunction` inlines a function at its arguments, each return a jump to the block
open on return.  It refuses a function that does not match its application, in its parameters'
count or its return type, one with no entry, and one that returns other than by a jump: by a
terminator of one target that is not `base.jump`, or by one of several targets, a branch. -/

/-- A function of the integer `x`, its blocks `blocks`. -/
private def applied (blocks : Array (Block C Unit)) : Func C Unit :=
  { name := .str .base "applied", params := #[⟨⟨0⟩, Base.Int⟩], retType := Base.Int, blocks
    names := #[.str .base "x", .str .base "c"], info := () }

/-- The entry of `applied`, its instructions `instrs`, ended by `term`. -/
private def appliedEntry (instrs : Array (Instruction C Unit)) (term : Terminator C Unit) :
    Block C Unit :=
  { label := lbl "entry", params := #[⟨⟨0⟩, Base.Int⟩], instrs, term, info := () }

/-- The fragment of an operation on an integer that applies `fn` to it, `count` times over as
the arguments, at the result type `t`. -/
private def applying (fn : Func C Unit) (count : Nat := 1) (t : TypeExpr C := Base.Int) :
    Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [Base.Int] [[t]] fun n ok => do
    Base.jump (ok.bind (← Fragment.applyFunction fn (.replicate count n.id) t))

/-- `x` returned. -/
private def returning : Func C Unit := applied #[appliedEntry #[] (.jump () ⟨Label.exit, #[⟨0⟩]⟩)]

/--
info: exits: [.exit#0]
  ^.entry#0(.a):
    .base.jump ^.bb#0/1
  ^.bb#0(.v):
    .base.jump ^.exit#0/1
-/
#guard_msgs in
#eval showFragment (applying returning)

/--
info: error: the applied function does not match its application
error: the applied function does not match its application
error: the applied function has no entry
error: a return of the applied function is not a jump; block bb.0 opened while block entry.0 is open
error: a return of the applied function is not a jump; block bb.0 opened while block entry.0 is open
-/
#guard_msgs in
#eval do
  showFragment (applying returning (count := 2))
  showFragment (applying returning (t := Base.Bool))
  showFragment (applying (applied #[]))
  showFragment (applying (applied #[appliedEntry #[]
    (.apply () Base.unreachable.ref ⟨#[], rfl⟩ #[] #[⟨Label.exit, #[⟨0⟩]⟩] #[])]))
  showFragment (applying (applied #[appliedEntry #[.const () ⟨⟨1⟩, Base.Bool⟩ (.bool true)]
    (.branch () ⟨1⟩ ⟨Label.exit, #[⟨0⟩]⟩ ⟨Label.exit, #[⟨0⟩]⟩)]))

/-! ## Straight-line code

An initializer's instructions are read off one open block, which the action must not close. -/

/-- The names of the values straight-line code defines, and of the one it returns. -/
private def showStraight (code : Except String (Build.Straight C ValId)) : IO Unit :=
  match code with
  | .error e => IO.println s!"error: {e}"
  | .ok code =>
    IO.println s!"{code.names.toList.map (·.escaped)}, {code.instrs.size} instructions, \
      %{code.value.id}"

/-- info: [.zero, .boxed], 2 instructions, %1 -/
#guard_msgs in
#eval showStraight <| Build.straight do
  let zero ← int (.str .base "zero") 0
  let% boxed ← CoreRes.Value.integer zero
  return boxed.id

/-- info: error: the code closes its block -/
#guard_msgs in
#eval showStraight <| Build.straight do
  let zero ← int (.str .base "zero") 0
  Base.unreachable
  return zero.id

end Strata.Dyn.FragmentBuildTest
