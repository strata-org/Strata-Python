/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Residuals
import StrataDyn.Env.WF
-- The reader, the pass and the engine run as compiled code below.
meta import StrataDynTest.Lower.Residuals
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Lowering residual modules by the fragment table

The three residual modules of `StrataDynTest/Lower/Residuals.lean` are read, lowered by `table`
into the generated `CoreRes` and printed; the result has no instruction with successors, and is
not approximate.  Then source and target run on the grid and must agree on every input.
-/

namespace Strata.Dyn.LowerTest

open Strata.Dyn.ToyCore (nm)

/-- Read `text`, lower it, print the result, and compare both on the grid. -/
private def check (text : String) (f : List String) : IO Unit := do
  match ← Module.read Res.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match lower table (Lower.Stage.of m) with
    | .error e => IO.println (toString e)
    | .ok s =>
      IO.println (toString s.module)
      -- Established by the pass; decided here so the golden shows it.
      IO.println s!"no successors: {decide (NoSuccessors s.module.raw)}"
      IO.println s!"approximate: {s.approximate}"
      agreement m (nm f) s

/-! ## `gcd`: a loop with a join, the nonzero fact checked -/

/--
info: module gcd {
  func @gcd.gcd(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^pre.0()
    pre.0():
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %zero.0 : core.Value = core.integer(0)
      %x.0 : base.Int = core.getInteger_value(%b.1)
      %x.1 : base.Int = core.getInteger_value(%zero.0)
      %ne.0 : base.Bool = core.ne(%x.0, %x.1)
      branch(%ne.0) ^body.0() ^normal.0()
    body.0():
      %x.2 : base.Int = core.getInteger_value(%a.1)
      %x.3 : base.Int = core.getInteger_value(%b.1)
      %nonzero.0 : base.Bool = core.ne(%x.3, 0)
      %u.0 : base.Unit = core.assertFault(%nonzero.0)
      %m.0 : base.Int = core.mod(%x.2, %x.3)
      %neg.0 : base.Bool = core.lt(%x.3, 0)
      %nonexact.0 : base.Bool = core.ne(%m.0, 0)
      %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
      %shifted.0 : base.Int = core.add(%m.0, %x.3)
      %r.0 : core.Value = core.integer(%m.0)
      %r.1 : core.Value = core.integer(%shifted.0)
      branch(%fix.0) ^lower.0(%r.1) ^lower.0(%r.0)
    lower.0(%t.0 : core.Value):
      jump ^latch.0(%b.1, %t.0)
    latch.0(%a.2 : core.Value, %b.2 : core.Value):
      jump ^head.0(%a.2, %b.2)
    normal.0():
      %k.0 : core.Completion = core.completionNormal
      jump ^done.0(%k.0)
    done.0(%k.1 : core.Completion):
      core.Completion.case(%k.1) ^after.0() ^dead.0() ^dead.1() ^dead.2() ^dead.3()
    after.0():
      %k.2 : core.Completion = core.completionReturn(%a.1)
      jump ^post.0(%k.2)
    dead.0(%v.0 : core.Value):
      unreachable
    dead.1(%e.0 : core.Value):
      unreachable
    dead.2():
      unreachable
    dead.3():
      unreachable
    post.0(%k.3 : core.Completion):
      core.Completion.case(%k.3) ^dead.4() ^ret.0() ^raise.0() ^dead.5() ^dead.6()
    dead.4():
      unreachable
    ret.0(%v.1 : core.Value):
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.1)
      ret(%ok.0)
    raise.0(%e.1 : core.Value):
      %err.0 : base.Except(core.Value, core.Value) = base.error[core.Value, core.Value](%e.1)
      ret(%err.0)
    dead.5():
      unreachable
    dead.6():
      unreachable
  }
}

no successors: true
approximate: false
agree on 110 inputs
-/
#guard_msgs in
#eval check gcd ["gcd", "gcd"]

/-! ## `unguarded_mod`: a raising operation whose exit carries a payload -/

/--
info: module unguarded_mod {
  func @unguarded_mod.unguarded_mod(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^body.0()
    body.0():
      %x.0 : base.Int = core.getInteger_value(%a.0)
      %x.1 : base.Int = core.getInteger_value(%b.0)
      %nonzero.0 : base.Bool = core.ne(%x.1, 0)
      %exc.1 : core.Value = core.exceptional
      branch(%nonzero.0) ^lower.1() ^propagate.0(%exc.1)
    lower.1():
      %m.0 : base.Int = core.mod(%x.0, %x.1)
      %neg.0 : base.Bool = core.lt(%x.1, 0)
      %nonexact.0 : base.Bool = core.ne(%m.0, 0)
      %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
      %shifted.0 : base.Int = core.add(%m.0, %x.1)
      %r.1 : core.Value = core.integer(%m.0)
      %r.2 : core.Value = core.integer(%shifted.0)
      branch(%fix.0) ^lower.0(%r.2) ^lower.0(%r.1)
    lower.0(%r.0 : core.Value):
      %k.0 : core.Completion = core.completionReturn(%r.0)
      jump ^post.0(%k.0)
    propagate.0(%exc.0 : core.Value):
      %k.1 : core.Completion = core.completionRaise(%exc.0)
      jump ^post.0(%k.1)
    post.0(%k.2 : core.Completion):
      core.Completion.case(%k.2) ^dead.0() ^ret.0() ^raise.0() ^dead.1() ^dead.2()
    dead.0():
      unreachable
    ret.0(%v.0 : core.Value):
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
    raise.0(%e.0 : core.Value):
      %err.0 : base.Except(core.Value, core.Value) = base.error[core.Value, core.Value](%e.0)
      ret(%err.0)
    dead.1():
      unreachable
    dead.2():
      unreachable
  }
}

no successors: true
approximate: false
agree on 110 inputs
-/
#guard_msgs in
#eval check unguardedMod ["unguarded_mod", "unguarded_mod"]

/-! ## `guarded_mod`: the raising operation behind a guard, so the exceptional exit is dead -/

/--
info: module guarded_mod {
  func @guarded_mod.guarded_mod(%a.0 : core.Value, %b.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^body.0()
    body.0():
      %zero.0 : core.Value = core.integer(0)
      %x.0 : base.Int = core.getInteger_value(%b.0)
      %x.1 : base.Int = core.getInteger_value(%zero.0)
      %ne.0 : base.Bool = core.ne(%x.0, %x.1)
      branch(%ne.0) ^then.0() ^else.0()
    then.0():
      %x.2 : base.Int = core.getInteger_value(%a.0)
      %x.3 : base.Int = core.getInteger_value(%b.0)
      %nonzero.0 : base.Bool = core.ne(%x.3, 0)
      %exc.1 : core.Value = core.exceptional
      branch(%nonzero.0) ^lower.1() ^propagate.0(%exc.1)
    lower.1():
      %m.0 : base.Int = core.mod(%x.2, %x.3)
      %neg.0 : base.Bool = core.lt(%x.3, 0)
      %nonexact.0 : base.Bool = core.ne(%m.0, 0)
      %fix.0 : base.Bool = core.boolAnd(%neg.0, %nonexact.0)
      %shifted.0 : base.Int = core.add(%m.0, %x.3)
      %r.1 : core.Value = core.integer(%m.0)
      %r.2 : core.Value = core.integer(%shifted.0)
      branch(%fix.0) ^lower.0(%r.2) ^lower.0(%r.1)
    lower.0(%r.0 : core.Value):
      %k.0 : core.Completion = core.completionReturn(%r.0)
      jump ^post.0(%k.0)
    else.0():
      %zero.1 : core.Value = core.integer(0)
      %k.1 : core.Completion = core.completionReturn(%zero.1)
      jump ^post.0(%k.1)
    propagate.0(%exc.0 : core.Value):
      %k.2 : core.Completion = core.completionRaise(%exc.0)
      jump ^post.0(%k.2)
    post.0(%k.3 : core.Completion):
      core.Completion.case(%k.3) ^dead.0() ^ret.0() ^raise.0() ^dead.1() ^dead.2()
    dead.0():
      unreachable
    ret.0(%v.0 : core.Value):
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
    raise.0(%e.0 : core.Value):
      %err.0 : base.Except(core.Value, core.Value) = base.error[core.Value, core.Value](%e.0)
      ret(%err.0)
    dead.1():
      unreachable
    dead.2():
      unreachable
  }
}

no successors: true
approximate: false
agree on 110 inputs
-/
#guard_msgs in
#eval check guardedMod ["guarded_mod", "guarded_mod"]

/-! ## Refusals

Each refused for its reason, compared structurally, beside an accepted twin that differs in the
one feature: a table that fails on an operation or a terminator, has no image of a type, gives a
fragment an exit too many, an operand too few or one of another type, no entry or a result of
another type, or marks the state at the call by other than straight-line code; and a module with
a ghost. -/

/-- `table`, but that the operation `name`'s fragment is `f`. -/
private def withOp (name : Name) (f : Except Fragment.Error (Fragment.Shaped C)) : Lower.Table S C :=
  { table with
    insn := fun i =>
      match i with
      | .apply _ _ r _ _ _ _ => if r.name == name then f else table.insn i
      | .const .. => table.insn i }

/-- `res.intNe`'s fragment with `operands` operands and `exits` exits, delivering `true`. -/
private def intNeShaped (operands : List (TypeExpr C)) (exits : Nat) :
    Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.buildRaw operands.toArray exits fun _ ls => do
    Build.Raw.jump (Build.Raw.goto ls[0]! #[(← Emit.bool (.str .base "t") true).id])

/-- What `lower` makes of `text` by `tbl`. -/
private def lowered (tbl : Lower.Table S C) (text : String := gcd) :
    IO (Except (Lower.Located Lower.Reason) (Lower.Stage C Info NoSuccessors)) := do
  match ← Module.read Res.env text "t.dyn" with
  | .error e => throw (.userError s!"does not read: {e}")
  | .ok m => return lower tbl (Lower.Stage.of m)

/-- Fail unless `refused` is refused for a reason `reason` holds of, printing the refusal, and
`twin` lowers. -/
private def twins (refused twin : IO (Except (Lower.Located Lower.Reason) (Lower.Stage C Info NoSuccessors)))
    (reason : Lower.Reason → Bool) : IO Unit := do
  match ← refused with
  | .error e =>
    unless reason e.reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | .ok _ => throw (.userError "not refused")
  match ← twin with
  | .ok _ => pure ()
  | .error e => throw (.userError s!"the twin is refused: {e}")

/--
info: .gcd.gcd:.head#0:2: the table has no fragment of .res.intNe: .res.intNe is not covered
.gcd.gcd:.head#0:2: the fragment of .res.intNe has 2 exits for 0 successors
.gcd.gcd:.head#0:2: the fragment of .res.intNe takes 1 operands, the operation 2
.gcd.gcd:.normal#0:0: the fragment of .res.completionNormal has no entry block
-/
#guard_msgs in
#eval do
  let good := lowered (withOp Res.intNe.name (intNeShaped [CoreRes.Value, CoreRes.Value] 1))
  twins (lowered (withOp Res.intNe.name (.error (.uncovered Res.intNe.name)))) good (· matches .fragment _ _)
  twins (lowered (withOp Res.intNe.name (intNeShaped [CoreRes.Value, CoreRes.Value] 2))) good
    (· matches .exits _ 2 0)
  twins (lowered (withOp Res.intNe.name (intNeShaped [CoreRes.Value] 1))) good
    (· matches .operands _ 1 2)
  twins (lowered (withOp (nm ["res", "completionNormal"])
      (Fragment.shaped? { blocks := #[], exits := #[⟨.str .base "x"⟩], names := #[] })))
    (lowered table) (· matches .noEntry _)

-- A fragment with a formal nothing reads, of another type than the operand it is bound to:
-- placing erases the formal, so the check of the output does not see it, and `lower` refuses the
-- fragment by the operand's type; its twin, of the operands' types, lowers.
/--
info: .gcd.gcd:.head#0:2: the fragment of .res.intNe takes its operand 1 at type .base.Bool, the operation one of type .core.Value
-/
#guard_msgs in
#eval twins (lowered (withOp Res.intNe.name (intNeShaped [CoreRes.Value, Base.Bool] 1)))
  (lowered (withOp Res.intNe.name (intNeShaped [CoreRes.Value, CoreRes.Value] 1)))
  (· == .operandType Res.intNe.name 1 (Base.Bool : TypeExpr C).toRaw
    (CoreRes.Value : TypeExpr C).toRaw)

-- A fragment that forgets its exit and returns from the function it lands in would skip the
-- caller's rest, the loop and its checks: it is refused where it is made, so `lower` refuses the
-- operation for that reason; the table's own fragment lowers.
/--
info: .gcd.gcd:.head#0:2: the table has no fragment of .res.intNe: the graph is not closed: it defines a value or a label twice, uses a value it does not define, names a label that is neither its own block nor its exit, or returns from the function it lands in
-/
#guard_msgs in
#eval twins
  (lowered (withOp Res.intNe.name (Fragment.buildRaw #[CoreRes.Value, CoreRes.Value] 1
    fun _ _ => do Build.Raw.ret (← Emit.bool (.str .base "t") true).id)))
  (lowered table) (· == .fragment Res.intNe.name .notClosed)

-- A table with no image of a type, or no fragment of a terminator.
/--
info: .gcd.gcd: the table has no image of a type: the image of a type is not a type of the target
.gcd.gcd:.entry#0:0: the table has no fragment of .base.jump: .base.jump is not covered
-/
#guard_msgs in
#eval do
  twins (lowered { table with type := fun _ => .error .imageIllFormed }) (lowered table)
    (· matches .type _)
  twins (lowered { table with term := fun _ => .error (.uncovered (nm ["base", "jump"])) }) (lowered table)
    (· matches .fragment _ _)

/-- A module with a ghost beside a function, or the function alone. -/
private def ghostly (ghost : Bool) : String := s!"module ghostly \{{if ghost then "
  ghost @g : base.Int = {
    init.0():
      ret(0)
  }" else ""}
  func @f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- info: .ghostly: ghosts are not lowered -/
#guard_msgs in
#eval twins (lowered table (ghostly true)) (lowered table (ghostly false)) (· matches .ghosts)

/-! ## A fragment that delivers its operand

A straight-line fragment may deliver one of its operands: the operation's result is then that
operand in every use, and so through a chain of them, in whatever order the blocks come. -/

/-- `res.intMod` as the identity on its first operand. -/
private def identity : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[CoreRes.Value]] fun lhs _ ok => do
    Base.jump (ok.bind lhs)

/--
info: module t {
  func @t.f(%x.0 : core.Value, %y.0 : core.Value) -> core.Value {
    entry.0(%x.0 : core.Value, %y.0 : core.Value):
      ret(%x.0)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  match ← lowered (withOp Res.intMod.name identity) "module t {
  func @t.f(%x.0 : res.Value, %y.0 : res.Value) -> res.Value {
    entry.0(%x.0 : res.Value, %y.0 : res.Value):
      %a.0 : res.Value = res.intMod(%x.0, %y.0)
      %b.0 : res.Value = res.intMod(%a.0, %y.0)
      ret(%b.0)
  }
}" with
  | .ok s => IO.println s.module
  | .error e => IO.println e

/-! A fragment whose exit delivers a value one of its regions defines is not straight-line: the
value is out of scope at the exit, which inlining drops with the jump, so that where nothing
uses the result the lowered function would be well formed and run on past what the source
cannot.  Spliced, the jump's use of it leaves the lowered function not well formed; its twin,
delivering a constant of the same type defined in the fragment's own block, is inlined. -/

/-- `res.intNe` as a universal, `core.forallInt`, whose region returns a constant `true`, and
then a constant `true` of its own block, delivering that or, if `inner`, the region's. -/
private def universal (inner : Bool) : Except Fragment.Error (Fragment.Shaped C) := do
  let f ← Fragment.buildRaw #[CoreRes.Value, CoreRes.Value] 1 fun _ ls => do
    discard <| Core.Vocab.forallInt fun (_ : Val C Base.Int) done => do
      Base.jump (done.bind (← Emit.bool (.str .base "inner") true))
    Build.Raw.jump (Build.Raw.goto ls[0]! #[(← Emit.bool (.str .base "outer") true).id])
  let (true, some b, some exit) := (inner, f.val.blocks[0]?, f.val.exits[0]?) | return f
  let some t := (Instruction.nestedBlocksList b.instrs.toList).findSome? (·.instrs[0]?.map (·.result.id))
    | return f
  Fragment.shaped? { f.val with blocks := #[{ b with term := .jump () ⟨exit, #[t]⟩ }] }

/-- `res.intNe` as a constant `true` of its own block, delivered by a jump that carries, if
`region`, a region returning `true`. -/
private def exitCarrying (region : Bool) : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.buildRaw #[CoreRes.Value, CoreRes.Value] 1 fun _ ls => do
    let outer ← Emit.bool (.str .base "outer") true
    Build.terminate (Base.jump.ref (e := C)) (succs := #[Build.Raw.goto ls[0]! #[outer.id]])
      (regions := if region then #[Build.region #[] do Build.Raw.ret (← Emit.bool (.str .base "inner") true).id]
        else #[])

/-- A function that applies `res.intNe` to its operands and returns its first, using nothing of
the result: no later use of it is out of scope, inlined. -/
private def notEqual := "module t {
  func @t.f(%x.0 : res.Value, %y.0 : res.Value) -> res.Value {
    entry.0(%x.0 : res.Value, %y.0 : res.Value):
      %a.0 : base.Bool = res.intNe(%x.0, %y.0)
      ret(%x.0)
  }
}"

/--
info: .t: the result is not well formed: .t.f
module t {
  func @t.f(%x.0 : core.Value, %y.0 : core.Value) -> core.Value {
    entry.0(%x.0 : core.Value, %y.0 : core.Value):
      %a.0 : base.Bool = const true
      ret(%x.0)
  }
}

.t: the result is not well formed: .t.f
module t {
  func @t.f(%x.0 : core.Value, %y.0 : core.Value) -> core.Value {
    entry.0(%x.0 : core.Value, %y.0 : core.Value):
      %forallInt.0 : base.Bool = core.forallInt {
        lower.0(%index.0 : base.Int):
          ret(true)
      }
      %a.0 : base.Bool = const true
      ret(%x.0)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  -- A jump that carries a region is no straight exit either: spliced, and refused; its twin
  -- without the region is inlined.
  twins (lowered (withOp Res.intNe.name (exitCarrying true)) notEqual)
    (lowered (withOp Res.intNe.name (exitCarrying false)) notEqual) (· matches .illFormed _)
  match ← lowered (withOp Res.intNe.name (exitCarrying false)) notEqual with
  | .ok s => IO.println s.module
  | .error e => IO.println e
  twins (lowered (withOp Res.intNe.name (universal true)) notEqual)
    (lowered (withOp Res.intNe.name (universal false)) notEqual) (· matches .illFormed _)
  match ← lowered (withOp Res.intNe.name (universal false)) notEqual with
  | .ok s => IO.println s.module
  | .error e => IO.println e

/-! ## What a straight-line fragment delivers

Inlining a straight-line fragment drops its jump to the exit, so what it delivers is checked
against the operation's mapped result type there: `res.intNe`, of a Boolean, given a fragment
that delivers the integer `1`, is refused whether the function branches on the result (`gcd`) or
uses nothing of it (`notEqual`); the test table's twin lowers both. -/

/-- `res.intNe`'s fragment delivering the integer `1`. -/
private def intNeInteger : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[Base.Int]] fun _ _ ok => do
    Base.jump (ok.bind (← Emit.int (.str .base "x") 1))

/--
info: .gcd.gcd:.head#0:2: the fragment of .res.intNe delivers a value of type .base.Int for one of type .base.Bool
.t.f:.entry#0:0: the fragment of .res.intNe delivers a value of type .base.Int for one of type .base.Bool
-/
#guard_msgs in
#eval show IO Unit from do
  let wrong : Lower.Reason :=
    .resultType Res.intNe.name (Base.Int : TypeExpr C).toRaw (Base.Bool : TypeExpr C).toRaw
  for text in [gcd, notEqual] do
    twins (lowered (withOp Res.intNe.name intNeInteger) text) (lowered table text) (· == wrong)

/-! ## A loop invariant changes no state

A loop invariant's region is lowered by the same table, and its lowering may not write: given a
fragment of `res.intNe` that havocs the state, `gcd` with an invariant that applies it at its head
is refused, and with the test table's fragment it lowers. -/

/-- `gcd` with the invariant that `a` is not `1` at its head. -/
private def notOneAtHead : String :=
  gcd.replace "    head.0(%a.1 : res.Value, %b.1 : res.Value):\n"
    "    head.0(%a.1 : res.Value, %b.1 : res.Value):
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %one.0 : res.Value = res.intLit(1)
          %ne.1 : base.Bool = res.intNe(%a.1, %one.0)
          ret(%ne.1)
      }
"

/-- `res.intNe`'s fragment that havocs the state and delivers `true`. -/
private def intNeWriting : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[Base.Bool]] fun _ _ ok => do
    discard <| Build.named "state" Core.Vocab.havocState
    Base.jump (ok.bind (← Emit.bool (.str .base "t") true))

/--
info: .gcd.gcd:.head#0:0: a loop invariant's region, lowered, applies .core.havocState, which writes
-/
#guard_msgs in
#eval twins (lowered (withOp Res.intNe.name intNeWriting) notOneAtHead) (lowered table notOneAtHead)
  (· == .invariantWrites Core.Vocab.havocState.name)

/-! A clause's fragment that writes is refused where it is placed, even where the lowering then
drops it as unreached, after a `base.old` whose region never returns; its twin, the fragment that
writes nothing, converts. -/

/-- An extern whose free `ensures` clause applies `res.intNe` after a `base.old` whose region is
`unreachable`, so that nothing after it is reached. -/
private def clauseAfterOld : String := "module olds {
  extern func @f(%x.0 : res.Value) -> res.Value
    free ensures {
      post.0(%r.0 : res.Value):
        %o.0 : base.Bool = base.old[base.Int, base.Bool] ^fail.0() {
          old.0():
            unreachable
        }
        %n.0 : base.Bool = res.intNe(%r.0, %x.0)
        ret(%n.0)
      fail.0(%exc.0 : base.Int):
        unreachable
    }
}"

/--
info: .f:.post#0:1: a clause's region applies .res.intNe, whose lowering writes
-/
#guard_msgs in
#eval twins (lowered (withOp Res.intNe.name intNeWriting) clauseAfterOld) (lowered table clauseAfterOld)
  (· == .clauseWrites Res.intNe.name)

/-! ## The state at the call

A `base.old` in an `ensures` clause is inlined between the marks of the state at the call: the
table's `callState`, then the region, then `atCall` of what it returns.  A mark the table makes
approximate makes the stage approximate; one that is not straight-line is refused.  Each mark is
inlined by the rule of an operation's straight-line fragment: a reading that forwards its operand
has the case read that operand, and one that delivers a value of another type than the region's
`Except` is refused. -/

/-- An extern whose free `ensures` clause is `old(true)`, or `true`. -/
private def withOld (old : Bool) : String :=
  let body := if old then "        %o.0 : base.Bool = base.old[base.Int, base.Bool] ^fail.0() {
          old.0():
            %e.0 : base.Except(base.Int, base.Bool) = base.ok[base.Int, base.Bool](true)
            ret(%e.0)
        }
        ret(%o.0)
      fail.0(%exc.0 : base.Int):
        unreachable"
    else "        ret(true)"
  s!"module olds \{
  extern func @f(%x.0 : base.Int) -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
{body}
    }
}"

/-- The policy's mark of the state at the call, approximate. -/
private def approximateMark : Except Fragment.Error (Fragment.Shaped C) :=
  (Fragment.sameOp Core.Vocab.callState.name #[] 0).map (·.approximating)

/--
info: module olds {
  extern func @f(%x.0 : base.Int) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %old.0 : base.Unit = core.callState
        jump ^old.0()
      old.0():
        %e.0 : base.Except(base.Int, base.Bool) = base.ok[base.Int, base.Bool](true)
        jump ^lower.0(%e.0)
      lower.0(%old.1 : base.Except(base.Int, base.Bool)):
        %old.2 : base.Except(base.Int, base.Bool) = core.atCall[base.Except(base.Int, base.Bool)](%old.1)
        base.Except.case[base.Int, base.Bool](%old.2) ^lower.1() ^fail.0()
      lower.1(%o.0 : base.Bool):
        ret(%o.0)
      fail.0(%exc.0 : base.Int):
        unreachable
    }
}

approximate: false
approximate mark: true
approximate reading: true
-/
#guard_msgs in
#eval show IO Unit from do
  match ← lowered table (withOld true) with
  | .ok s => IO.println s.module; IO.println s!"approximate: {s.approximate}"
  | .error e => IO.println e
  match ← lowered { table with callState := approximateMark } (withOld true) with
  | .ok s => IO.println s!"approximate mark: {s.approximate}"
  | .error e => IO.println e
  let reading (t : TypeExpr C) : Except Fragment.Error (Fragment.Shaped C) :=
    (Fragment.sameOp Core.Vocab.atCall.name #[.ty t] 1).map (·.approximating)
  match ← lowered { table with atCall := reading } (withOld true) with
  | .ok s => IO.println s!"approximate reading: {s.approximate}"
  | .error e => IO.println e

/-- A mark of the state at the call in two blocks, the second jumping to its exit with the unit. -/
private def twoBlockMark : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.buildRaw #[] 1 fun _ ls => do
    let next ← Build.Raw.freshLabel "next"
    Build.Raw.jump (Build.Raw.goto next)
    Build.Raw.startBlock next
    Build.Raw.jump (Build.Raw.goto ls[0]! #[(← Emit.unit (.str .base "marked")).id])

-- A mark that is one block but ends in `unreachable`, not in a jump to its exit, and one that
-- reaches its exit from a second block are refused, each as not straight-line code; the table's
-- own mark lowers.
/--
info: .f:.post#0:0: the table's mark or reading of the state at the call is not one block that jumps to its exit with one value it takes or defines
.f:.post#0:0: the table's mark or reading of the state at the call is not one block that jumps to its exit with one value it takes or defines
-/
#guard_msgs in
#eval do
  twins (lowered { table with callState := Fragment.buildRaw #[] 1 fun _ _ => Lower.unmodelled }
    (withOld true)) (lowered table (withOld true)) (· matches .atCallForm)
  twins (lowered { table with callState := twoBlockMark } (withOld true))
    (lowered table (withOld true)) (· matches .atCallForm)

-- A table that says nothing of the state at the call lowers no `base.old`.
/-- info: .f:.post#0:0: the table has no fragment of .base.old: the table does not say how the state at the call is read, so `base.old` is not lowered -/
#guard_msgs in
#eval twins (lowered { type := table.type, insn := table.insn, term := table.term } (withOld true))
  (lowered table (withOld true)) (· matches .fragment _ .noStateAtCall)

/-- The reading of the state at the call that forwards its operand, and the mark that delivers
the unit and states nothing. -/
private def forwarding : Lower.Table S C :=
  { table with
    atCall := fun t => Fragment.build [t] [[t]] fun x ok => Base.jump (ok.bind x)
    callState := Fragment.build [] [[Base.Unit]] fun ok => do
      Base.jump (ok.bind (← Emit.unit (.str .base "marked"))) }

/--
info: module olds {
  extern func @f(%x.0 : base.Int) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %old.0 : base.Unit = const unit
        jump ^old.0()
      old.0():
        %e.0 : base.Except(base.Int, base.Bool) = base.ok[base.Int, base.Bool](true)
        jump ^lower.0(%e.0)
      lower.0(%old.1 : base.Except(base.Int, base.Bool)):
        base.Except.case[base.Int, base.Bool](%old.1) ^lower.1() ^fail.0()
      lower.1(%o.0 : base.Bool):
        ret(%o.0)
      fail.0(%exc.0 : base.Int):
        unreachable
    }
}

.f:.post#0:0: the fragment of .base.old delivers a value of type .base.Bool for one of type .base.Except(.base.Int, .base.Bool)
-/
#guard_msgs in
#eval show IO Unit from do
  match ← lowered forwarding (withOld true) with
  | .ok s => IO.println s.module
  | .error e => IO.println e
  let boolean : Lower.Table S C := { forwarding with
    atCall := fun t => Fragment.build [t] [[Base.Bool]] fun _ ok => do
      Base.jump (ok.bind (← Emit.bool (.str .base "b") true)) }
  let wrong : Lower.Reason := .resultType (Base.old.ref (e := Res.env)).name
    (Base.Bool : TypeExpr C).toRaw (Base.Except Base.Int Base.Bool : TypeExpr C).toRaw
  twins (lowered boolean (withOld true)) (lowered forwarding (withOld true)) (· == wrong)

end Strata.Dyn.LowerTest
