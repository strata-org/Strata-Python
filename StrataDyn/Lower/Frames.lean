/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
public import StrataDyn.Lower.Shape
public import StrataDyn.Lower.State
public import StrataDyn.Core.Heap
public import Std.Data.HashSet
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# What a body keeps, checked at its exits

A Core-shaped target asks of the module the lowering writes (`Lower.Table.frames`, `lower`) what
its policy says of its state (`policyFrames`):

* a function with a body and a `writes` frame written empty (`Func.IsCheckedBody`) keeps every
  field of each object allocated where it started and each global: each of its exits checks it,
  `core.kept`;
* a function with a body and no frame that may raise the allocation counter (`raisesCounter`),
  that a function of the module calls by a code constant keeps each frozen field of those objects
  (`Core.Policy.Object.frozen`) and each frozen global: each of its exits checks it,
  `core.keptFrozen`.  Only a caller relies on that, so a body that no function calls checks
  nothing.  Both checks also hold the counter not below where the body started: with the frozen
  fields and globals, the target's world law.

`lower` ends each block that leaves such a body by a jump to its exit with the check, annotated
as the jump: the source code that transfers there; another edge to the exit goes through a block
of its own that holds the check (`Lower.checkExits`).  The threading of the heap writes each out
over the maps of the fields and the globals as it reads them where the function starts, and
states it after each call of the body, where every exit of the body checks it
(`Lower.Stage.thread`, `StrataDyn/Lower/Thread.lean`); it refuses a write of a frozen global
(`Core.Policy.Global.frozen`), which nothing changes and no frame states.
-/

namespace Strata.Dyn.Lower

public section

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env] {α : Type}

/-- Whether a function of `m`, a module Thread has not yet threaded, may raise the allocation
counter: it has no body, makes an object or havocs the state, or calls a function that
may. -/
def raisesCounter (m : Module.Raw env α) : Name → Bool :=
  let policy := Core.Target.policy env
  let makes (name : Name) : Bool :=
    name == Core.Vocab.havocState.name ||
      match policy.heapOp? name with
      | some (_, .new) => true
      | _ => false
  -- A mark for a function that raises the counter itself.
  let raises := throughCalls m fun fn => if fn.extern || fn.applies makes then #[()] else #[]
  fun f => !(raises.getD f #[]).isEmpty

/-- Whether `name` writes a global the target's policy freezes, which nothing may change. -/
def writesFrozen (name : Name) : Bool :=
  let policy := Core.Target.policy env
  policy.globals.any fun g => g.frozen && name == policy.varSetName g

/-- Whether every block of `fn`'s body that leaves it does so by a jump to its exit, where its
check of what it keeps goes, not by an arm of a branch. -/
def exitsByJump (fn : Func env α) : Bool :=
  fn.blocks.all fun b =>
    b.term.plain? matches some (.jump _) || !b.term.succs.any (·.label == Label.exit)

/-- What each call in `fn` calls, in its body and its regions (`Instruction.callTarget?`); a code
constant held and never called is none of them. -/
def calledIn (fn : Func env α) : List CallTarget :=
  let codes := fn.codes
  fn.allBlocks.flatMap (·.instrs.toList.filterMap (·.callTarget? codes))

/-- The first instruction of `blocks` that applies an operation and that `p` holds of, given its
block and its position there, with where, and the operation. -/
def firstWhere (blocks : List (Block env α)) (p : Block env α → Nat → Instruction env α → Bool) :
    Option (Point × Name) :=
  blocks.findSome? fun b => b.instrs.zipIdx.findSome? fun
    | (i@(.apply _ _ r ..), k) => if p b k i then some (⟨b.label, k⟩, r.name) else none
    | (.const .., _) => none

/-- The first operation `p` holds of that an instruction of `blocks` applies, if one does, with
where: the block and the instruction's position in it. -/
def firstIn (blocks : List (Block env α)) (p : Name → Bool) : Option (Point × Name) :=
  firstWhere blocks fun _ _ i => i.applies p

/-- `firstIn` the blocks of `fn`: its body's, its contract's and a region's of either. -/
def firstApplied (fn : Func env α) (p : Name → Bool) : Option (Point × Name) :=
  firstIn fn.allBlocks p

/-- The check at an exit of a body whose `writes` frame is written empty: `core.kept`. -/
def keptCheck : ExitCheck env :=
  { op := Core.Vocab.kept.ref (e := env), typeArgs := ⟨#[], rfl⟩, result := Base.Unit }

/-- The check at an exit of a body without a frame that keeps the frozen fields:
`core.keptFrozen`. -/
private def keptFrozenCheck : ExitCheck env :=
  { op := Core.Vocab.keptFrozen.ref (e := env), typeArgs := ⟨#[], rfl⟩, result := Base.Unit }

/-- What the target's policy asks of `m`, the module the lowering wrote (`Lower.Table.frames`):
by function, the check at its exits: `core.kept` for a function with a body and a `writes` frame
written empty, and `core.keptFrozen` for one without a frame that may raise the counter, that a
function of `m` calls by a code constant. `checkExits` puts either check on every exit edge. -/
def policyFrames (m : Module.Raw env α) : Std.HashMap Name (ExitCheck env) :=
  let raises := raisesCounter m
  -- The functions a function of the module calls by a code constant.
  let called : Std.HashSet Name := m.funcs.foldl (init := {}) fun s fn =>
    (calledIn fn).foldl (fun s t => (t.callee?.map s.insert).getD s) s
  m.funcs.foldl (init := {}) fun acc fn =>
    if decide fn.IsCheckedBody then acc.insert fn.name keptCheck
    else if !fn.extern && fn.contract.writes.isNone && raises fn.name && called.contains fn.name then
      acc.insert fn.name keptFrozenCheck
    else acc

end

end Strata.Dyn.Lower
