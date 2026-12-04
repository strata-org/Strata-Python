/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Uses
public import StrataDyn.Shape
public import StrataDyn.Core.Heap
public import Std.Data.HashMap
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The state variables a module uses

A Core-shaped module holds its state in **state variables** (`Core.Policy.stateVars`,
`StrataDyn/Core/Heap.lean`): the globals of its policy and, once its heap is threaded, the
allocation counter and one map per field.  Each is read by `core.varGet_x` and written by
`core.varSet_x`.  The conversion to Core (`StrataDyn/Lower/Convert.lean`) makes each a Core local,
a parameter of the procedures that use it, so it needs to know which function uses which.

`Lower.stateUse` says so: the state variables, and for each function those it reads and those it
writes, itself or through the functions it calls.  A function without a body reads every one and
writes every one that is not frozen, and, if its `writes` frame names only objects of its
parameters (`framed`), no global.

Its two theorems stay beside the iteration they are about, so that a consumer reads them with no
`import all`: an invariant of every step holds after it (`untilStable_inv`), and it stays within a
list every step stays within (`untilStable_sublist`).
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- Whether an instruction of `fn`, in its body or its contract, applies an operation that
`p` holds of. -/
def Func.applies (fn : Func env α) (p : Name → Bool) : Bool :=
  fn.allBlocks.any fun b => b.instrs.any (·.applies p)

namespace Lower

/-- A state variable of a module, as the conversion to Core takes it: its name, its type, and
the instructions that read and write it. -/
structure StateVar (env : Env Unit) where
  name : String
  type : TypeExpr env
  get : Name
  set : Name

/-- The state variables of a module's environment and, by function, the names of those the
function reads and of those it writes, itself or through the functions it calls. -/
structure StateUse (env : Env Unit) where
  vars : Array (StateVar env) := #[]
  reads : Std.HashMap Name (Array String) := {}
  writes : Std.HashMap Name (Array String) := {}

/-- The state variables the function `f` takes, in the environment's order, each with whether
`f` writes it. -/
def StateUse.params (u : StateUse env) (f : Name) : Array (StateVar env × Bool) :=
  u.vars.filterMap fun v =>
    if (u.writes.getD f #[]).contains v.name then some (v, true)
    else if (u.reads.getD f #[]).contains v.name then some (v, false)
    else none

/-- `xs` with each element of `ys` whose key no element before it has, in order. -/
private def mergeBy {β κ : Type} [BEq κ] (key : β → κ) (xs ys : Array β) : Array β :=
  ys.foldl (fun acc y => if acc.any (key · == key y) then acc else acc.push y) xs

/-- `step` applied to `x` until a round adds nothing, by `size`, or for `fuel` rounds: the
fixpoint of a step that only adds, which as many rounds as it can add reach. -/
def untilStable {β : Type} (size : β → Nat) (step : β → β) : Nat → β → β
  | 0, x => x
  | fuel + 1, x =>
    let y := step x
    if size y == size x then y else untilStable size step fuel y

/-- **An invariant of every step holds after the iteration**: where `P` holds of the start and
every step keeps it, it holds of what `untilStable` returns. -/
theorem untilStable_inv {β : Type} {P : β → Prop} (size : β → Nat) (step : β → β) {x : β}
    (hx : P x) (hstep : ∀ y, P y → P (step y)) : ∀ fuel, P (untilStable size step fuel x)
  | 0 => hx
  | fuel + 1 => by
    simp only [untilStable]
    split
    · exact hstep x hx
    · exact untilStable_inv size step (hstep x hx) hstep fuel

/-- **The iteration stays within `L`**: where the start is a sublist of `L` and every step returns
one, so is what `untilStable` returns. -/
theorem untilStable_sublist {β : Type} {L : List β} (size : List β → Nat)
    (step : List β → List β) {x : List β} (hx : x.Sublist L) (hstep : ∀ y, (step y).Sublist L) :
    ∀ fuel, (untilStable size step fuel x).Sublist L :=
  untilStable_inv (P := (·.Sublist L)) size step hx fun y _ => hstep y

/-- By function of `m`, what `direct` gives it and each function it calls, through any chain
of calls. -/
def throughCalls {β : Type} [BEq β] (m : Module.Raw env α)
    (direct : Func env α → Array β) : Std.HashMap Name (Array β) :=
  let union := mergeBy (β := β) id
  let callees := m.funcs.map fun fn => (fn.name, fn.callees)
  -- Each round adds to a function what its callees have so far, so as many rounds as there
  -- are functions reach every function a chain of calls does.
  let own := m.funcs.foldl (fun sets fn => sets.insert fn.name (direct fn)) {}
  untilStable (fun sets => sets.fold (fun n _ xs => n + xs.size) 0)
    (fun sets => callees.foldl (init := sets) fun sets (f, gs) =>
      sets.insert f (gs.foldl (fun xs g => union xs (sets.getD g #[])) (sets.getD f #[])))
    m.funcs.size own

/-- A `writes` frame as it is read here: the parameters, by position, whose objects it names,
and the tests it is defined under, each a tester applied to a parameter.  A region is defined
only where its assertions hold, and at a call where one of the tests fails the frame states
nothing. -/
structure Frame where
  named : Array Nat
  tests : Array (Name × Nat)

/-- The frame of `fn`, if it has one that can be read: each entry a region of one block without
parameters that returns `core.objLoc` of a parameter or `core.noLoc`, whose other instructions,
none with successors or regions, are the base's literals, testers of the policy's datatypes
applied to parameters and assertions of kind `fault` of those tests.  Each of them is total, so
the region is defined exactly where its assertions hold; any other instruction may fail or have
no value (a code constant of a function whose signature has no tags, a ghost), and then nothing
says where the frame holds.  The testers are the target's (`Core.Target`).  This is the one form
of a frame: the conversion to Core refuses every other (`FramesRead`), so what the write sets
assume of a frame and what a frame is read as cannot differ. -/
def framed [Core.Target env] (fn : Func env α) : Option Frame := do
  let policy := Core.Target.policy env
  let testers : Array Name := policy.primitives.flatMap fun
    | (_, .datatype dt) => dt.ctors.map (policy.testerName ·.name)
    | _ => #[]
  let param (v : ValId) : Option Nat := fn.params.findIdx? (·.id == v)
  -- By region: the parameter whose object it names, if any, and the tests it asserts.
  let entries ← (← fn.contract.writes).mapM fun
    | .cell _ => none
    | .region r => do
      let #[b] := r.blocks | none
      guard b.params.isEmpty
      let some (.jump ⟨exit, #[loc]⟩) := b.term.plain? | none
      guard (exit == Label.exit)
      let step (acc : Std.HashMap ValId (Name × Nat) × Std.HashMap ValId (Option Nat) ×
          Array (Name × Nat)) : Instruction env α → Option _
        | .const _ _ k => match k with
          | .func _ | .ghost _ => none
          | _ => some acc
        | .apply _ d r _ args succs regions => do
          guard (succs.isEmpty && regions.isEmpty)
          let (tests, locs, asserted) := acc
          if testers.contains r.name then
            let #[v] := args | none
            return (tests.insert d.id (r.name, ← param v), locs, asserted)
          else if r.name == Core.Vocab.noLoc.name then
            return (tests, locs.insert d.id none, asserted)
          else if r.name == Core.Vocab.objLoc.name then
            let #[v] := args | none
            return (tests, locs.insert d.id (some (← param v)), asserted)
          else if r.name == Core.AssertKind.fault.insn then
            let #[c] := args | none
            return (tests, locs, asserted.push (← tests[c]?))
          else none
      let (_, locs, asserted) ← b.instrs.foldlM step ({}, {}, #[])
      return (← locs[loc]?, asserted)
  return { named := entries.filterMap (·.1), tests := entries.flatMap (·.2) }

/-- The function has no `writes` frame, or one in the form `framed` reads. -/
@[expose] def FrameRead [Core.Target env] (fn : Func env α) : Prop :=
  fn.contract.writes.isNone ∨ (framed fn).isSome

instance [Core.Target env] (fn : Func env α) : Decidable (FrameRead fn) :=
  inferInstanceAs (Decidable (fn.contract.writes.isNone ∨ (framed fn).isSome))

/-- Every function's frame is in the form `framed` reads, the conversion's boundary: a frame the
conversion does not read is no premise it can state, and the contract semantics reads it all the
same, so a module with one would convert while a call of its extern read the frame unsupported. -/
@[expose] def FramesRead [Core.Target env] (m : Module.Raw env α) : Prop := ∀ fn ∈ m.funcs, FrameRead fn

instance [Core.Target env] (m : Module.Raw env α) : Decidable (FramesRead m) :=
  inferInstanceAs (Decidable (∀ fn ∈ m.funcs, FrameRead fn))

/-- Whether a function without a body keeps the state variable `v`, which it writes otherwise:
`v` is frozen, or a global that no frame names where the function's `writes` frame holds at every
call, with no tests (`always`) (`stateUse`). -/
def externKeeps (policy : Core.Policy) (always : Bool) (v : StateVar env) : Bool :=
  policy.isFrozenVar v.name || (always && policy.globals.any (·.name == v.name))

/-- The state variables of `vars` that `fn` itself reads (`write` false) or writes: those it reads
or writes by their instructions, and, without a body, every one, but the ones a write keeps
(`externKeeps`). -/
def directUse [Core.Target env] (vars : Array (StateVar env)) (write : Bool) (fn : Func env α) :
    Array String :=
  let kept := externKeeps (Core.Target.policy env) ((framed fn).any (·.tests.isEmpty))
  (vars.filter fun v =>
    (fn.extern && !(write && kept v)) ||
      fn.applies (· == if write then v.set else v.get)).map (·.name)

/-- Whether `fn` itself reads and writes no state variable of `vars` (`directUse`). -/
def stateless [Core.Target env] (vars : Array (StateVar env)) (fn : Func env α) : Bool :=
  (directUse vars false fn).isEmpty && (directUse vars true fn).isEmpty

/-- The state variables of the target's policy (`Core.Target`) and what each function of `m`
reads and writes of them.  A
function without a body reads every one, and writes every one but the frozen ones
(`Core.Policy.isFrozenVar`) and, if its `writes` frame can be read (`framed`) and holds at
every call, with no tests, the other globals, which no frame names: it keeps the
counter and the maps of the fields that are not frozen, since it may allocate.  Where the
frame holds only under tests, a call may write the globals where they fail, and what it
keeps where they hold is the threading of the heap's to state after the call.

The map of a frozen field is not written although the function may make objects of the
type.  A frozen field is written only where its object is made, and no run reads a field of
an object before that; so the map the caller has can be taken to hold already, at each
address not yet handed out, what the object made there will hold, and then no call changes
it.  The caller knows nothing of the map at such an address.  The havoc of the state
(`havocState`) leaves those maps alone for the same reason. -/
def stateUse [Core.Target env] (m : Module.Raw env α) :
    Except Core.Policy.Global (StateUse env) := do
  let policy := Core.Target.policy env
  let vars ← policy.stateVars.mapM fun g =>
    match TypeArg.check? env #[] g.type with
    | some ⟨.type, type⟩ =>
      pure { name := g.name, type, get := policy.varGetName g, set := policy.varSetName g }
    | _ => throw g
  return { vars, reads := throughCalls m (directUse vars false)
           writes := throughCalls m (directUse vars true) }

/-- **The state use is closed under calls**: each function's reads and writes hold those it reads
and writes itself (`directUse`) and those of each function it calls.  What `stateUse` computes is
the least such sets, which is precision; that they are closed is what a call needs, so the
conversion checks it of what `stateUse` returned rather than proving the iteration's fixpoint. -/
def StateUse.closed [Core.Target env] (m : Module.Raw env α) (u : StateUse env) : Bool :=
  m.funcs.all fun fn =>
    let holds (sets : Std.HashMap Name (Array String)) (xs : Array String) : Bool :=
      xs.all (sets.getD fn.name #[]).contains
    holds u.reads (directUse u.vars false fn) && holds u.writes (directUse u.vars true fn) &&
      fn.callees.all fun g =>
        holds u.reads (u.reads.getD g #[]) && holds u.writes (u.writes.getD g #[])

end Lower

end

end Strata.Dyn
