/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF

set_option autoImplicit false

/-!
# A stage of the chain from Dyn to Core

The passes that take a module towards Core pass a `Stage` along: the checked module, the proof
of the shape contract the pass that made it establishes, and whether an approximating fragment, a
gap, went into it or into a module it came from, in which case the module is for
verification only and must never feed execution; and whether the module's functions count the
depth of their calls (`Stage.countingDepth`).  The constructor is this module's own: a chain
starts with an exact stage that counts nothing (`Stage.first`), and a pass makes its stage with
`Stage.next`, which keeps the first flag, so no pass that makes its stage so can drop it, and the
second only where the pass says so: the declaration is of the functions the pass that made it
saw, and a function a later pass adds need not count its depth.  The conversion to Core
(`StrataDyn/Lower/Convert.lean`) takes the last one.  A pass that refuses says where and why
(`Located`).

A pass that makes a check a run makes into a loop invariant, which Dyn's engine skips, or the
reverse, marks its stage monitored, and `Stage.next` keeps that flag too: a run of such a stage
is the source's only under a monitor of its loop invariants, such as Core's run, so only an
exact stage, neither approximate nor monitored, feeds a run on Dyn's engine (`Stage.exact`).

A pass that removes code with calls in it, such as the blocks only a gap's path reached, records
them, and `Stage.next` keeps them: a gap stops Core's path where the source's goes on, to those
calls among others, so the record of the gaps a check may depend on counts them
(`Pipeline.toCore`).
-/

namespace Strata.Dyn.Lower

public section

/-- A checked module at one point of the chain of passes, with the proof of the shape contract
`P` the pass that made it establishes, and whether an approximating fragment, a gap, went into
it or into a module it came from: then it is for verification only, and must never
feed execution. -/
structure Stage (env : Env Unit) [base ≼ env] (α : Type) (P : Module.Raw env α → Prop) where
  private mk ::
  module : Module env α
  shape : P module.raw
  approximate : Bool
  /-- Whether the module's functions count the depth of their calls and stop where the source's
  runs stop at a depth limit, as the pass that made them so declares (`Stage.countingDepth`).
  The conversion's checked entry (`Lower.toCoreWith`) refuses a cycle of calls without it: a Core
  procedure recurses without a limit. -/
  countsDepth : Bool := false
  /-- Whether the stage needs a loop-invariant monitor, independently of approximation. -/
  monitored : Bool := false
  /-- The calls a pass removed from this stage's module or one it came from, each a function
  with the functions the removed code held a code constant of. -/
  removed : Array (Name × List Name) := #[]

/-- The first stage of a chain: the module `m`, with the proof of its shape `P`, into which no
approximating fragment went, and whose functions count no depth. -/
def Stage.first {env : Env Unit} [base ≼ env] {α : Type} {P : Module.Raw env α → Prop}
    (m : Module env α) (h : P m.raw) : Stage env α P :=
  { module := m, shape := h, approximate := false, countsDepth := false, monitored := false }

/-- The checked module `m` as the first stage of a chain: exact, of any shape. -/
def Stage.of {env : Env Unit} [base ≼ env] {α : Type} (m : Module env α) :
    Stage env α fun _ => True :=
  .first m trivial

/-- The stage a pass makes of `s`: the module `m`, over the environment and annotation the pass
writes, with the proof of its shape `Q`, approximate if `s` is or if the pass put an
approximating fragment in (`approximating`), monitored if `s` is or if the pass made a check into
a loop invariant or the reverse (`monitoring`), with the removed calls `s` records and those the
pass removed (`removed`), and counting depth if `s` does and the pass says that every function of
`m` still does (`keepsDepth`). -/
def Stage.next {env env' : Env Unit} [base ≼ env] [base ≼ env'] {α β : Type}
    {P : Module.Raw env α → Prop} {Q : Module.Raw env' β → Prop}
    (s : Stage env α P) (m : Module env' β) (h : Q m.raw) (approximating : Bool := false)
    (keepsDepth : Bool := false) (monitoring : Bool := false)
    (removed : Array (Name × List Name) := #[]) : Stage env' β Q :=
  { module := m, shape := h, approximate := s.approximate || approximating
    monitored := s.monitored || monitoring, removed := s.removed ++ removed
    countsDepth := s.countsDepth && keepsDepth }

/-- `s`, declared by the pass that made it to count depth: its module's functions count the depth
of their calls and stop where the source's runs stop at a depth limit, with the error the source
raises there, as Python's `RecursionError`.  Nothing checks the declaration: it is a premise of
every verdict on a module with a cycle of calls (`docs/Dyn.md`, "Dyn programs in Core"). -/
def Stage.countingDepth {env : Env Unit} [base ≼ env] {α : Type} {P : Module.Raw env α → Prop}
    (s : Stage env α P) : Stage env α P :=
  { s with countsDepth := true }

/-- Whether a run of the stage on Dyn's engine is a run of the source: neither approximate nor
monitored. -/
def Stage.exact {env : Env Unit} [base ≼ env] {α : Type} {P : Module.Raw env α → Prop}
    (s : Stage env α P) : Bool :=
  !s.approximate && !s.monitored

/-- `s`, its shape weakened along `h`: the same module, so it keeps the depth declaration too. -/
def Stage.weaken {env : Env Unit} [base ≼ env] {α : Type} {P Q : Module.Raw env α → Prop}
    (s : Stage env α P) (h : ∀ m, P m → Q m) : Stage env α Q :=
  s.next s.module (h _ s.shape) (keepsDepth := true)

/-- Where in a module a pass is: the function, and the point in it when there is one. -/
structure Site where
  function : Name
  point : Option Point := none
deriving BEq

/-- A refusal of a pass, for a reason of type `ε`, where it arises. -/
structure Located (ε : Type) extends Site where
  reason : ε
deriving BEq

/-- The refusal `e` for the reason `f` makes of its own, where it arises: how a chain of passes
carries each pass's reason into the sum of them. -/
def Located.map {ε ε' : Type} (f : ε → ε') (e : Located ε) : Located ε' :=
  { e with reason := f e.reason }

instance {ε : Type} [ToString ε] : ToString (Located ε) where
  toString e :=
    let point := e.point.map fun p => s!":{p.label.name.escaped}:{p.count}"
    s!"{e.function.escaped}{point.getD ""}: {e.reason}"

end

end Strata.Dyn.Lower
