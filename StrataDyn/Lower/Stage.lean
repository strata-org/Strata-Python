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
havoc or a gap, went into it or into a module it came from, in which case the module is for
verification only and must never feed execution.  The constructor is this module's own: a
chain starts with an exact stage (`Stage.first`), and a pass makes its stage with `Stage.next`,
which keeps the flag, so no pass that makes its stage so can drop it.  The conversion to Core
(`StrataDyn/Lower/Convert.lean`) takes the last one.  A pass that refuses says where and why
(`Located`).
-/

namespace Strata.Dyn.Lower

public section

/-- A checked module at one point of the chain of passes, with the proof of the shape contract
`P` the pass that made it establishes, and whether an approximating fragment, a havoc or a gap,
went into it or into a module it came from: then it is for verification only, and must never
feed execution. -/
structure Stage (env : Env Unit) [base ≼ env] (α : Type) (P : Module.Raw env α → Prop) where
  private mk ::
  module : Module env α
  shape : P module.raw
  approximate : Bool

/-- The first stage of a chain: the module `m`, with the proof of its shape `P`, into which no
approximating fragment went. -/
def Stage.first {env : Env Unit} [base ≼ env] {α : Type} {P : Module.Raw env α → Prop}
    (m : Module env α) (h : P m.raw) : Stage env α P :=
  { module := m, shape := h, approximate := false }

/-- The stage a pass makes of `s`: the module `m`, over the environment and annotation the pass
writes, with the proof of its shape `Q`, approximate if `s` is or if the pass put an
approximating fragment in (`approximating`). -/
def Stage.next {env env' : Env Unit} [base ≼ env] [base ≼ env'] {α β : Type}
    {P : Module.Raw env α → Prop} {Q : Module.Raw env' β → Prop}
    (s : Stage env α P) (m : Module env' β) (h : Q m.raw) (approximating : Bool := false) :
    Stage env' β Q :=
  { module := m, shape := h, approximate := s.approximate || approximating }

/-- Where in a module a pass is: the function, and the point in it when there is one. -/
structure Site where
  function : Name
  point : Option Point := none
deriving BEq

/-- A refusal of a pass, for a reason of type `ε`, where it arises. -/
structure Located (ε : Type) extends Site where
  reason : ε
deriving BEq

instance {ε : Type} [ToString ε] : ToString (Located ε) where
  toString e :=
    let point := e.point.map fun p => s!":{p.label.name.escaped}:{p.count}"
    s!"{e.function.escaped}{point.getD ""}: {e.reason}"

end

end Strata.Dyn.Lower
