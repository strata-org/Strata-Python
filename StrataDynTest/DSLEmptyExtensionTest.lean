/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyEnv
public import StrataDyn.DDMRead
public import StrataDyn.Exec.Run
public import StrataDyn.Lower.Convert
import StrataDyn.Env.WF
import StrataDyn.DSL
meta import StrataDynTest.Lower.ToyEnv
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataDyn.Lower.Convert
meta import StrataDyn.Env.WF
import StrataDyn.Core.Admit
meta import StrataDyn.Core.Admit

set_option autoImplicit false

/-!
# An extension that declares nothing

An `environment` that extends a parent may declare nothing.  Its `env` is a constant of its own,
equal to the parent's, so an instance for it is not one for the parent; its names and name set
are the parent's; and it refines its parent by reflexivity.  Without a parent there is nothing
to extend, so such a block is refused.

`#dyn_core_env` generates one for a target that only represents the source's primitives by
Core's: `Toy`'s one primitive as Core's integer, with no object, state variable or datatype.
That target has its handle and its policy, its table runs a module, and the module converts,
without a declaration added to make the extension nonempty.
-/

namespace Strata.Dyn.DSLEmptyExtensionTest

open Strata.Dyn.LowerTest

/-! ## An extension of the base -/

/-- The base, under a handle of its own. -/
public environment Same extends Base where

example : base ≼ Same.env := inferInstance
example : Same.env = Base.env := rfl
example : Same.nameSet = Base.nameSet := rfl
#guard Same.names == Base.names

/-- An instance of a class of environments, for `Same.env` alone. -/
class Tagged (e : Env Unit) : Prop where

instance : Tagged Same.env := ⟨⟩

example : Tagged Same.env := inferInstance

-- Instance search does not unfold `Same.env` to the base's.
#guard_msgs (drop error) in
#synth Tagged Base.env

/-- A child of `Same` declares a type, fresh against the base's names. -/
public environment SameChild extends Same where
  namespace samechild
  type T

example : Same.env ≼ SameChild.env := inferInstance
example : base ≼ SameChild.env := inferInstance

/-! ## Without a parent -/

/--
error: an environment that extends none declares at least one type, datatype or instruction
-/
#guard_msgs in
environment Nothing where

/-! ## A target of Core's primitives only -/

/-- `toy.Value` as Core's integer, and nothing else. -/
def scalarPolicy : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]

#dyn_core_env ScalarToy for Toy (policy := scalarPolicy)

example : Core.Vocab.env ≼ ScalarToy.env := inferInstance
example : ScalarToy.env = Core.Vocab.env := rfl

example : Core.Target ScalarToy.env := inferInstance

#guard (Core.Target.policy ScalarToy.env).primitives.map (·.1) == #[Toy.Value.name]

-- The admission admits the target (`Core.Ref.admit`).
#guard (Core.Ref.admitText? ScalarToy.env (Core.Target.policy ScalarToy.env)).isNone

-- The policy is the target's alone: instance search does not unfold `ScalarToy.env`.
#guard_msgs (drop error) in
#synth Core.Target Core.Vocab.env

/-- `double x` adds `x` to itself. -/
private def double := "module t {
  func @t.double(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = core.add(%x.0, %x.0)
      ret(%y.0)
  }
}"

open Strata.Dyn.Exec in
/-- Run `double` on `x` over the target's table. -/
private def run (x : Int) : IO Unit := do
  match ← Module.read ScalarToy.env double "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match prepare ScalarToySem.model m (.str (.str .base "t") "double") with
    | .error e => IO.println s!"does not prepare: {repr e}"
    | .ok ⟨_, wf, index⟩ =>
      let out : Outcome ScalarToySem.model :=
        runPrepared wf index #[ScalarToySem.model.arg x Run] 1000 fun _ => 0
      match out.result, out.read? Int with
      | .ok _, some n => IO.println s!"{x}: returned {n}"
      | _, _ => IO.println s!"{x}: did not return an integer"

/-- info: 21: returned 42 -/
#guard_msgs in
#eval run 21

/-- Convert `double` to Core, and count the program's declarations. -/
private def convert : IO Unit := do
  match ← Module.read ScalarToy.env double "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      match Lower.toCore (.first m h) (definable := fun _ => false) with
      | .error e => IO.println s!"refused: {e}"
      | .ok c => IO.println s!"converted: {c.program.decls.length} declarations"
    else IO.println "not demoted"

/-- info: converted: 7 declarations -/
#guard_msgs in
#eval convert

end Strata.Dyn.DSLEmptyExtensionTest
