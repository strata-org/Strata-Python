/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.ToyCore
public import StrataDynTest.Lower.ToyEnv
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Env.WF
import all StrataDyn.Lower.Stage
meta import all StrataDyn.Lower.Stage

set_option autoImplicit false

/-!
# A long block converts without exhausting the stack

The conversion goes over a block's instructions, a function's parameters and the locals it
declares ahead in a loop, not by recursion on each; a straight line of 20,000 assertions in one
block converts, as many as a test's time allows.
-/

namespace Strata.Dyn.LongBlockTest

open Strata.Dyn.ToyCore Strata.Dyn.LowerTest

/-- `f b` asserts `b` `n` times, then returns it. -/
def longBlock (n : Nat) : String :=
  let asserts := String.join ((List.range n).map fun k =>
    s!"      %u.{k} : base.Unit = core.assertFault(%b.0)\n")
  s!"module toy \{
  func @toy.f(%b.0 : base.Bool) -> base.Bool \{
    entry.0(%b.0 : base.Bool):
{asserts}      ret(%b.0)
  }
}"

/-- How many commands the module `text`'s one procedure emits in its entry block. -/
def emitted (text : String) : IO Unit := do
  match ← read text with
  | .error e => IO.println e
  | .ok m =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      let s : Lower.Stage CoreToy.env Info (DemotedUnder Core.keepsRegions) :=
        { module := m, shape := h, approximate := false }
      match Lower.emitWith s true (fun _ => false) (fun _ => .empty) (fun _ => .source) (.source s) with
      | .error e => IO.println (toString e)
      | .ok c =>
        for d in c.program.decls do
          if let .proc p _ := d then
            if let .cfg g _ := p.body then
              IO.println s!"{p.header.name.name}: {g.blocks.map (·.2.cmds.length)} commands"
    else IO.println "the module is not demoted"

/-- info: .toy.f: [20001] commands -/
#guard_msgs in
#eval emitted (longBlock 20000)

end Strata.Dyn.LongBlockTest
