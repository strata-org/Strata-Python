/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
public import StrataDyn.Core.Env
public import StrataDynTest.Lower.ToyEnv
import StrataDyn.Lower.Convert
import StrataDyn.DDMRead
meta import StrataDyn.Lower.Convert
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A map inside a datatype is a map still

A clause may observe no map of the state at the call, nor a frozen map, whole (`wholeMap`).  A
datatype whose type names no map may still hold one in a constructor's field: here the source's
`toy.Value` is represented by `core.Boxed`, one of whose constructors holds a map, beside a
frozen global map.  Wrapping the global in a `core.Boxed` and comparing it is refused; wrapping a
parameter converts.
-/

namespace Strata.Dyn.BoxedMapTest

/-- `toy.Value` as a datatype one constructor of which holds a map, and a frozen global map. -/
public def boxedPolicy : Core.Policy :=
  let int : TypeExpr.Raw := .app Base.Int.name #[]
  { primitives := #[(LowerTest.Toy.Value.name, .datatype {
      name := "Boxed"
      ctors := #[{ name := "plain" },
                 { name := "snap", fields := #[{ name := "map", type := Core.Policy.mapType int int }] }] })]
    globals := #[{ name := "tally", type := Core.Policy.mapType int int, frozen := true }] }

public section

#dyn_core_env CoreBoxed for LowerTest.Toy (policy := boxedPolicy)

end

/-- An extern whose clause compares two `core.Boxed` values holding the maps `lhs` and `%o.0`, a
parameter. -/
private def boxed (lhs : String) : String := s!"module toy \{
  extern func @toy.peek(%o.0 : core.Map(base.Int, base.Int)) -> base.Int
    free ensures \{
      post.0(%r.0 : base.Int):
        %t.0 : core.Map(base.Int, base.Int) = core.varGet_tally
        %a.0 : core.Boxed = core.snap({lhs})
        %b.0 : core.Boxed = core.snap(%o.0)
        %ok.0 : base.Bool = core.same[core.Boxed](%a.0, %b.0)
        ret(%ok.0)
    }
}"

/-- The conversion's verdict on `text`: its refusal, or `converted`. -/
private def verdict (text : String) : IO String := do
  match ← Module.read CoreBoxed.env text "boxed.dyn" with
  | .error e => return s!"unread: {e}"
  | .ok m =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      return match Lower.toCore (.first m h) with
        | .error e => toString e
        | .ok _ => "converted"
    else return "not demoted"

/--
info: .toy.peek:.post#0:3: .core.same observes %.a#0 whole, a map of the state at the call or a frozen one, at objects not yet made
converted
-/
#guard_msgs in
#eval do
  IO.println (← verdict (boxed "%t.0"))
  IO.println (← verdict (boxed "%o.0"))

end Strata.Dyn.BoxedMapTest
