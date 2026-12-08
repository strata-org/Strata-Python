/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDyn.Core.Env
import StrataDyn.Lower.Convert
import StrataDyn.Lower.Exec
import StrataDyn.DDMRead
import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import StrataDyn.Lower.Convert
meta import StrataDyn.Lower.Exec
meta import StrataDyn.DDMRead
meta import Strata.Languages.Core.DDMTransform.ASTtoCST
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A constant map at another key type of the same last name

The policy names the constant map of a key type by the key's last name (`mapConstName?`), so
`base.Int` and `core.Int`, the image of the source's datatype `clash.Int`, would share
`core.mapConst_Int`.  The generator refuses a policy whose maps have both keys; under one with
`base.Int` only, `core.mapConst_Int` is the constant map at `base.Int`, so a map from `core.Int`
has no initial value (`Core.Policy.initializer`), as a map from `base.Bool` has none: a local of
either declared ahead has no value for a run to give it (`Converted.ahead`).
-/

namespace Strata.Dyn.MapKeyClashTest

/-- A source whose one datatype shares its last name with the base's integers. -/
public environment Clash extends Base where
  namespace clash
  data Int where
    | small
    | large
  end clash

#dyn_types Clash

#dyn_coverage Clash (complete)

/-- One global, a map from the base's integers. -/
public def clashPolicy : Core.Policy :=
  let int : TypeExpr.Raw := .app Base.Int.name #[]
  { primitives := #[], globals := #[{ name := "tally", type := Core.Policy.mapType int int }] }

/-- `clashPolicy` with a second global, a map from `core.Int`. -/
private def bothPolicy : Core.Policy :=
  { clashPolicy with globals := clashPolicy.globals.push {
      name := "marks"
      type := Core.Policy.mapType (.app (clashPolicy.targetName "Int") #[]) (.app Base.Int.name #[]) } }

-- Both key types name the same constant map.
/--
error: `core.mapConst_Int` is already declared
---
error: the generated environment does not elaborate; see the errors above
-/
#guard_msgs in
#dyn_core_env CoreBoth for Clash (policy := bothPolicy)

public section

#dyn_core_env CoreClash for Clash (policy := clashPolicy)

end

/-- `put m k` writes `1` at `k` of `m`, a map from `key`, in a block after the entry, so that
the result's local is declared ahead. -/
private def put (key : String) : String := s!"module clash \{
  func @clash.put(%m.0 : core.Map({key}, base.Int), %k.0 : {key}) -> core.Map({key}, base.Int) \{
    entry.0(%m.0 : core.Map({key}, base.Int), %k.0 : {key}):
      jump ^next.0()
    next.0():
      %n.0 : core.Map({key}, base.Int) = core.mapUpdate[{key}, base.Int](%m.0, %k.0, 1)
      jump ^done.0()
    done.0():
      ret(%n.0)
  }
}"

/-- What a run of a converted procedure did. -/
private def runText : Except String Convert.Exec.Result → String
  | .ok (.returned out _) => s!"returned {Std.format out}"
  | .ok r => s!"stopped: {repr r}"
  | .error e => s!"no run: {e}"

/-- The conversion of `put key`: the locals it declares ahead, each with the value a run gives it,
and a run of `clash.put` at the constant map of `0` and the key `k`; or its refusal. -/
private def converted (key : String) (k : Core.Expression.Expr) : IO Unit := do
  match ← Module.read CoreClash.env (put key) "clash.dyn" with
  | .error e => IO.println s!"unread: {e}"
  | .ok m =>
    if h : DemotedUnder Core.keepsRegions m.raw then
      match Lower.toCore (.first m h) with
      | .error e => IO.println (toString e)
      | .ok c =>
        for (proc, x, e) in c.ahead do
          IO.println s!"ahead {proc} {x}: {(e.map fun e => toString (Std.format e)).getD "none"}"
        let loc := Convert.execLoc
        let zeros : Core.Expression.Expr := .app loc (.op loc ⟨"mapConst", ()⟩ none) (.intConst loc 0)
        IO.println s!"run: {runText (Convert.Exec.run c (.str (.str .base "clash") "put") [zeros, k])}"
    else IO.println "not demoted"

/-- `core.small`, as Core writes it. -/
private def small : Core.Expression.Expr :=
  .op Convert.execLoc ⟨CoreTypes.constructorName (.str (.str .base "core") "small"), ()⟩ none

-- At the policy's key, the constant map of the value's initial value.
/--
info: ahead .clash.put .n#0: mapConst<int>(0)
run: returned (mapConst<int>(0))[3 := 1]
-/
#guard_msgs in
#eval converted "base.Int" (.intConst Convert.execLoc 3)

-- At `core.Int`, none: the policy's `core.mapConst_Int` is at `base.Int`, so the local is declared
-- with no value.  The run halts here as at `base.Bool` below, but not for that: the run writes a
-- map only at a key type with infinitely many values (`Exec`'s `put`), and `core.Int`, two
-- constructors without fields, has two values.  The `ahead` line is what this checks.
/--
info: ahead .clash.put .n#0: none
run: stopped: Strata.Dyn.Convert.Exec.Result.halted "an expression did not evaluate"
-/
#guard_msgs in
#eval converted "core.Int" small

-- At `base.Bool`, a key type without a constant map: none too, and the run halts at the write
-- for the same reason.
/--
info: ahead .clash.put .n#0: none
run: stopped: Strata.Dyn.Convert.Exec.Result.halted "an expression did not evaluate"
-/
#guard_msgs in
#eval converted "base.Bool" (.boolConst Convert.execLoc true)

end Strata.Dyn.MapKeyClashTest
