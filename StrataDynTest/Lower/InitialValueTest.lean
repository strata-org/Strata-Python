/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
import StrataDyn.Core.Env
import StrataDyn.Lower.Convert
import StrataDyn.DDMRead
import Strata.Languages.Core
meta import StrataDyn.Lower.Convert
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF
meta import Strata.Languages.Core
import StrataDyn.Core.Admit
meta import StrataDyn.Core.Admit

set_option autoImplicit false

/-!
# An initial value is what the generator declares as one

`#dyn_core_env` declares an initial value only for a datatype with a constructor without fields.
`shapes.D` has none, so the name its initial value would take, `core.initialD`, is free, and
`shapes.E` takes it for a constructor holding a `D`.  That constructor converts as a constructor,
applied to its argument, as its twin `wrap` does; and `E`'s initial value, `core.initialE`,
converts to the value a cell of `E` holds before its first write.
-/

namespace Strata.Dyn.InitialValueTest

/-- A datatype `D` without a constructor without fields, and a datatype `E` one of whose
constructors is named as `D`'s initial value would be. -/
environment Source extends Base where
  namespace shapes
  open base
  data D where
    | box (n : Int)
  data E where
    | empty
    | initialD (x : D)
    | wrap (x : D)
  end shapes

/-- A policy that represents no primitive. -/
def policy : Core.Policy := { primitives := #[] }

#dyn_core_env Target for Source (policy := policy)

/-- `e`, `w` and `i`, each from a `D` to an `E`: the constructor `initialD` and its twin `wrap`
applied to the `D`, and `E`'s initial value. -/
private def shapes : String := "module shapes {
  func @shapes.e(%d.0 : core.D) -> core.E {
    entry.0(%d.0 : core.D):
      %e.0 : core.E = core.initialD(%d.0)
      ret(%e.0)
  }
  func @shapes.w(%d.0 : core.D) -> core.E {
    entry.0(%d.0 : core.D):
      %e.0 : core.E = core.wrap(%d.0)
      ret(%e.0)
  }
  func @shapes.i(%d.0 : core.D) -> core.E {
    entry.0(%d.0 : core.D):
      %e.0 : core.E = core.initialE
      ret(%e.0)
  }
}"

/-- The Core program the module `text` converts to, with the types it uses. -/
private def convert (text : String) : IO Unit := do
  let .ok m ← Module.read Target.env text "shapes.dyn" | throw <| .userError "module did not read"
  if h : DemotedUnder Core.keepsRegions m.raw then
    match Lower.toCore (.first m h) true with
    | .ok c => IO.println (toString c.program)
    | .error e => IO.println e
  else throw <| .userError "module not demoted"

/--
info: program Core;

datatype $dyn.type.core.D {
  $dyn.ctor.core.box($dyn.field.core.box.n : int)
};
datatype $dyn.type.core.E {
  $dyn.ctor.core.empty(),
  $dyn.ctor.core.initialD($dyn.field.core.initialD.x : $dyn.type.core.D),
  $dyn.ctor.core.wrap($dyn.field.core.wrap.x : $dyn.type.core.D)
};
procedure |.shapes.e| (|.d#0| : $dyn.type.core.D, out result : $dyn.type.core.E)
opaque cfg |.shapes.e!.entry#0| {
  |.shapes.e!.entry#0|: {
    result := $dyn.ctor.core.initialD(|.d#0|);
    return;
  }
};
procedure |.shapes.w| (|.d#0| : $dyn.type.core.D, out result : $dyn.type.core.E)
opaque cfg |.shapes.w!.entry#0| {
  |.shapes.w!.entry#0|: {
    result := $dyn.ctor.core.wrap(|.d#0|);
    return;
  }
};
procedure |.shapes.i| (|.d#0| : $dyn.type.core.D, out result : $dyn.type.core.E)
opaque cfg |.shapes.i!.entry#0| {
  |.shapes.i!.entry#0|: {
    result := $dyn.ctor.core.empty;
    return;
  }
};
-/
#guard_msgs in
#eval convert shapes

-- The admission admits the target (`Core.Ref.admit`).
#guard (Core.Ref.admitText? Target.env policy).isNone

end Strata.Dyn.InitialValueTest
