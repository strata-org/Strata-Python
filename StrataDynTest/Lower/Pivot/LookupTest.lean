/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Lower.Pivot.Fold

set_option autoImplicit false

/-!
# The fold's scope lookups refuse what its state does not hold

A region's reading looks a value up by its position in the scope, the last value bound at 0, and
through the cuts around it by frame.  A state holding fewer values than the position, or fewer
frames than the lookup passes through, is refused as the internal error it is, never read as
another value.  The twins, a position and a frame the state holds, read their values.
-/

namespace Strata.Dyn.PivotLookupTest

open Strata.Dyn Convert Pivot LowerTest

/-- A reading of the toy module, each value named by its id. -/
meta def R : RdCtx CoreToy.env Unit :=
  { nameOf := fun v => s!"v{v.id}", unit := boolLit true, info := fun _ _ => () }

/-- A state holding the values `bs`, the first bound first, under the cut frames `frames`. -/
meta def state (bs : List Bool) (frames : Array Frame := #[]) : WState Unit :=
  { vals := bs.toArray.map fun b => { expr := boolLit b }, frames }

/-- What an action of the conversion gives: its value, or its refusal's reason. -/
meta def outcome {β : Type} (act : M β) : Except Reason β :=
  (act.run { function := .base }).mapError (·.reason)

/-- The value at the position `i` of the state `st`, by the reading's lookup. -/
meta def lookAt (st : WState Unit) (i : Nat) : Except Reason Expr :=
  outcome (((look (env := CoreToy.env) R i).run' st).run' #[] <&> (·.expr))

/-- The value at the level `l` of the state `st` through `f` frames. -/
meta def levelAt (st : WState Unit) (l f : Nat) : Except Reason Expr :=
  outcome ((·.1.expr) <$> st.lookup R.nameOf l f)

/-- Whether `r` is the refusal of a lookup of `what` out of range. -/
meta def outOfRange {β : Type} (what : String) : Except Reason β → Bool
  | .error (.internal m) => m == s!"a lookup of {what} out of range"
  | _ => false

-- One value, at position 1: refused, not read as the value at 0 (`1 - 1 - 1` saturating).
#guard outOfRange "a position of the scope" (lookAt (state [false]) 1)
-- Twins: the positions the state holds.
#guard lookAt (state [false]) 0 matches .ok (.boolConst _ false)
#guard lookAt (state [true, false]) 1 matches .ok (.boolConst _ true)

-- One frame passed, none held: refused, not read as the value outside every cut.
#guard outOfRange "a cut's frame" (levelAt (state [false]) 0 1)
-- Twin: the frame held, its base at the level.
#guard levelAt (state [false] #[{ base := 0 }]) 0 1 matches .ok (.boolConst _ false)

end Strata.Dyn.PivotLookupTest
