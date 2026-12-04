/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.NamesProps
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The types of the conversion's output

How Dyn's types reach Core (`representation`, `coreType`), the contexts Core's checker reads, and
the boundary the conversion takes (`Encodable`, `Boundary`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

/-! ## Types -/

/-- The opaque Core type that stands for `base.Fn`: a code pointer is never a Core value, since
a call of a code constant is a `call`, but the adapter must declare every primitive.  No value
of it occurs in a program the conversion returns: no choice, initial value, parameter, result or
state variable holds a code pointer (`holdsHandleIn`). -/
def closureType : String := "$dyn.Closure"

/-- A nullary Core type, whatever the primitive's arguments. -/
def scalar {kinds : Array Kind} (name : String) : CoreTypes.Concrete kinds :=
  { uses := [(name, 0)], apply := fun hK _ => CoreTypes.Ty.app name [] (hK (name, 0) (by simp)) }

/-- Core's type constructor `name`, which takes `arity` types, at the primitive's arguments. -/
def applied {kinds : Array Kind} (name : String) (arity : Nat) :
    CoreTypes.Concrete kinds where
  uses := [(name, arity), ("int", 0)]
  apply := fun hK args =>
    let types := args.values.toList.flatMap CoreTypes.Value.splice
    if h : types.length = arity then CoreTypes.Ty.app name types (h ▸ hK (name, arity) (by simp))
    -- A primitive with `arity` type parameters has that many arguments.
    else CoreTypes.Ty.app "int" [] (hK ("int", 0) (by simp))

/-- The Core representation of the primitives of a Core-shaped environment: `base.Int`,
`base.Bool` and `base.String` as Core's `int`, `bool` and `string`; `base.Sequence` and
`core.Map` as Core's `Sequence` and `Map`; a primitive with a list
parameter, `base.Fn`, as `closureType`; every other primitive nominal, an uninterpreted type
constructor named by `CoreTypes.typeName`.  Datatypes are their Core datatypes. -/
def representation : CoreTypes.Policy := fun d =>
  if d.name = Base.Int.name then .concrete (scalar "int")
  else if d.name = Base.Bool.name then .concrete (scalar "bool")
  else if d.name = Base.String.name then .concrete (scalar "string")
  else if d.name = Base.Sequence.name then .concrete (applied "Sequence" 1)
  else if d.name = Core.Vocab.Map.name then .concrete (applied "Map" 2)
  else if d.kinds.contains .list then .concrete (scalar closureType)
  else .nominal

/-- Core's context before any declaration: Core's factory and known types.  The program is
type checked from it, and declares `closureType` itself. -/
def programContext : LContext Core.CoreLParams :=
  { LContext.default with functions := Core.Factory, knownTypes := Core.KnownTypes }

/-- Core's context before the adapter's declarations: `programContext` with `closureType`. -/
def coreContext : LContext Core.CoreLParams :=
  { programContext with knownTypes := Core.KnownTypes.insert closureType 0 }

/-- The adapter declares every type of `env` in Core: `CoreTypes.check` accepts the
environment's entries under `representation` in `coreContext`. -/
def Encodable (env : Env Unit) : Prop :=
  (CoreTypes.checkEnv env representation coreContext).isOk = true

instance (env : Env Unit) : Decidable (Encodable env) :=
  inferInstanceAs (Decidable ((CoreTypes.checkEnv env representation coreContext).isOk = true))

/-- The boundary of the Dyn side, Convert's precondition: `Demoted` (plain control, parameters
only on entry blocks, every reference a private cell), every contract one Convert reads
(`ContractsPlain`) with every frame in the form it reads (`Lower.FramesRead`), and every type
encodable. -/
def Boundary {env : Env Unit} [base ≼ env] [Core.Target env] {α : Type} (m : Module.Raw env α) :
    Prop :=
  DemotedUnder Core.keepsRegions m ∧ ContractsPlain m ∧ Lower.FramesRead m ∧ Encodable env

instance {env : Env Unit} [base ≼ env] [Core.Target env] {α : Type} (m : Module.Raw env α) :
    Decidable (Boundary m) :=
  inferInstanceAs (Decidable
    (DemotedUnder Core.keepsRegions m ∧ ContractsPlain m ∧ Lower.FramesRead m ∧ Encodable env))

/-- The Core type of a closed Dyn type under `representation`. -/
def coreType {env : Env Unit} (t : TypeExpr env) : LMonoTy :=
  (CoreTypes.translateType representation (K := CoreTypes.signature env representation)
    (V := fun _ => False) (fun _ _ h => h) CoreTypes.Scope.closed t).val

end Convert

end

end Strata.Dyn
