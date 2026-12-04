/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Build

set_option autoImplicit false

/-!
# Straight-line code from the builder

`Build.straight act` runs a builder action (`StrataDyn/Build.lean`) in one open block, which it
must neither close nor leave, and reads off what it emitted: straight-line code for a caller to
splice, such as an initial value's (`StrataDyn/Lower/Initializer.lean`).  `Build.op` applies an
operation known only by its name when the code that emits it runs.
-/

namespace Strata.Dyn.Build

public section

variable {env : Env Unit} {β : Type}

/-- The instructions of one block, with the stem of each value they define, by id, and what the
action that emitted them returned. -/
structure Straight (env : Env Unit) (β : Type) where
  value : β
  names : Array Name
  instrs : Array (Instruction env Unit)

/-- What `act` emits into one open block, which it must neither close nor leave. -/
def straight (act : BuildM env Unit β) : Except String (Straight env β) :=
  let (value, s) := (do Raw.startBlock (← Raw.freshLabel "entry"); act).run (State.init ())
  if !s.errors.isEmpty then .error ("; ".intercalate s.misuses.toList)
  else if s.body.label.isNone || !s.body.blocks.isEmpty then .error "the code closes its block"
  else .ok { value, names := s.stems.map (·.1), instrs := s.body.instrs }

/-- The operation `name` of `env` at the type arguments `typeArgs`, which returns a value: the
type of the value and, as the builder applies it, the operation: to operands, the result named
after a stem. -/
def op (env : Env Unit) (name : Name) (typeArgs : Array TypeExpr.Raw) :
    Except String (TypeExpr env × (Name → Array ValId → BuildM env Unit ValId)) := do
  let some (.insn (isig := isig) r) := env.get? name
    | throw s!"{name.escaped} is not an operation of the environment"
  let some args := typeArgs.mapM (TypeArg.check? env #[])
    | throw s!"a type argument of {name.escaped} is not a type of the environment"
  let .ok targs := TypeArgs.check? isig.scope args
    | throw s!"the type arguments of {name.escaped} do not fit"
  let some type := isig.returnType.map (·.instantiate targs)
    | throw s!"{name.escaped} returns nothing"
  return (type, fun stem operands =>
    emitApply stem type r operands (typeArgs := .given (.ofTypeArgs targs)))

/-- `op`, as the builder applies it. -/
def emitter (env : Env Unit) (name : Name) (typeArgs : Array TypeExpr.Raw) :
    Except String (Name → Array ValId → BuildM env Unit ValId) :=
  (·.2) <$> op env name typeArgs

end

end Strata.Dyn.Build
