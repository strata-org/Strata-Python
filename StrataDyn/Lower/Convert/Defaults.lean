/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Monad
public import StrataDyn.Lower.Convert.Op
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Literals and default values

A literal (`literal`), the default value of a type (`defaultOf`) and a placeholder
(`placeholderExpr`), each as a Core expression.
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- A literal, as a Core expression. -/
def literal (k : Const) : M Expr :=
  match Lit.of k with
  | .ok l => pure (l.expr (env := env))
  | .error reason => fail reason

/-- A type, for a message. -/
def typeText (t : TypeExpr env) : String := toString (Std.format (coreType t))

/-- The default value of `τ`: the initializer's, literals, constructor applications, constant
maps and empty sequences, folded into one expression, each application annotated at its operands'
sorts and its own. -/
def defaultOf (policy : Core.Policy) (init : Initializer env) (τ : TypeExpr env) :
    M Expr := do
  let some act := init τ | fail (.noDefault (coreType τ))
  let s ← match Build.straight act with
    | .ok s => pure s
    | .error message => fail (.internal s!"the default value of {typeText τ}: {message}")
  let v := s.value
  let mut exprs : Std.HashMap ValId Expr := {}
  for i in s.instrs do
    let e ← match i with
      | .const _ _ k => literal (env := env) k
      | .apply _ d r _ args succs regions =>
        let f ←
          if r.ctorAddr?.isSome && succs.isEmpty && regions.isEmpty then
            pure (CoreTypes.constructorName r.name)
          else if policy.isMapConst r.name then pure "mapConst"
          else if r.name == (Core.Vocab.seqEmpty.ref (e := env)).name then
            pure "Sequence.empty"
          else fail (.internal s!"the default value of {typeText τ} applies {r.name.escaped}, \
            which is not a constructor, a constant map or the empty sequence")
        let args ← args.toList.mapM fun a => match exprs[a]? with
          | some e => pure e
          | none => fail (.internal s!"the default value of {typeText τ} is not closed")
        pure (applyOperands f args (coreType d.type))
    exprs := exprs.insert i.result.id e
  match exprs[v]? with
  | some e => pure e
  | none => fail (.internal s!"the default value of {typeText τ} defines nothing")

/-- The placeholder `d` (`Core.placeholders`) as a Core expression: its literal, or its
constructor applied. -/
def placeholderExpr (τ : LMonoTy) : Demote.Default env → M Expr
  | .const k => literal (env := env) k
  | .ctor r _ _ args => do
    let args ← args.attach.mapM fun ⟨(t, a), h⟩ =>
      have : sizeOf a < sizeOf args := by
        have hlt := List.sizeOf_lt_of_mem h
        simp only [Prod.mk.sizeOf_spec] at hlt
        omega
      placeholderExpr (coreType t) a
    return applyOperands (CoreTypes.constructorName r.name) args τ

end Convert

end

end Strata.Dyn
