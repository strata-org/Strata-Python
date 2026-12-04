/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A converted procedure

What the conversion makes of a function it converts into a procedure (`Procedure`), and each
checked `ensures` clause as every exit of the procedure's body asserts it (`ExitCheck`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

/-- A checked `ensures` clause as every exit of its procedure's body asserts it: its position, its
message, its expression (the postcondition's, the pivot's `clauseStep`), the metadata of its
region, the annotation of its region's entry block, and its guards' sites. -/
structure ExitCheck (α : Type) where
  index : Nat
  expr : Expr
  md : Imperative.MetaData Core.Expression
  origin : α
  sites : Array (Role × α)

/-- A function converted into a procedure: the procedure, the invariants of its loop heads, its
statements, and the locals it declares ahead of its entry block without a
value, each with the placeholder a run gives it. -/
structure Procedure (α : Type) where
  procedure : Core.Procedure
  invariants : Array Invariant
  statements : Array (Statement α)
  ahead : Array (String × Option Expr)

end Convert

end

end Strata.Dyn
