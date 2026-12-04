/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Program

set_option autoImplicit false

/-!
# A body every local of which is declared at a ground type

The conversion checks each procedure it emits is abstract or a CFG every local of which is
declared at a ground type (`BodyPlain`), once each (`InitsDistinct`).
-/

namespace Strata.Dyn.Convert

open Lambda Imperative

public section

/-- A type without type variables. -/
@[expose] def Ground (τ : LMonoTy) : Bool := τ.freeVars.isEmpty

/-- A declared type that is a ground monotype. -/
@[expose] def GroundTy : LTy → Bool
  | .forAll [] τ => Ground τ
  | _ => false

/-- A body abstract, or a CFG every local of which is declared at a ground type. -/
@[expose] def BodyPlain : _root_.Core.Procedure.Body → Bool
  | .abstract => true
  | .cfg g _ => (Imperative.DetCFG.initTypes (P := _root_.Core.Expression)
      (C := _root_.Core.Command) g).all GroundTy
  | .structured .. => false

/-- A body whose `init` commands declare pairwise distinct locals, all in its entry block. -/
@[expose] def InitsDistinct : _root_.Core.Procedure.Body → Bool
  | .cfg g _ =>
    let names := g.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
      | .cmd (.init y ..) => some y.name
      | _ => none
    (Std.HashSet.ofList names).size == names.length &&
      g.blocks.all fun (l, blk) => l == g.entry || blk.cmds.all fun c => !(c matches .cmd (.init ..))
  | _ => true

end

end Strata.Dyn.Convert
