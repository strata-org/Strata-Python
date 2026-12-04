/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DL.Lambda.TypeFactory

set_option autoImplicit false

/-!
# Which datatype blocks the conversion covers

The datatype blocks the conversion covers (`Covered`): each block one datatype of the shape
`LDatatype.argsWF` checks, under no reserved name, whose fields name only datatypes of earlier
blocks or none of the blocks', with the datatypes' names distinct.
-/

namespace Strata.Dyn.CoreTypes.Model

open Lambda

public section

/-! ### What the construction covers -/

mutual
/-- The type constructors a type names. Structural, so that coverage decides in the kernel. -/
@[expose] def tyNames : LMonoTy → List String
  | .tcons n args => n :: tyNamesList args
  | _ => []

/-- The type constructors a list of types names. -/
@[expose] def tyNamesList : List LMonoTy → List String
  | [] => []
  | t :: ts => tyNames t ++ tyNamesList ts
end

/-- Core's built-in type constructors: a datatype under one of these names would be read as the
built-in. -/
@[expose] def reservedHeads : List String :=
  ["bool", "int", "real", "string", "cpString", "u16String", "u8String", "u32String", "arrow", "Map",
    "Sequence", "Set"]

/-- The names of the datatypes of the blocks `bs`. -/
@[expose] def blockNames (bs : List (MutualDatatype Unit)) : List String :=
  bs.flatMap (·.map (·.name))

/-- Each block of `bs` is covered, `all` being the names of every block and `earlier` those of the
blocks before `bs`: it is one datatype, which has the shape `LDatatype.argsWF` checks and no
reserved name, and every type its fields name is a datatype of an earlier block or none of the
blocks' datatypes. So no field recurses.

At this Strata, a block of two or more datatypes is not covered: its eliminators share one
evaluator, which matches a constructor of any datatype of the block, and annotated typing lets a
sibling's constructor stand for the eliminator's datatype. -/
@[expose] def coveredFrom (all : List String) : List String → List (MutualDatatype Unit) → Bool
  | _, [] => true
  | earlier, b :: bs =>
    b.length == 1 && b.all (fun d => d.argsWF && !reservedHeads.contains d.name &&
      d.constrs.all fun c => c.args.all fun a =>
        (tyNames a.2).all fun n => earlier.contains n || !all.contains n) &&
    coveredFrom all (earlier ++ b.map (·.name)) bs

/-- The blocks covered: their datatypes' names are distinct, and each block is covered
(`coveredFrom`). -/
@[expose] def Covered (bs : List (MutualDatatype Unit)) : Bool :=
  decide (blockNames bs).Nodup && coveredFrom (blockNames bs) [] bs

end

end Strata.Dyn.CoreTypes.Model
