/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The type declarations a converted program keeps

The types a procedure declares (`declaredTypes`), and the declarations those types need, among
those a program can keep (`usedDeclarations`, `typeDeclsOf`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

/-- The types `p` gives its inputs, the state variables among them, its outputs and the locals
its CFG body declares. -/
def declaredTypes (p : Core.Procedure) : List LMonoTy :=
  p.header.inputs.map (·.2) ++ p.header.outputs.map (·.2) ++
    match p.body with
    | .cfg g _ => g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
      | .cmd (.init _ (.forAll _ ty) _ _) => some ty
      | _ => none
    | .structured .. | .abstract => []

/-- The declarations of `decls` that a program whose parameters, locals and values have the
types `used` needs: one that a type of `used` names, or that a field of a needed datatype names.
Every expression of a converted program is over its parameters, its locals and values of the
module, whatever command or clause it lands in, so their types name every datatype whose
constructors, testers and destructors it applies. -/
def usedDeclarations (decls : List Core.TypeDecl) (used : List LMonoTy) :
    List Core.TypeDecl :=
  let fields : Core.TypeDecl → List LMonoTy
    | .data ds => ds.flatMap (·.constrs.flatMap (·.args.map (·.2)))
    | _ => []
  let needed (kept : List Core.TypeDecl) : List Core.TypeDecl :=
    let types := used ++ kept.flatMap fields
    decls.filter fun d => types.any (·.mentionsTyCon (d.names.map (·.name)))
  Lower.untilStable (·.length) needed decls.length (needed [])

/-- The type declarations a program can keep: the opaque one of code pointers, then the
adapter's. -/
def typeDeclsOf (env : Env Unit) : List Core.TypeDecl :=
  .con { name := closureType, params := [] } :: CoreTypes.compile env representation

end Convert

end

end Strata.Dyn
