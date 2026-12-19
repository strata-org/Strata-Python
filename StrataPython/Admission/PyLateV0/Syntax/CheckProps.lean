/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.PyLateV0.Syntax.Check

/-! # Properties of the reader

- `annotationConst_neg`: the reader reads a `Literal[...]` argument `-n` as the int `-n`. A
  `Literal[-1]` read as `Literal[]` would give a parameter no value, and every rule about the
  function's body would hold vacuously.
- `lowerModule_eq_ref`: `lowerModule` gives what its reference `lowerModuleRef` gives, for every
  module body.
-/

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- The reader reads a `Literal[...]` argument `-n`, the unary minus of the int constant `n`, as
the int `-n`, which is `0` for `n = 0`. -/
theorem annotationConst_neg (p₁ p₂ p₃ p₄ p₅ : Pos) (n : Nat) (kind : _) :
    annotationConst (.UnaryOp p₁ (.USub p₂) (.Constant p₃ (.ConPos p₄ ⟨p₅, n⟩) kind)) =
      some (.cint (-(n : Int))) := rfl

/-- The reference for `lowerModule`: the same lowering, with each statement's result appended to a
list, which takes quadratic time in the number of statements. -/
def lowerModuleRef (body : Array PyStmt) : Va Program := Id.run do
  -- What the analysis would get wrong about the whole module (`Syntax/Unmodelled.lean`).
  let findings : Array Violation := (unmodelledViolations (modelledNames ++ bannedNames) body).map
    fun (p, rule, detail) => { line := p.line, col := p.col, node := p.id, rule, detail }
  let mut itemVas : List (Va (List ModItem)) := []
  for item in body do
    match item with
    | .FunctionDef .. =>
      itemVas := itemVas ++
        [Va.map (fun f => [ModItem.fdef f]) (lowerFuncDef {} item)]
    | .AsyncFunctionDef p .. =>
      itemVas := itemVas ++ [viol p "async-construct" "async def"]
    | .ClassDef .. =>
      itemVas := itemVas ++
        [Va.map (fun c => [ModItem.cdef c]) (lowerClassDef item)]
    | _ =>
      itemVas := itemVas ++
        [Va.map (fun ss => ss.map ModItem.stmt) (lowerStmt {} item)]
  match Va.map (fun xs => Program.mk xs.flatten) (Va.traverse id itemVas) with
  | .err errors => return .err (errors ++ findings)
  | .ok program =>
    let classes := program.items.filterMap (fun item => match item with
      | .cdef cls => some cls
      | _ => none)
    match buildClassTable classes with
    | .ok classTable =>
      let semanticErrors :=
        programRecursionViolations program ++
          programHandlerFreshnessViolations program ++
          programScalarValueViolations program ++
          programExceptionClassViolations classTable program ++
          programShapeStoreViolations classTable program ++
          programSuperViolations classTable program ++
          programSlotsHideViolations classTable program
      if semanticErrors.isEmpty && findings.isEmpty then
        return .ok program
      else
        return .err (semanticErrors.toArray ++ findings)
    | .error error =>
      return .err (#[{
        line := error.p.line
        col := error.p.col
        node := error.p.id
        rule := error.rule
        detail := error.detail
      }] ++ findings)

/-- `lowerModule`, which pushes each statement's result onto an array and turns the array into a
list once, gives what `lowerModuleRef` gives, for every module body. By induction on the
statements, generalizing the results so far. -/
theorem lowerModule_eq_ref (body : Array PyStmt) : lowerModule body = lowerModuleRef body := by
  unfold lowerModule lowerModuleRef
  simp only [Id.run]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize body.toList = l
  rw [show ∀ f, forIn (m := Id) l ([] : List (Va (List ModItem))) f =
      forIn l (#[] : Array (Va (List ModItem))).toList f from fun _ => rfl]
  generalize (#[] : Array (Va (List ModItem))) = a
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    cases x <;> simp only [pure_bind, ← Array.toList_push] <;> exact ih _

end StrataPython.Admission.PyLateV0

end
