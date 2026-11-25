/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import Std.Data.HashMap

set_option autoImplicit false

/-!
# Two regions that are equal up to the names of their values and blocks

`clauseMatch` says whether two contract regions of two functions are the same code: block by block
in order, instruction by instruction, each block ending the same way. Only the values and the
blocks that the regions themselves define are renamed, each one-to-one: block labels, block
parameters and instruction results. The functions' parameters are matched by position, so the two
regions read the same parameter at each place. Everything else is compared as it is: the names of
the instructions, every constant (strings, integers, booleans, floats by their bits, and function
and ghost references), and the types of the values. An instruction with type arguments never
matches: the regions that the front end compares hold none, so this only refuses more.

A front end uses it to check that a clause has the exact form that a configuration gives for it.

The walk visits each block and instruction of the first region once, with one hash map per
direction for the renaming, so its cost is linear in the regions' size.
-/

namespace Strata.Dyn.Verify.RegionMatch

public section

variable {env : Env Unit} {α : Type}

@[expose] section

/-- A renaming between the values and the labels of two bodies, one-to-one: a map in each
direction. -/
structure Renaming where
  vals : Std.HashMap Nat Nat := {}
  valsBack : Std.HashMap Nat Nat := {}
  labels : Std.HashMap Name Name := {}
  labelsBack : Std.HashMap Name Name := {}
  deriving Inhabited

/-- `ρ` with the value `a` of the first body renamed to the value `b` of the second; none if
either is already renamed, so that the renaming stays one-to-one. -/
def Renaming.bindVal (ρ : Renaming) (a b : ValId) : Option Renaming :=
  if ρ.vals.contains a.id || ρ.valsBack.contains b.id then none
  else some { ρ with vals := ρ.vals.insert a.id b.id, valsBack := ρ.valsBack.insert b.id a.id }

/-- `ρ` with the label `a` renamed to `b`; none if either is already renamed or is a body's exit. -/
def Renaming.bindLabel (ρ : Renaming) (a b : Label) : Option Renaming :=
  if a == Label.exit || b == Label.exit || ρ.labels.contains a.name || ρ.labelsBack.contains b.name
  then none
  else some { ρ with labels := ρ.labels.insert a.name b.name, labelsBack := ρ.labelsBack.insert b.name a.name }

/-- Whether `ρ` renames the value `a` to `b`. -/
def Renaming.val (ρ : Renaming) (a b : ValId) : Bool := ρ.vals[a.id]? == some b.id

/-- Whether `ρ` renames each value of `as` to the value of `bs` at its position. -/
def Renaming.valList (ρ : Renaming) : List ValId → List ValId → Bool
  | [], [] => true
  | a :: as, b :: bs => ρ.val a b && ρ.valList as bs
  | _, _ => false

/-- Whether `ρ` renames the label `a` to `b`: both a body's exit, or a renamed pair. -/
def Renaming.label (ρ : Renaming) (a b : Label) : Bool :=
  if a == Label.exit || b == Label.exit then a == b else ρ.labels[a.name]? == some b.name

/-- Whether `ρ` renames each target of `as` to the target of `bs` at its position: its label and
its bound arguments. -/
def Renaming.targets (ρ : Renaming) : List Target.Raw → List Target.Raw → Bool
  | [], [] => true
  | a :: as, b :: bs => ρ.label a.label b.label && ρ.valList a.args.toList b.args.toList &&
    ρ.targets as bs
  | _, _ => false

/-- `ρ` with each declaration of `as` renamed to the one of `bs` at its position, each pair of the
same type; none if the lists differ in length, a type differs, or a renaming clashes. -/
def Renaming.bindDecls (ρ : Renaming) : List (ValDecl env) → List (ValDecl env) → Option Renaming
  | [], [] => some ρ
  | a :: as, b :: bs =>
    if a.type == b.type then (ρ.bindVal a.id b.id).bind (·.bindDecls as bs) else none
  | _, _ => none

/-- `ρ` with the label of each block of `as` renamed to the label of the block of `bs` at its
position; none if the lists differ in length or a renaming clashes. -/
def Renaming.bindLabels (ρ : Renaming) : List (Block env α) → List (Block env α) → Option Renaming
  | [], [] => some ρ
  | a :: as, b :: bs => (ρ.bindLabel a.label b.label).bind (·.bindLabels as bs)
  | _, _ => none

/-- Whether two constants are the same literal: floats by their bits. -/
def constEq : Const → Const → Bool
  | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | .str a, .str b => a == b
  | .func a, .func b => a == b
  | .ghost a, .ghost b => a == b
  | _, _ => false

mutual

/-- `ρ`, extended by the instruction `a` matching `b`: the same constant, or the same operation
without type arguments, on renamed operands and to renamed targets, with matching regions; then
its result renamed. None if they don't match. -/
def insnMatch (ρ : Renaming) : Instruction env α → Instruction env α → Option Renaming
  | .const _ d₁ c₁, .const _ d₂ c₂ =>
    if constEq c₁ c₂ && d₁.type == d₂.type then ρ.bindVal d₁.id d₂.id else none
  | .apply _ d₁ r₁ ts₁ args₁ ks₁ ⟨rs₁⟩, .apply _ d₂ r₂ ts₂ args₂ ks₂ ⟨rs₂⟩ =>
    if r₁.name == r₂.name && ts₁.args.isEmpty && ts₂.args.isEmpty && d₁.type == d₂.type &&
        ρ.valList args₁.toList args₂.toList && ρ.targets ks₁.toList ks₂.toList then
      match regionsMatch ρ rs₁ rs₂ with
      | some ρ => ρ.bindVal d₁.id d₂.id
      | none => none
    else none
  | _, _ => none

/-- `insnMatch` of each instruction of `as` with the one of `bs` at its position. -/
def insnsMatch (ρ : Renaming) : List (Instruction env α) → List (Instruction env α) → Option Renaming
  | [], [] => some ρ
  | a :: as, b :: bs =>
    match insnMatch ρ a b with
    | some ρ => insnsMatch ρ as bs
    | none => none
  | _, _ => none

/-- `ρ`, extended by each block of `as` matching the block of `bs` at its position, whose labels
`ρ` already renames: renamed parameters of the same types, matching instructions, and the same
terminator, on renamed operands and to renamed targets, with matching regions. -/
def blocksMatch (ρ : Renaming) : List (Block env α) → List (Block env α) → Option Renaming
  | [], [] => some ρ
  | ⟨l₁, ps₁, ⟨is₁⟩, .apply _ r₁ ts₁ args₁ ks₁ ⟨trs₁⟩, _⟩ :: bs₁,
    ⟨l₂, ps₂, ⟨is₂⟩, .apply _ r₂ ts₂ args₂ ks₂ ⟨trs₂⟩, _⟩ :: bs₂ =>
    if !ρ.label l₁ l₂ then none
    else match ρ.bindDecls ps₁.toList ps₂.toList with
    | none => none
    | some ρ => match insnsMatch ρ is₁ is₂ with
      | none => none
      | some ρ =>
        if r₁.name == r₂.name && ts₁.args.isEmpty && ts₂.args.isEmpty &&
            ρ.valList args₁.toList args₂.toList && ρ.targets ks₁.toList ks₂.toList then
          match regionsMatch ρ trs₁ trs₂ with
          | some ρ => blocksMatch ρ bs₁ bs₂
          | none => none
        else none
  | _, _ => none

/-- `ρ`, extended by each region of `as` matching the region of `bs` at its position: the same
number of blocks, whose labels are renamed in order, each block matching. -/
def regionsMatch (ρ : Renaming) : List (Region env α) → List (Region env α) → Option Renaming
  | [], [] => some ρ
  | ⟨⟨bs₁⟩⟩ :: rs₁, ⟨⟨bs₂⟩⟩ :: rs₂ =>
    match ρ.bindLabels bs₁ bs₂ with
    | none => none
    | some ρ => match blocksMatch ρ bs₁ bs₂ with
      | some ρ => regionsMatch ρ rs₁ rs₂
      | none => none
  | _, _ => none

end

/-- Whether the clause region `a` of a function with parameters `pa` is the clause region `b` of a
function with parameters `pb`, up to the names of the values and blocks that the regions define:
the parameters are matched by position, and must have the same types. -/
def clauseMatch (pa pb : Array (ValDecl env)) (a b : Region env α) : Bool :=
  match ({} : Renaming).bindDecls pa.toList pb.toList with
  | some ρ => (regionsMatch ρ [a] [b]).isSome
  | none => false

end

end -- public section

end Strata.Dyn.Verify.RegionMatch
