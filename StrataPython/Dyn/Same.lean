/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import StrataDyn.Attr
import StrataDyn.Build
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Comparing modules part by part

`Func.same eqA f g` decides whether two functions are the same in every part: name, parameters,
return type, body, contract, value names and annotation, with `eqA` comparing annotations. Nothing
goes through the printer, which leaves out the annotations of instructions. `Info.same` compares an
`Info` by its source range and its attributes; a float constant is compared by its bits.
-/

namespace StrataPython.Dyn.Same

open Strata.Dyn

public section

variable {env : Env Unit} {α : Type}

def Const.same : Const → Const → Bool
  | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | .str a, .str b => a == b
  | .func a, .func b => a == b
  | .ghost a, .ghost b => a == b
  | _, _ => false

mutual

def AttrValue.same : AttrValue → AttrValue → Bool
  | .const a, .const b => Const.same a b
  | .list ⟨as⟩, .list ⟨bs⟩ => AttrValue.sameList as bs
  | .record ⟨fs⟩, .record ⟨gs⟩ => AttrValue.sameFields fs gs
  | _, _ => false

def AttrValue.sameList : List AttrValue → List AttrValue → Bool
  | [], [] => true
  | a :: as, b :: bs => AttrValue.same a b && AttrValue.sameList as bs
  | _, _ => false

def AttrValue.sameFields : List (Name × AttrValue) → List (Name × AttrValue) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && AttrValue.same a b && AttrValue.sameFields as bs
  | _, _ => false

end

/-- Two annotations with the same source range and the same attributes. -/
def Info.same (a b : Info) : Bool :=
  a.range == b.range && a.attrs.size == b.attrs.size &&
    (a.attrs.zip b.attrs).all fun ((n, x), (m, y)) => n == m && AttrValue.same x y

/-- Type arguments of two instructions, at their scopes. -/
def typeArgsSame {s t : Array Kind} (a : Array (TypeArg env s)) (b : Array (TypeArg env t)) : Bool :=
  if h : s = t then (h ▸ a) == b else false

def Target.same (k l : Target.Raw) : Bool := k.label == l.label && k.args == l.args

variable (eqA : α → α → Bool)

mutual

def Instruction.same : Instruction env α → Instruction env α → Bool
  | .const i d c, .const j e k => eqA i j && d == e && Const.same c k
  | .apply i d r ta args succs ⟨rs⟩, .apply j e q tb args' succs' ⟨qs⟩ =>
    eqA i j && d == e && r.name == q.name && typeArgsSame ta.args tb.args && args == args' &&
      succs.size == succs'.size && (succs.zip succs').all (fun (k, l) => Target.same k l) &&
      Region.sameList rs qs
  | _, _ => false

def Instruction.sameList : List (Instruction env α) → List (Instruction env α) → Bool
  | [], [] => true
  | a :: as, b :: bs => Instruction.same a b && Instruction.sameList as bs
  | _, _ => false

def Terminator.same : Terminator env α → Terminator env α → Bool
  | .apply i r ta args succs ⟨rs⟩, .apply j q tb args' succs' ⟨qs⟩ =>
    eqA i j && r.name == q.name && typeArgsSame ta.args tb.args && args == args' &&
      succs.size == succs'.size && (succs.zip succs').all (fun (k, l) => Target.same k l) &&
      Region.sameList rs qs

def Block.same : Block env α → Block env α → Bool
  | ⟨l, ps, ⟨is⟩, t, i⟩, ⟨m, qs, ⟨js⟩, u, j⟩ =>
    l == m && ps == qs && Instruction.sameList is js && Terminator.same t u && eqA i j

def Block.sameList : List (Block env α) → List (Block env α) → Bool
  | [], [] => true
  | a :: as, b :: bs => Block.same a b && Block.sameList as bs
  | _, _ => false

def Region.sameList : List (Region env α) → List (Region env α) → Bool
  | [], [] => true
  | ⟨⟨as⟩⟩ :: rs, ⟨⟨bs⟩⟩ :: qs => Block.sameList as bs && Region.sameList rs qs
  | _, _ => false

end

/-- Two bodies with the same blocks, in the same order. -/
def Body.same (a b : Array (Block env α)) : Bool := Block.sameList eqA a.toList b.toList

def Clause.same (a b : Clause env α) : Bool :=
  Body.same eqA a.region.blocks b.region.blocks && a.free == b.free && a.message == b.message

def FrameEntry.same : FrameEntry env α → FrameEntry env α → Bool
  | .cell v, .cell w => v == w
  | .region r, .region q => Body.same eqA r.blocks q.blocks
  | _, _ => false

def Frame.same : Option (Array (FrameEntry env α)) → Option (Array (FrameEntry env α)) → Bool
  | none, none => true
  | some a, some b => a.size == b.size && (a.zip b).all fun (x, y) => FrameEntry.same eqA x y
  | _, _ => false

def Contract.same (a b : Contract env α) : Bool :=
  a.requires.size == b.requires.size &&
    (a.requires.zip b.requires).all (fun (x, y) => Clause.same eqA x y) &&
  a.ensures.size == b.ensures.size &&
    (a.ensures.zip b.ensures).all (fun (x, y) => Clause.same eqA x y) &&
  Frame.same eqA a.reads b.reads && Frame.same eqA a.writes b.writes

/-- Two ghosts that are the same in every part. -/
def Ghost.same (a b : Ghost env α) : Bool :=
  a.name == b.name && a.type == b.type && a.names == b.names && eqA a.info b.info &&
    a.init.isSome == b.init.isSome && a.invariant.isSome == b.invariant.isSome &&
    Region.sameList eqA a.regions b.regions

/-- Two functions that are the same in every part. -/
def Func.same (f g : Func env α) : Bool :=
  f.name == g.name && f.params == g.params && f.retType == g.retType && f.extern == g.extern &&
    Body.same eqA f.blocks g.blocks && Contract.same eqA f.contract g.contract &&
    f.names == g.names && eqA f.info g.info

/-- Where two functions first differ, for a message. -/
def Func.diff? (f g : Func env α) : Option String :=
  if f.name != g.name then some "the name"
  else if !(f.params == g.params && f.retType == g.retType && f.extern == g.extern) then
    some "the signature"
  else if !Body.same eqA f.blocks g.blocks then
    match (f.blocks.zip g.blocks).find? (fun (a, b) => !Block.same eqA a b) with
    | some (a, _) => some s!"the block {Strata.Dyn.Build.nameText a.label.name}"
    | none => some "the number of blocks"
  else if !Contract.same eqA f.contract g.contract then some "the contract"
  else if f.names != g.names then some "the value names"
  else if !eqA f.info g.info then some "the annotation"
  else none

end

end StrataPython.Dyn.Same
