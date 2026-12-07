/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Admit.Heads

set_option autoImplicit false

/-!
# The description of a generated environment, as data

A **description** (`Desc`) is the part of a Core-shaped environment that `#dyn_core_env`
generates, as plain data: its datatypes, in order, each constructor with its fields' tags; its
state variables with their tags and frozen marks; the counter's position; its object types; and
each generated operation by name with what it is (`Desc.Gen`).  The `i`th datatype has the head
`i + firstHead`, after the base's and the vocabulary's; a field's tag is plain below a head when
it names only the base's and the vocabulary's types and earlier datatypes, and no ref or closure
(`Desc.plainBelow`).
-/

namespace Strata.Dyn.Core.Ref

open Exec

@[expose] public section

/-! ## The description -/

/-- A constructor of a generated datatype: its instruction's name, and its fields' names and
tags. -/
structure Desc.Ctor where
  name : Name
  fields : List (String × Ty)
  deriving DecidableEq, Repr

/-- The tags of a constructor's fields, its instruction's operands and its case's payload. -/
abbrev Desc.Ctor.tags (c : Desc.Ctor) : List Ty := c.fields.map (·.2)

/-- A generated datatype, without parameters: its name and its constructors, in order. -/
structure Desc.Data where
  name : Name
  ctors : List Desc.Ctor
  deriving DecidableEq, Repr

/-- A state variable: its name, its tag, and whether the policy freezes it (a frozen global no call
or havoc changes; a frozen field's map a call writes, as any field's). -/
structure Desc.Var where
  name : String
  tag : Ty
  frozen : Bool
  deriving DecidableEq, Repr

/-- An object type: the datatype of its references, by position, and the state variable of each
field's map, by position. -/
structure Desc.Object where
  ref : Nat
  fields : List Nat
  deriving DecidableEq, Repr

/-- What a generated operation is, by the positions of what it is about. -/
inductive Desc.Gen where
  /-- The constructor `ctor` of the datatype `data`. -/
  | ctor (data ctor : Nat)
  /-- The case instruction of the datatype `data`. -/
  | case (data : Nat)
  /-- The tester of the constructor `ctor` of `data`. -/
  | tester (data ctor : Nat)
  /-- The guarded selector of the field `field` of the constructor `ctor` of `data`. -/
  | selector (data ctor field : Nat)
  /-- The initial value of `data`, its first constructor without fields. -/
  | initial (data : Nat)
  /-- The read of the state variable `var`. -/
  | varGet (var : Nat)
  /-- The write of the state variable `var`. -/
  | varSet (var : Nat)
  /-- The constant map of the key tag `key`, at any value type. -/
  | mapConst (key : Ty)
  /-- A new object of the object type `obj`. -/
  | heapNew (obj : Nat)
  /-- The read of the field `field` of an object of `obj`. -/
  | heapGet (obj field : Nat)
  /-- The write of the field `field` of an object of `obj`. -/
  | heapSet (obj field : Nat)
  deriving DecidableEq, Repr

/-- **The generated part of a Core-shaped environment**: its datatypes, its state variables, the
allocation counter's position among them if it has objects, its object types, and its generated
operations by name. -/
structure Desc where
  datas : List Desc.Data
  vars : List Desc.Var
  counter : Option Nat
  objects : List Desc.Object
  ops : List (Name × Desc.Gen)
  deriving DecidableEq, Repr

/-- The first head of a generated datatype. -/
abbrev firstHead : Nat := 11

namespace Desc

variable (d : Desc)

/-- The head of each type: the base's and the vocabulary's, then the datatypes `names` by
position. -/
def headOf (names : List Name) (n : Name) : Option Nat :=
  match Ref.head n with
  | some h => some h
  | none => (names.findIdx? (· == n)).map (· + firstHead)

/-- The head of each type: the base's and the vocabulary's, then the datatypes by position. -/
def head (n : Name) : Option Nat := headOf (d.datas.map (·.name)) n

/-- The tag of the `i`th datatype. -/
abbrev dataTag (i : Nat) : Ty := .app (i + firstHead) []

/-! ## Plain tags -/

/-- How many arguments a head of the base's, the vocabulary's or a datatype's takes:
`Sequence` one, `Except` and `Map` two, every other none. -/
def arity (h : Nat) : Nat := if h = 7 then 1 else if h = 8 ∨ h = 10 then 2 else 0

mutual
/-- Whether a tag is a field's that holds no ref or closure, of the base's, the vocabulary's and
the datatypes' heads below `k`: every head at least `2` and below `k`, at its arity. -/
def plainBelow (k : Nat) : Ty → Bool
  | .app h args => 2 ≤ h && h < k && args.length == arity h && plainBelowAll k args
  | .list _ => false

/-- `plainBelow` of each tag. -/
def plainBelowAll (k : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => plainBelow k t && plainBelowAll k ts
end

/-- Whether every field of the datatype `dt` is `plainBelow k`. -/
def Data.plain (k : Nat) (dt : Data) : Bool := dt.ctors.all fun c => plainBelowAll k c.tags

mutual
/-- Whether a tag holds a ref or a closure, at any depth: a head below `2`. -/
def holdsHandle : Ty → Bool
  | .app h args => h < 2 || holdsHandleAll args
  | .list ts => holdsHandleAll ts

/-- `holdsHandle` of some tag. -/
def holdsHandleAll : List Ty → Bool
  | [] => false
  | t :: ts => holdsHandle t || holdsHandleAll ts
end

/-! ## What an operation needs

A generated operation needs its datatype plain below its head, an initial value for every field a
new object fills, a reference type of one integer field, field maps keyed by references, and a
counter at the integers; `shape?` gives the shape the operation of a row is declared at where it
has what it needs, and none where it has not.  The instruction check reads it. -/

/-- The datatype at `i`, if its fields are plain below its head. -/
def dataOk? (i : Nat) : Option Data :=
  match d.datas[i]? with
  | some dt => if dt.plain (i + firstHead) then some dt else none
  | none => none

/-- Whether the tag `t` has an initial value, as the generator gives one: the unit, the Booleans,
the integers, the strings and the sequences; a map whose values have one; and a datatype with a
constructor without fields. -/
def hasInitial : Ty → Bool
  | .app 2 [] | .app 3 [] | .app 4 [] | .app 6 [] | .app 7 [_] => true
  | .app 10 [_, v] => hasInitial v
  | .app (i + 11) [] => (d.dataOk? i).any (·.ctors.any (·.fields.isEmpty))
  | _ => false

/-- Whether the datatype at `r` is a reference type: one constructor whose one field is an
integer, the address. -/
def isRef (r : Nat) : Bool :=
  match d.dataOk? r with
  | some dt => match dt.ctors with
    | [c] => c.tags == [tInt]
    | _ => false
  | none => false

/-- The value tag of the field map at the state variable `x`, keyed by references of the type at
`r`. -/
def fieldTag? (r x : Nat) : Option Ty :=
  match d.vars[x]? with
  | some v => match v.tag with
    | .app 10 [k, t] => if k = dataTag r then some t else none
    | _ => none
  | none => none

/-- Whether the counter, if there is one, is at the integers. -/
def counterOk : Bool := d.counter.any fun c => d.vars[c]?.any (·.tag == tInt)

/-- **The shape the operation of the row `g` is declared at**, at no type arguments, none where the
description gives it none: a datatype's operations at a plain datatype, its constructor and field
in range; a state variable's read and write in range; a new object with the counter, its reference
type and an initial value for every field; a field's read with its field map, and its write with
the reference type as well.  A constant map has none at no type arguments: it takes the value's
tag. -/
def shape? : Gen → Option Shape
  | .ctor i j => (d.dataOk? i).bind fun dt => dt.ctors[j]?.map fun c => insnShape c.tags (dataTag i)
  | .case i => (d.dataOk? i).map fun dt => ⟨[dataTag i], none, none, dt.ctors.map Ctor.tags, []⟩
  | .tester i _ => (d.dataOk? i).map fun _ => insnShape [dataTag i] tBool
  | .selector i j k => (d.dataOk? i).bind fun dt => dt.ctors[j]?.bind fun c =>
      c.tags[k]?.map fun t => insnShape [dataTag i] t
  | .initial i => (d.dataOk? i).bind fun dt =>
      if dt.ctors.any (·.fields.isEmpty) then some (insnShape [] (dataTag i)) else none
  | .varGet x => d.vars[x]?.map fun v => insnShape [] v.tag
  | .varSet x => d.vars[x]?.map fun v => insnShape [v.tag] tUnit
  | .mapConst _ => none
  | .heapNew o => d.objects[o]?.bind fun obj =>
      if d.counterOk && d.isRef obj.ref &&
          obj.fields.all fun x => (d.fieldTag? obj.ref x).any d.hasInitial then
        some (insnShape [] (dataTag obj.ref))
      else none
  | .heapGet o f => d.objects[o]?.bind fun obj => obj.fields[f]?.bind fun x =>
      (d.fieldTag? obj.ref x).map fun t => insnShape [dataTag obj.ref] t
  | .heapSet o f => d.objects[o]?.bind fun obj =>
      if d.isRef obj.ref then
        obj.fields[f]?.bind fun x =>
          (d.fieldTag? obj.ref x).map fun t => insnShape [dataTag obj.ref, t] tUnit
      else none

end Desc

end

end Strata.Dyn.Core.Ref
