/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyEnv
import StrataDyn.Env.WF
meta import StrataDynTest.Lower.ToyEnv
import StrataDyn.DSL
import StrataDyn.Core.Admit
meta import StrataDyn.Core.Admit

set_option autoImplicit false

/-!
# What a policy and a source may ask of a target

## A Core primitive represents a source primitive of its own parameters

`#dyn_core_env` admits a Core primitive as the representation of a source primitive only if it
takes the source primitive's parameters, of the same kinds: the image stands wherever the source
type stands, applied to its arguments.  `toy.Value` takes none, so the policy that represents it
by unapplied `base.Sequence`, which takes a type, is refused before anything is generated, and
the one that represents it by `base.Int` is admitted.  `Toy` declares no datatype, so no field
mentions the primitive: the refusal is the admission's, not a field's.

## A target's datatypes are what the conversion's correctness covers

`#dyn_core_env` refuses, by the admission (`Core.Ref.admit`) of the environment it declared, a
source whose datatypes' images the correctness of the conversion to Core does not cover: a
recursive datatype, a mutual group, a datatype with parameters, and a field that holds a
reference or a closure, the policy's datatypes' fields too.  It refuses before generating a field
that names a datatype declared after its own, which no environment could declare.

## A target's threaded heap is what the conversion's correctness covers

The admission also refuses a policy whose state variable holds a reference or a closure, and an
object with a field of a type without an initial value.  A target a later step fails to make,
such as one with a global of such a type, is undone as a refused one is.  Before
generating, `#dyn_core_env` refuses a datatype that the target declares under the name of the
policy's datatype, or of an object's reference type, besides the policy's own: the reference
must be the one constructor holding the address that the generator gives the object.  Two state
variables of one name are refused too (`StrataDynTest/Lower/ToyEnvTest.lean` pins a global named
as the counter or as a field's map).  These would declare a name twice, so no environment would
be made.
-/

namespace Strata.Dyn.LowerTest.CoreEnvPolicy

private def int : TypeExpr.Raw := .app Base.Int.name #[]

/-- `toy.Value` as unapplied `base.Sequence`, with one global. -/
def seqPolicy : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Sequence.name)]
  globals := #[{ name := "count", type := int }]

/-- `toy.Value` as `base.Int`, with one global. -/
def intPolicy : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]
  globals := #[{ name := "count", type := int }]

/--
error: `base.Sequence`, the representation of `toy.Value`, takes the parameters [a type], but `toy.Value` takes []
-/
#guard_msgs in
#dyn_core_env SeqToy for Toy (policy := seqPolicy)

#dyn_core_env IntToy for Toy (policy := intPolicy)

example : Core.Target IntToy.env := inferInstance

#guard (Core.Target.policy IntToy.env).representation? Toy.Value.name matches
  some (.primitive _)

-- Only the generator seals a target (`Core.Target.Seal`): a module that imports
-- `Core/Policy.lean` plainly cannot write one by hand.
/--
error: Invalid `⟨...⟩` notation: Constructor for `Strata.Dyn.Core.Target.Seal` is marked as private
-/
#guard_msgs in
instance : Core.Target Toy.env := ⟨intPolicy, ⟨⟩⟩

-- A target's seal is evidence for its own environment and policy only: replacing the policy
-- keeps the seal of the old pair, which does not seal the new one.  Twin: the target rebuilt
-- from its own policy and seal.
/--
error: Type mismatch
  Core.Target.sealed
has type
  Core.Target.Seal IntToy.env (Core.Target.policy IntToy.env)
but is expected to have type
  Core.Target.Seal IntToy.env seqPolicy
-/
#guard_msgs in
example : Core.Target IntToy.env :=
  { (inferInstance : Core.Target IntToy.env) with policy := seqPolicy }

example : Core.Target IntToy.env :=
  ⟨Core.Target.policy IntToy.env, Core.Target.sealed⟩

/-- The number of datatype groups an environment declares. -/
private def dataGroups (e : Env Unit) : Nat :=
  (e.entries.filter fun | .data _ => true | _ => false).size

-- `Toy` adds no datatype to the base's, so no datatype's field mentions `toy.Value`.
#guard dataGroups Toy.env == dataGroups base

/-- A source with a recursive datatype. -/
environment Chain extends Base where
  namespace chain
  data Chain where
    | stop
    | step (next : Chain)
  end chain

/--
error: the target is not admitted: the field next of .core.Chain names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreChain for Chain (policy := { primitives := #[] })

-- A refused target leaves no declaration: the environment is undone with the refusal.
/-- error: Unknown identifier `CoreChain.env` -/
#guard_msgs in
#check CoreChain.env

/-- A source with a mutual group. -/
environment EvenOdd extends Base where
  namespace parity
  mutual
    data Even where
      | zero
      | succ (pred : Odd)
    data Odd where
      | next (pred : Even)
  end
  end parity

/--
error: the target is not admitted: .core.Even is in a mutual group: a target declares its datatypes one at a time
-/
#guard_msgs in
#dyn_core_env CoreEvenOdd for EvenOdd (policy := { primitives := #[] })

/-- A source with a datatype of a parameter. -/
environment Boxes extends Base where
  namespace boxes
  data Box (+a) where
    | box (v : a)
  end boxes

/--
error: the target is not admitted: .core.Box takes type parameters: a target's datatypes take none
-/
#guard_msgs in
#dyn_core_env CoreBoxes for Boxes (policy := { primitives := #[] })

/-- A source with a field of a reference. -/
environment Holders extends Base where
  namespace holders
  open base
  data RefHolder where
    | holdRef (r : Ref Int)
  end holders

/--
error: the target is not admitted: the field r of .core.RefHolder names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreHolders for Holders (policy := { primitives := #[] })

/-- A source with a field of a closure. -/
environment Closures extends Base where
  namespace closures
  open base
  data FnHolder where
    | holdFn (f : Fn [Int] Int)
  end closures

/--
error: the target is not admitted: the field f of .core.FnHolder names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreClosures for Closures (policy := { primitives := #[] })

/-- A source with two datatypes, the second with an integer field and a field of the first: the
twin of the five refusals above, which generates. -/
environment Plain extends Base where
  namespace plain
  open base
  data First where
    | first
  data Second where
    | second (n : Int) (f : First)
  end plain

#dyn_core_env CorePlain for Plain (policy := { primitives := #[] })

example : Core.Target CorePlain.env := inferInstance

/-- The primitive `src` as a datatype `Held` of one constructor whose field is of `ty`. -/
def heldPolicy (src : Name) (ty : TypeExpr.Raw) : Core.Policy where
  primitives := #[(src, .datatype
    { name := "Held", ctors := #[{ name := "held", fields := #[{ name := "x", type := ty }] }] })]

-- A policy's own datatype is refused as a source's is: a field that holds a reference or a
-- closure.  Twin: `intPolicy`, which represents `toy.Value` by `base.Int`.
/--
error: the target is not admitted: the field x of .core.Held names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreHeldRef for Toy (policy := heldPolicy Toy.Value.name (.app Base.Ref.name #[int]))

/--
error: the target is not admitted: the field x of .core.Held names its own datatype or a later one, or holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreHeldFn for Toy
  (policy := heldPolicy Toy.Value.name (.app Base.Fn.name #[.list #[int], int]))

/-- `heldPolicy` at `ty` with a global map keyed by `core.Held`. -/
def keyedPolicy (ty : TypeExpr.Raw) : Core.Policy :=
  let held : TypeExpr.Raw := .app (Core.Policy.targetName { primitives := #[] } "Held") #[]
  { heldPolicy Toy.Value.name ty with
    globals := #[{ name := "m", type := Core.Policy.mapType held int }] }

-- A global map keyed by a datatype that holds a float is refused: Dyn compares its keys by the
-- float's `==`, which no NaN satisfies, and Core by identity.  Twin: the datatype holding an
-- integer.
/--
error: the target is not admitted: m holds a map keyed by a type that holds a Float64, whose keys Dyn compares by ==, which no NaN satisfies, and Core by identity
-/
#guard_msgs in
#dyn_core_env CoreFloatKeyed for Toy (policy := keyedPolicy (.app Base.Float64.name #[]))

#dyn_core_env CoreIntKeyed for Toy (policy := keyedPolicy int)

/-- A source with a primitive and a datatype `Thing`. -/
environment Things extends Base where
  namespace things
  type Value
  data Thing where
    | thing
  end things

/-- `Thing`'s image, `core.Thing`. -/
def thingImage : TypeExpr.Raw := .app (Core.Policy.targetName { primitives := #[] } "Thing") #[]

-- The policy's datatypes are declared before the source's images, so a field of an image is
-- refused, as declared after the datatype that uses it.
/--
error: the field `x` of `held` in `core.Held` is of `core.Thing`, which names `core.Thing`, declared after it: a target declares a datatype before its uses
-/
#guard_msgs in
#dyn_core_env CoreThings for Things (policy := heldPolicy Things.Value.name thingImage)

/-- A global that holds a cell. -/
def cellGlobal : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]
  globals := #[{ name := "cell", type := .app Base.Ref.name #[int] }]

/--
error: the target is not admitted: the state variable cell holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreCellGlobal for Toy (policy := cellGlobal)

/-- A global that holds a closure. -/
def fnGlobal : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]
  globals := #[{ name := "f", type := .app Base.Fn.name #[.list #[int], int] }]

/--
error: the target is not admitted: the state variable f holds a reference or a closure
-/
#guard_msgs in
#dyn_core_env CoreFnGlobal for Toy (policy := fnGlobal)

/-- `toy.Value` as `base.Int`, with one object `Obj` whose one field `x` is of `ty`. -/
def objectPolicy (ty : TypeExpr.Raw) : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]
  objects := #[{ name := "Obj", fields := #[{ name := "x", type := ty }] }]

-- A new object writes each field's initial value, and `base.Float64` has none, so the target is
-- not admitted at the new object.  Twin: an integer field.
/--
error: the target is not admitted: .core.heapNew_Obj is a generated operation the conversion does not cover: a datatype's needs its fields plain, an object's a reference type of one address, and a new object an initial value for every field
-/
#guard_msgs in
#dyn_core_env CoreFloatField for Toy (policy := objectPolicy (.app Base.Float64.name #[]))

#dyn_core_env CoreIntField for Toy (policy := objectPolicy int)

/-- `toy.Value` as `base.Int`, with one global `f` of `ty`. -/
def globalPolicy (ty : TypeExpr.Raw) : Core.Policy where
  primitives := #[(Toy.Value.name, .primitive Base.Int.name)]
  globals := #[{ name := "f", type := ty }]

-- A global of `base.Float64` is admitted, but the target's initial world has no value for it, so
-- a later step fails, and the generator undoes the target with the environment: nothing of it
-- is left, and the same name generates under an integer global.
/-- error: `base.Float64`, the type of a field or a state variable, has no initial value -/
#guard_msgs in
#dyn_core_env CoreFloatGlobal for Toy (policy := globalPolicy (.app Base.Float64.name #[]))

/-- error: Unknown identifier `CoreFloatGlobal.env` -/
#guard_msgs in
#check CoreFloatGlobal.env

#dyn_core_env CoreFloatGlobal for Toy (policy := globalPolicy int)

example : Core.Target CoreFloatGlobal.env := inferInstance

/-- An object `Value` whose reference type is also the primitive's datatype `Value`, of one
constructor `RefValue` holding an integer: the source could build `RefValue(-1)`, a reference no
allocation made, which the conversion's ban of forged references (`core.refValue`) does not see. -/
def renamedRef : Core.Policy where
  primitives := #[(Toy.Value.name, .datatype {
    name := "Value"
    ctors := #[{ name := "RefValue", fields := #[{ name := "addr", type := int }] }] })]
  objects := #[{ name := "Value", fields := #[] }]

/--
error: `core.Value`, the reference type of the object `Value`, is also the datatype of the constructors `RefValue`: an object's reference type is its own, of the one constructor `core.refValue` holding the address
-/
#guard_msgs in
#dyn_core_env CoreRenamedRef for Toy (policy := renamedRef)

/-- `renamedRef`'s target, built by hand: the representation datatype `core.Value`, of the one
constructor `RefValue` holding an integer, standing for the object `Value`'s reference type. -/
environment RenamedRef extends Core.Vocab where
  namespace core
  open base
  data Value where
    | RefValue (addr : Int)
  end core

-- The admission refuses it, at the object's reference type, which the generator's refusal above
-- keeps from a target.  Twin: `CoreToy`, whose reference types are the policy's
-- (`StrataDynTest/Lower/AdmitTest.lean`).
/--
info: some ".core.Value, a datatype the policy describes, is not the target's datatype of its name"
-/
#guard_msgs in
#eval Core.Ref.admitText? RenamedRef.env renamedRef

/-- A source with a primitive and a datatype `Pair`. -/
environment Twin extends Base where
  namespace twin
  type Value
  data Pair where
    | pair
  end twin

/-- `twin.Value` as a datatype `Pair`, the name of the source's datatype's image. -/
def pairPolicy : Core.Policy where
  primitives := #[(Twin.Value.name, .datatype { name := "Pair", ctors := #[{ name := "one" }] })]

/--
error: `core.Pair`, the representation of `twin.Value`, is also the datatype of the constructors `pair`: the policy's datatype is the target's datatype of its name
-/
#guard_msgs in
#dyn_core_env CoreTwin for Twin (policy := pairPolicy)

/-- `toy.Value` as a datatype named as the vocabulary's map. -/
def mapNamed : Core.Policy where
  primitives := #[(Toy.Value.name, .datatype { name := "Map", ctors := #[{ name := "one" }] })]

/--
error: `core.Map`, the representation of `toy.Value`, is named as a type of the base or the vocabulary: the policy's datatypes take names of their own
-/
#guard_msgs in
#dyn_core_env CoreMapNamed for Toy (policy := mapNamed)

/-- `toy.Value` as a datatype named as the base's unit, under the base's namespace. -/
def unitNamed : Core.Policy where
  primitives := #[(Toy.Value.name, .datatype { name := "Unit", ctors := #[{ name := "one" }] })]
  targetNamespace := "base"

/--
error: `base.Unit`, the representation of `toy.Value`, is named as a type of the base or the vocabulary: the policy's datatypes take names of their own
-/
#guard_msgs in
#dyn_core_env CoreUnitNamed for Toy (policy := unitNamed)

-- The admission admits the targets generated here (`Core.Ref.admit`).
#guard (Core.Ref.admitText? IntToy.env (Core.Target.policy IntToy.env)).isNone
#guard (Core.Ref.admitText? CorePlain.env (Core.Target.policy CorePlain.env)).isNone

end Strata.Dyn.LowerTest.CoreEnvPolicy
