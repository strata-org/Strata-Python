/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Name

set_option autoImplicit false

/-!
# Why a generated environment is refused

`Refusal` names the declaration of a generated environment and its policy that the admission
refuses (`StrataDyn/Core/Admit.lean`): its description (`StrataDyn/Core/Admit/Reader.lean`), the
instruction check, the coverage of the conversion's types and dispatch, and what the threaded heap
needs.  `Refusal.text` says it as a sentence.
-/

namespace Strata.Dyn.Core.Ref

public section

/-- Why a generated environment, with its policy, is not admitted. -/
inductive Refusal where
  | mutualGroup (name : Name)
  | primitiveAsDatatype (name : Name)
  | parameters (name : Name)
  | noTag (what : String)
  | fieldNotPlain (datatype : Name) (field : String)
  | unclassified (name : Name)
  | noRule (name : Name)
  | signature (name : Name)
  /-- Two of the types Core reads nominally share the Core name. -/
  | nameClash (coreName : String)
  /-- The datatype has no value. -/
  | unwitnessed (datatype : Name)
  /-- Core's datatype of the name is not the description's. -/
  | datatypeDisagrees (coreName : String)
  /-- The conversion reads the operation as another than the description's. -/
  | dispatch (name : Name)
  /-- The datatype's Core block is not one the conversion covers. -/
  | block (datatype : String)
  /-- The state variable holds a reference or a closure. -/
  | stateNotPlain (var : String)
  /-- The state variable's type applies a type to another number of arguments than it takes. -/
  | stateIllFormed (var : String)
  /-- The target has objects but no counter at the integers. -/
  | noCounter
  /-- The datatype the policy describes is not the environment's of its name. -/
  | policyDatatype (name : Name)
  /-- The datatype the policy describes is named as a type of the base or the vocabulary. -/
  | policyDatatypeHead (name : Name)
  /-- Two state variables share the name. -/
  | stateVarTwice (var : String)
  /-- The generated operation declares another effect than its rule has. -/
  | effect (name : Name)
  /-- The object's reference type is not one constructor holding an address. -/
  | notReference (object : String)
  /-- Two generated operations share the name. -/
  | operationTwice (name : Name)
  /-- The state variable `holder` holds a map keyed by what may hold a float: Dyn's model compares
  keys by `==`, which no NaN satisfies, and Core's maps compare them by identity. -/
  | floatKey (holder : String)
  deriving Repr, DecidableEq, Inhabited

/-- `r` as a sentence. -/
def Refusal.text : Refusal → String
  | .mutualGroup n =>
    s!"{n.escaped} is in a mutual group: a target declares its datatypes one at a time"
  | .primitiveAsDatatype n =>
    s!"{n.escaped}, a type of the base or the vocabulary, is declared as a datatype"
  | .parameters n => s!"{n.escaped} takes type parameters: a target's datatypes take none"
  | .noTag what => s!"{what} has no tag: its type is neither the base's, the vocabulary's nor a \
      datatype of the target"
  | .fieldNotPlain dt f => s!"the field {f} of {dt.escaped} names its own datatype or a later one, \
      or holds a reference or a closure"
  | .unclassified n => s!"{n.escaped} is none of the machine's instructions, the vocabulary's or \
      the target's generated operations"
  | .noRule n => s!"{n.escaped} is a generated operation the conversion does not cover: a \
      datatype's needs its fields plain, an object's a reference type of one address, and a new \
      object an initial value for every field"
  | .signature n => s!"{n.escaped} is declared at another signature than its rule's"
  | .nameClash s => s!"two of the target's types share the Core name {s}"
  | .unwitnessed n => s!"{n.escaped} has no value: no constructor's fields all have one"
  | .datatypeDisagrees s => s!"Core's datatype {s} is not the target's datatype of its name"
  | .dispatch n => s!"the conversion reads {n.escaped} as another operation than the target's"
  | .block s => s!"Core's block of the datatype {s} is not one the conversion covers"
  | .stateNotPlain v => s!"the state variable {v} holds a reference or a closure"
  | .stateIllFormed v =>
    s!"the state variable {v} is of a type applied to another number of arguments than it takes"
  | .noCounter => "the target has objects but no allocation counter at the integers"
  | .policyDatatype n =>
    s!"{n.escaped}, a datatype the policy describes, is not the target's datatype of its name"
  | .policyDatatypeHead n => s!"{n.escaped}, a datatype the policy describes, is named as a type \
      of the base or the vocabulary"
  | .stateVarTwice v => s!"two state variables are named {v}"
  | .effect n => s!"{n.escaped} declares another effect than its rule has"
  | .notReference o =>
    s!"the reference type of the object {o} is not one constructor holding an address"
  | .operationTwice n => s!"two generated operations are named {n.escaped}"
  | .floatKey h => s!"{h} holds a map keyed by a type that holds a Float64, whose keys Dyn \
      compares by ==, which no NaN satisfies, and Core by identity"

end

end Strata.Dyn.Core.Ref
