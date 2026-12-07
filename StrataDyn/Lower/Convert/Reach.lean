/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# What a value may hold

Which datatypes of the environment may hold a map, a **handle**, a cell or a code pointer, or a
map keyed by what may hold a float (`Reach`, `holdsMapIn`, `holdsHandleIn`, `holdsFloatKeyIn`);
how an operation takes an operand that may hold a map (`MapUse`); and a function's first value,
and whether its signature, holds a handle, which has no Core value, or a float-keyed map, whose
keys Dyn and Core compare differently (`heldValue?`, `heldSig`).

**The map rule** (the match's `misread?`), the one rule of what a region read as an expression may
do with a value that may hold a map built from the state at the call or from a frozen state map
(`Prov`).  Such a map lacks the objects not yet made, and holds at them what nothing knows; so an
operation takes it only where its position reads it at a key or passes it on (`MapUse`), and
passing it on keeps what the result is built from.  A map read of a map of the state at the call
reads it only at a key built from parameters, literals and that state (`atCallReadsFresh`); a
frozen map, at any key; but in a clause or the source's loop invariant, at a key built from a
quantifier's index, either is observed at every key (`wholeMap`).  Conservative on purpose: a map
built from values at the call has every entry, a key read after the call may name an object that
was there, and a frozen field's map, which a call writes as it writes any other field's, is known
as well as another field's; all are refused all the same.
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- The heads of the types in `t`. -/
def typeHeads (t : TypeExpr.Raw) : Array Name :=
  t.fold (β := Array Name) (fun _ => #[]) (fun h args => args.foldl (· ++ ·) #[h])
    (fun elems => elems.foldl (· ++ ·) #[])

/-- The datatypes of `env` a value of which may hold what `here` holds of a type: the least set
of them a constructor of which has a field whose type `here` holds of, or names one of the set, so
that wrapping a type in a datatype that does not name it hides nothing.  Computed once for the
environment, each datatype looked at once a round, however many types share it. -/
def reaching (env : Env Unit) (here : TypeExpr.Raw → Bool) : Std.HashSet Name :=
  let names : List Name := env.entries.toList.flatMap fun
    | .data g => g.members.toList.map (·.decl.name)
    | _ => []
  let fields : List (Name × List TypeExpr.Raw) := names.filterMap fun n =>
    (env.dataOf? n).bind fun (g, i) => (g.members[i]?).map fun d =>
      (n, d.ctors.toList.flatMap fun c => c.args.toList.map (·.type))
  let step (set : Std.HashSet Name) : Std.HashSet Name :=
    fields.foldl (init := set) fun set (n, ts) =>
      if !set.contains n && ts.any (fun t => here t || (typeHeads t).any set.contains) then set.insert n
      else set
  Lower.untilStable (·.size) step (fields.length + 1) {}

/-- Whether a type is or applies a map type. -/
def mapHere (t : TypeExpr.Raw) : Bool := !(Core.Policy.mapKeysIn t).isEmpty

/-- Whether a type is or applies a cell's (`base.Ref`) or a code pointer's (`base.Fn`). -/
def handleHere (t : TypeExpr.Raw) : Bool :=
  (typeHeads t).any fun h => h == Base.Ref.name || h == Base.Fn.name

/-- Whether a type is or applies `base.Float64`. -/
def floatHere (t : TypeExpr.Raw) : Bool := (typeHeads t).contains Base.Float64.name

/-- Whether a type is or applies a map keyed by a type that may hold a float, the datatypes
`floats` being those that may. -/
def floatKeyHere (floats : Std.HashSet Name) (t : TypeExpr.Raw) : Bool :=
  (Core.Policy.mapKeysIn t).any fun k => floatHere k || (typeHeads k).any floats.contains

/-- What a value of a type of the environment may hold, by datatype: a map, a handle, a float, a
map keyed by what may hold a float (`reaching`). -/
structure Reach where
  maps : Std.HashSet Name := {}
  handles : Std.HashSet Name := {}
  floats : Std.HashSet Name := {}
  floatKeys : Std.HashSet Name := {}

/-- The datatypes of `env` that may hold a map, a handle, a float and a float-keyed map. -/
def Reach.of (env : Env Unit) : Reach :=
  let floats := reaching env floatHere
  { maps := reaching env mapHere, handles := reaching env handleHere, floats
    floatKeys := reaching env (floatKeyHere floats) }

/-- Whether a value of type `t` may hold a map (the map rule): a map type, a type with one
among its arguments, or a datatype that may (`Reach`). -/
def holdsMapIn (reach : Reach) (t : TypeExpr.Raw) : Bool :=
  mapHere t || (typeHeads t).any reach.maps.contains

/-- Whether a value of type `t` may hold a **handle**, a cell (`base.Ref`) or a code pointer
(`base.Fn`), itself, in a type argument or in a field of a datatype (`Reach`).  Neither has a Core
value: a cell is a local of its contents and a code pointer only a callee, so a value that holds
one has no Core form a run of the contract semantics would agree with (`handleSignature`,
`handleValue`). -/
def holdsHandleIn (reach : Reach) (t : TypeExpr.Raw) : Bool :=
  handleHere t || (typeHeads t).any reach.handles.contains

/-- Whether a value of type `t` may hold a map keyed by a type that may hold a float, at any depth
of type arguments and datatypes' fields (`Reach`): Dyn's model compares its keys by `==`, which no
NaN satisfies, and Core's maps by identity, so the two disagree at a NaN key (`floatKeyValue`). -/
def holdsFloatKeyIn (reach : Reach) (t : TypeExpr.Raw) : Bool :=
  floatKeyHere reach.floats t || (typeHeads t).any reach.floatKeys.contains

/-- How an operation takes an operand of a type that is or holds a map (the map rule): it
reads the map at one key, it passes the operand on into its result unexamined, or it observes it,
at every key. -/
inductive MapUse where
  | readAt
  | passed
  | observed

/-- The content type of the cell `refNew[τ](v)` defines, if `i` is one. -/
def cellType (i : Instruction env α) : Option (ValId × TypeExpr env) :=
  match i, RefToReg.cellOp? i with
  | .apply _ d _ typeArgs _ _ _, some (.new _ _) =>
    match typeArgs.args.toList with
    | [⟨.type, τ⟩] => some (d.id, τ)
    | _ => none
  | _, _ => none

/-- The first value of `fn` Core would hold at a type `holds` is true of, of what its body, its
clauses and their regions define, block parameters included, with the point of the instruction
that defines it (none for a block's parameter): all but a code constant, which only a call reads,
and a cell, a local of its contents, whose contents count instead.  A choice, an initial value and
a hoisted local are each such a value. -/
def heldValue? (holds : TypeExpr.Raw → Bool) (fn : Func env α) : Option (ValId × Option Point) :=
  let clauses := (fn.contract.requires ++ fn.contract.ensures).toList.map (·.region)
  let held : List (ValId × TypeExpr env × Option Point) :=
    (Block.withNestedList fn.blocks.toList ++ Region.blocksList clauses).flatMap fun b =>
      b.params.toList.map (fun d => (d.id, d.type, none)) ++ b.instrs.toList.zipIdx.flatMap fun (i, k) =>
        let at_ : Option Point := some ⟨b.label, k⟩
        match i, cellType i with
        | .const _ _ (.func _), _ => []
        | _, some (cell, τ) => [(cell, τ, at_)]
        | _, none => [(i.result.id, i.result.type, at_)]
  (held.find? fun (_, t, _) => holds t.toRaw).map fun (v, _, p) => (v, p)

/-- Whether the result, a parameter or a state variable `fn` takes (by the state use `uses`) has a
type `holds` is true of. -/
def heldSig (holds : TypeExpr.Raw → Bool) (uses : Lower.StateUse env) (fn : Func env α) : Bool :=
  let handled := uses.vars.filter (holds ·.type.toRaw) |>.map (·.name)
  (fn.retType :: fn.params.toList.map (·.type)).any (holds ·.toRaw) ||
    (uses.params fn.name).any (handled.contains ·.1.name)

end Convert

end

end Strata.Dyn
