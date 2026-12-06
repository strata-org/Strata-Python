/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem

set_option autoImplicit false

/-!
# The contract semantics' requests

A rule's tree, read by the contract semantics, asks what a machine rule asks and the logical
requests, which no run answers and the relation does: its requests are the machine's and the
logical ones side by side (`Req`), over the machine's world (`CEff`).  A machine rule's tree is one
of the relation's by injecting each of its requests (`CTree.ofMachine`), so a machine rule is read as it is;
a rule that asks a logical request is a tree over these requests directly.  The machine's request
type, and with it every proof about the machine, is untouched.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

section
variable (I : Ty → Type)

/-- A logical request of a rule whose operation has regions with the signatures `rs`: what a
logical formula asks, which no run answers and the relation does.

* `quant slot strict`: the universal of region `slot` over its index, an integer or a string
  (`IndexSort`), strict or tolerant;
* `any t`: any value of tag `t` that holds no handle, no ref and no closure (`NoHandle`), so at a
  tag some of whose values hold one, such as a list of refs, it answers only the others;
* `eq t a b`: whether `a` and `b` are equal;
* `atEntry enter`: open (`true`) or close a bracket inside which reads go to the state at the call;
* `locs t v loc`: the set of locations `v` names, a value of tag `loc`;
* `anyState`: any state that differs from the current one only where an unknown operation may
  change it. -/
inductive LReq (rs : List (List Ty × Ty)) where
  | quant (slot : Fin rs.length) (strict : Bool)
  | any (t : Ty)
  | eq (t : Ty) (a b : I t)
  | atEntry (enter : Bool)
  | locs (t : Ty) (v : I t) (loc : Ty)
  | anyState

variable {I} in
/-- A logical request's answer. -/
@[reducible] def LReq.Out {rs : List (List Ty × Ty)} : LReq I rs → Type
  | .quant slot _ => I (rs.get slot).2
  | .any t => I t
  | .eq .. => Bool
  | .atEntry _ | .anyState => Unit
  | .locs _ _ loc => I loc

/-- **A request the relation reads**, of a rule whose operation has regions `rs`: a machine
request, at the machine's token, or a logical one. -/
abbrev Req (rs : List (List Ty × Ty)) : Type := MReq I rs ⊕ LReq I rs

variable {I} in
/-- A request's answer: the machine's, or the logical request's. -/
@[reducible] def Req.Out {rs : List (List Ty × Ty)} : Req I rs → Type
  | .inl q => q.Out Run
  | .inr q => q.Out

/-- The relation's requests for an operation with regions `rs`, over the world `W`. -/
@[reducible] def CEff (W : Type) (rs : List (List Ty × Ty)) : Eff where
  I := Req I rs
  O := Req.Out
  W := W

/-- A rule's tree, read by the relation: its requests for regions `rs`, exits along the successors
whose payloads have the tags `ps` or back into the operation with a state `S`, and a result of
type `R`. -/
abbrev CTree (W : Type) (rs : List (List Ty × Ty)) (ps : List (List Ty)) (S R : Type) : Type :=
  Sem (CEff I W rs) (Out I ps S) R

/-- The tree of a rule of shape `s`, read by the relation, with a state `S`. -/
abbrev Shape.CTree (W : Type) (s : Shape) (S : Type) : Type :=
  ContractSem.CTree I W s.regions s.succs S (Res I s.ret)

end

section
variable {I : Ty → Type} {W : Type} {rs : List (List Ty × Ty)} {E α : Type}

mutual
/-- **A machine rule's tree, read by the relation**: each request injected, the rest as it is.  A
homomorphism: each equation is a constructor's. -/
@[simp] def CTree.ofMachine : Sem (MEff I Run W rs) E α → Sem (CEff I W rs) E α
  | .ret a => .ret a
  | .stop s => .stop s
  | .choose k => .choose fun n => CTree.ofMachine (k n)
  | .vis q k => .vis (.inl q) fun o => CTree.ofMachine (k o)
  | .update f => .update fun w => CTree.ofMachineAfter (f w)

/-- `CTree.ofMachine` of an update's new world and continuation. -/
@[simp] def CTree.ofMachineAfter : W × Sem (MEff I Run W rs) E α → W × Sem (CEff I W rs) E α
  | (w, t) => (w, CTree.ofMachine t)
end

end

end

end Strata.Dyn.ContractSem
