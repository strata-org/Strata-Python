/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Op

set_option autoImplicit false

/-!
# The graph pivot

The object between the two languages: a module at the boundary as typed, well-scoped data, which
the conversion to Core elaborates from the module (`Pivot.Elab`), checks against it
(`Pivot.Match`) and folds into Core (`Pivot.Fold`).

* A **scope** is a list of slots, the latest binding first, each a value of the function or a
  state variable's local (now, or at the call), at its Core sort; a binding extends it, sharing it;
  a variable is a position at the sort its type says, so every operand is in scope and sorted.
* A **region** (a clause, a loop invariant, a binder's body, a definition) is its entry's body
  and a graph of the blocks several edges enter, in dependency order (`Graph.snoc`); a body is
  its instructions, one binding each, then its exit.  A block one edge enters is written in the
  arm that enters it (`Arm.nest`), in its caller's scope.  A block of the graph has inputs
  (`Iface`): its parameters, passed as operands at their sorts, then its captures, passed by
  identity (`Cap`: the caller's slot of that very value), so nothing is free in it, no capture can
  be swapped for another of its sort, and the graph is acyclic by construction.
* A **body** is one command per instruction over the procedure's locals (every value one),
  blocks with their loop heads' invariants as regions, and the procedures with their clauses.

Each node keeps the Dyn names it projects to (an instruction's operation and result, a block's
label), so projecting to Dyn is definitional; the fold reads annotations from the module.
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lambda

/-- Core's sorts. -/
abbrev Srt := LMonoTy

/-- What a slot of a scope is: a value of the function, a state variable's local, read now or
at the call, or the procedure's result (an `ensures` clause's operand). -/
inductive Src where
  | value (v : ValId)
  | state (name : String) (atCall : Bool)
  | result
deriving BEq, Hashable, Inhabited, DecidableEq

/-- A slot: what it is, at its sort. -/
structure Slot where
  src : Src
  sort : Srt
deriving Inhabited, DecidableEq

/-- A scope: the slots in scope, by position, the latest binding first. -/
abbrev Scope := List Slot

/-- The sorts of a scope's slots, in order. -/
def Scope.sorts (Γ : Scope) : List Srt := Γ.map (·.sort)

/-- The scope `Γ` with the slots `fs` bound in order: the last of them at position `0`. -/
abbrev Scope.bindAll (Γ fs : Scope) : Scope := fs.reverse ++ Γ

/-- A variable of the sort `s` in the scope `Γ`: a position whose slot has that sort. -/
structure Var (Γ : Scope) (s : Srt) where
  idx : Nat
  sorted : (Γ[idx]?).map (·.sort) = some s

/-- Operands at the sorts `ss`, in order. -/
inductive Args (Γ : Scope) : List Srt → Type where
  | nil : Args Γ []
  | cons {s : Srt} {ss : List Srt} (x : Var Γ s) (xs : Args Γ ss) : Args Γ (s :: ss)

/-- The positions of the operands. -/
def Args.idxs {Γ : Scope} : {ss : List Srt} → Args Γ ss → List Nat
  | _, .nil => []
  | _, .cons x xs => x.idx :: xs.idxs

/-- A capture of the slot `sl`: the position of that very slot, its value and its sort, in `Γ`. -/
structure Cap (Γ : Scope) (sl : Slot) where
  idx : Nat
  isAt : Γ[idx]? = some sl

/-- The captures of the slots `cs`, in order. -/
inductive Caps (Γ : Scope) : List Slot → Type where
  | nil : Caps Γ []
  | cons {sl : Slot} {cs : List Slot} (x : Cap Γ sl) (xs : Caps Γ cs) : Caps Γ (sl :: cs)

/-- A block's inputs: its parameters, passed as operands, then its captures, passed by identity. -/
structure Iface where
  formals : Scope
  caps : Scope
deriving DecidableEq

/-- The scope a block of the interface `I` reads. -/
abbrev Iface.scope (I : Iface) : Scope := I.formals ++ I.caps

/-- An edge to the earlier block `target`: its operands at the target's parameters' sorts, and
the target's captures, each the caller's slot of the same value. -/
structure Edge (G : Array Iface) (Γ : Scope) where
  target : Fin G.size
  args : Args Γ G[target].formals.sorts
  caps : Caps Γ G[target].caps

/-- What an assumption of a region is to its reading: a downcast, the restating of the assertion
just before it, or a bare fact (`Lower.restates`, `Lower.bareFact`). -/
inductive Assume where
  | downcast | restated (why : Core.Justification) | fact
deriving BEq

variable (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env]

mutual
/-- A block's instructions, then its exit, in the scope `Γ`, of a region returning `s` whose earlier
blocks take `G`: a binding, or the tombstone of an unread literal with no Core value (a float). -/
inductive Body : Array Iface → Srt → Scope → Type where
  | bind {G : Array Iface} {s : Srt} {Γ : Scope} (v : ValId) (t : Srt) (rhs : Rhs Γ)
      (rest : Body G s (⟨.value v, t⟩ :: Γ)) : Body G s Γ
  | skip {G : Array Iface} {s : Srt} {Γ : Scope} (rest : Body G s Γ) : Body G s Γ
  | exit {G : Array Iface} {s : Srt} {Γ : Scope} (x : Exit G s Γ) : Body G s Γ

/-- Where an edge of a region returning `s` goes, from the scope `Γ`: out of the region with its
value; to a block of the graph (`Edge`); or into the block `label` one edge enters, written here,
its parameters `formals` bound to the operands `args`, reading `Γ` besides. -/
inductive Arm : Array Iface → Srt → Scope → Type where
  | ret {G : Array Iface} {s : Srt} {Γ : Scope} (x : Var Γ s) : Arm G s Γ
  | go {G : Array Iface} {s : Srt} {Γ : Scope} (e : Edge G Γ) : Arm G s Γ
  | nest {G : Array Iface} {s : Srt} {Γ : Scope} (label : Label) (formals : Scope)
      (args : Args Γ formals.sorts) (body : Body G s (Γ.bindAll formals)) : Arm G s Γ

/-- How a block of a region ends: a jump, a branch, `unreachable`. -/
inductive Exit : Array Iface → Srt → Scope → Type where
  | jump {G : Array Iface} {s : Srt} {Γ : Scope} (a : Arm G s Γ) : Exit G s Γ
  | branch {G : Array Iface} {s : Srt} {Γ : Scope} (c : Var Γ .bool) (t f : Arm G s Γ) : Exit G s Γ
  | unreachable {G : Array Iface} {s : Srt} {Γ : Scope} : Exit G s Γ

/-- What an instruction is, over the scope `Γ`: a literal; the read of a state variable's slot;
an operation of the table (`Convert.Op`, its Dyn name kept) at what its site gives it; an
assertion; an assumption of a definition's body or a trigger; a guard, an assumption of a contract
region, part of where it is defined; or a logical binder, whose body is a region of its index, at
the index's sort `sort` (an integer or a string), and the values it captures, passed here. -/
inductive Rhs : Scope → Type where
  | lit {Γ : Scope} (k : Const) : Rhs Γ
  | read {Γ : Scope} (name : Name) (x : Fin Γ.length) : Rhs Γ
  | op {Γ : Scope} (name : Name) {sig : Convert.Sig} (o : Convert.Op env sig)
      (site : sig.Args env (Fin Γ.length)) : Rhs Γ
  | check {Γ : Scope} (name : Name) (kind : Core.AssertKind) (c : Var Γ .bool) : Rhs Γ
  | assume {Γ : Scope} (name : Name) (form : Assume) (c : Var Γ .bool) : Rhs Γ
  | guard {Γ : Scope} (name : Name) (form : Assume) (c : Var Γ .bool) : Rhs Γ
  | quant {Γ : Scope} (name : Name) (free : Bool) (index : ValId) (sort : Srt) (caps : Scope)
      (body : Region .bool ⟨[⟨.value index, sort⟩], caps⟩) (actuals : Caps Γ caps)
      (triggers : Triggers sort Γ) : Rhs Γ

/-- A region returning `s` whose entry has the interface `I`: its graph, then its labelled entry. -/
inductive Region : Srt → Iface → Type where
  | mk {s : Srt} {I : Iface} {G : Array Iface} (blocks : Graph s G) (label : Label)
      (entry : Body G s I.scope) : Region s I

/-- The blocks several edges enter, in dependency order: each one's edges target earlier ones. -/
inductive Graph : Srt → Array Iface → Type where
  | nil {s : Srt} : Graph s #[]
  | snoc {s : Srt} {G : Array Iface} (rest : Graph s G) (label : Label) (I : Iface)
      (body : Body G s I.scope) : Graph s (G.push I)

/-- A binder's triggers over the scope `Γ` it is in, its index of the sort `sort`: each a
pattern, a region of its own index and the values it captures, passed. -/
inductive Triggers : Srt → Scope → Type where
  | nil {sort : Srt} {Γ : Scope} : Triggers sort Γ
  | cons {sort : Srt} {Γ : Scope} (t : Srt) (index : ValId) (caps : Scope)
      (r : Region t ⟨[⟨.value index, sort⟩], caps⟩) (actuals : Caps Γ caps)
      (rest : Triggers sort Γ) : Triggers sort Γ
end

/-- A loop invariant leading a body's block, at its position: its region over the locals it
captures, passed. -/
structure Head (Λ : Scope) where
  pos : Nat
  name : Name
  result : ValId
  caps : Scope
  region : Region env .bool ⟨[], caps⟩
  actuals : Caps Λ caps

/-- A command of a body, over the procedure's locals `Λ`, at its instruction's position: a
literal, which has none; a tombstone (`Body`); an operation into its result's local; or a binder. -/
inductive Cmd (Λ : Scope) where
  | lit (pos : Nat) (v : ValId) (k : Const)
  | skip (pos : Nat)
  | op (pos : Nat) (dst : Fin Λ.length) (name : Name) {sig : Convert.Sig} (o : Convert.Op env sig)
      (site : sig.Args env (Fin Λ.length))
  | quant (pos : Nat) (dst : Fin Λ.length) (name : Name) (free : Bool) (index : ValId) (sort : Srt)
      (caps : Scope) (body : Region env .bool ⟨[⟨.value index, sort⟩], caps⟩)
      (actuals : Caps Λ caps) (triggers : Triggers env sort Λ)

/-- How a body's block ends, among `n` blocks. -/
inductive Term (Λ : Scope) (n : Nat) where
  | ret (x : Fin Λ.length)
  | goto (target : Fin n)
  | branch (c : Fin Λ.length) (t f : Fin n)
  | unreachable

/-- A block of a body of `n` blocks: its label, its loop invariants, its commands, its exit. -/
structure PBlock (Λ : Scope) (n : Nat) where
  label : Label
  heads : Array (Head env Λ)
  cmds : Array (Cmd env Λ)
  term : Term Λ n

/-- A clause of a contract over the clause scope `Ω`: its region, entered with its parameters'
operands (an `ensures` clause's the result) and its captures. -/
structure PClause (Ω : Scope) where
  free : Bool
  message : Option String
  I : Iface
  region : Region env .bool I
  args : Args Ω I.formals.sorts
  caps : Caps Ω I.caps

/-- A procedure: its function's name; its locals (parameters first, then the state variables it
takes, then every value its body defines); its clauses over their scope (the parameters, the
state now and at the call, then the result); and its blocks, the first the entry. -/
structure Proc where
  name : Name
  Λ : Scope
  Ω : Scope
  requires : Array (PClause env Ω)
  ensures : Array (PClause env Ω)
  n : Nat
  blocks : Vector (PBlock env Λ n) n

/-- A function with a definition: its name, its formals and its body as a region of them. -/
structure Def where
  name : Name
  formals : Scope
  ret : Srt
  body : Region env ret ⟨formals, []⟩

/-- A module as the pivot: the functions with definitions, in a definable order, then the
procedures, in the module's order. -/
structure Program where
  defs : Array (Def env)
  procs : Array (Proc env)

end

end Strata.Dyn.Pivot
