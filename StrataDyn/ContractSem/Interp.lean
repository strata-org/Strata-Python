/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Frame
public import StrataDyn.ContractSem.Req

set_option autoImplicit false

/-!
# Interpretations of a dialect

The contract semantics of Dyn (`StrataDyn/ContractSem/Step.lean`) runs a module under an
interpretation `Γ`, which gives:

* **carriers**: the Lean type constructor of each head, `Γ.H`, so that the carrier of a tag is
  `Γ.I t = Ty.decode Run Γ.H t`; a ref and a closure are the engine's, at the machine's token
  `Run`, by definition;
* **tags of types**: the head of each declared type that has one (`Γ.head`), from which a closed
  type's tag is computed as linking computes it (`Exec.codeWith`);
* **what each operation's name links to** (`Γ.index`), as a model's index says (`Model.index`):
  one of the machine's four instructions, which the relation runs as requests, or an operation by
  its position; so an interpretation built from a model dispatches as linking does;
* **one rule per operation**, by its position and its type arguments' tags (`Γ.op`), the key the
  machine keys a rule's state by, each a wrapper of the instance's shape, whose rule's state type
  is `Γ.St` of that key: a machine rule as it is, or a tree over the relation's requests
  (`ContractSem/Req.lean`) for a rule that asks a logical one; an application at a key with no
  rule ends ill-typed;
* **the allocator**: where a new cell and a new captures cell may go in a state (`fresh`,
  `freshCaps`), free ones, at least one in a finite state: any free one in a reference
  interpretation, the machine's choice in one built from a model;
* **the literals' tags and values**, a string literal's only where the carrier has one: an
  interpretation need not represent every Lean string, as Core's SMT-LIB strings do not;
* **the location structure**: a type of locations, which are live in a state, when one holds the
  same contents in two states, and the locations a value names (`refs`), with the tag of
  `base.Loc` where its carrier is the sets of locations (`locTag`); an interpretation whose
  `base.Loc` carries no such set, as the machine's carriers do not, declines a request for one
  and a frame region;
* **the values a value is made of** (`parts`), one level down: a list's elements, a payload, a
  map's values; through them the relation finds the refs and closures a value holds;
* **the answers to the logical services** that are the interpretation's: the worlds the havoc of
  the state may give (`havoc`); the others are the relation's own.

A state (`State`) is the world, the cells, each a value with its tag, and the captures cells,
each the values a closure captured.  A state with finitely many cells and captures cells
(`State.Finite`) has a free location and a free captures cell.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

/-- **A rule of shape `s`, read by the relation**, whose state is an `S`: a machine rule's wrapper at
the machine's token, as it is, whose trees the relation reads lifted (`CTree.ofMachine`); or the tree of a rule
that asks a logical request, over the relation's requests. -/
inductive Rule (I : Ty → Type) (W : Type) (s : Shape) (S : Type) where
  | machine (impl : Impl Run I W s S)
  | own (f : Fn I (s.Var I (Shape.CTree I W s S)) s.args)

/-- An operation's meaning at fixed type arguments: its shape, and its rule, whose state is an
`St`. -/
structure Op (I : Ty → Type) (W St : Type) where
  shape : Shape
  rule : Rule I W shape St

/-- A state: the world, the cells by location, each a value with its tag, and the captures cells
by index, each the values a closure captured, oldest first.  Index `0` is no captures cell: the
closure with `captured = 0` has captured nothing. -/
structure State (I : Ty → Type) (W : Type) where
  world : W
  cells : Nat → Option (Dyn I) := fun _ => none
  caps : Nat → Option (List (Dyn I)) := fun _ => none

/-- A state with finitely many cells and captures cells. -/
def State.Finite {I : Ty → Type} {W : Type} (s : State I W) : Prop :=
  ∃ n, ∀ l, n ≤ l → s.cells l = none ∧ s.caps l = none

/-- **A finite state has a free location.** -/
theorem State.Finite.free {I : Ty → Type} {W : Type} {s : State I W} (h : s.Finite) :
    ∃ l, s.cells l = none :=
  let ⟨n, hn⟩ := h
  ⟨n, (hn n (Nat.le_refl n)).1⟩

/-- **A finite state has a free captures cell** other than `0`. -/
theorem State.Finite.freeCaps {I : Ty → Type} {W : Type} {s : State I W} (h : s.Finite) :
    ∃ j, j ≠ 0 ∧ s.caps j = none :=
  let ⟨n, hn⟩ := h
  ⟨n + 1, Nat.succ_ne_zero n, (hn (n + 1) (Nat.le_succ n)).2⟩

/-- A finite state with one more cell is finite. -/
theorem State.Finite.store {I : Ty → Type} {W : Type} {s : State I W} (h : s.Finite) (l : Nat)
    (x : Dyn I) : ({ s with cells := fun l' => if l' = l then some x else s.cells l' } : State I W).Finite := by
  obtain ⟨n, hn⟩ := h
  refine ⟨max n (l + 1), fun l' hl' => ⟨?_, (hn l' (by omega)).2⟩⟩
  simp only [show l' ≠ l by omega, ↓reduceIte]
  exact (hn l' (by omega)).1

/-- **An interpretation of a dialect**, which the contract semantics runs a module under: a
reference interpretation, or one built from a model.  See the module's documentation. -/
structure Interp where
  /-- The Lean type constructor of each head, from its type arguments' carriers. -/
  H : Nat → List Type → Type
  /-- The world. -/
  W : Type
  /-- The head of each declared type that has one. -/
  head : Name → Option Nat
  /-- What each operation's name links to: one of the machine's instructions, or an operation by
  its position. -/
  index : Name → Option LinkOp
  /-- The state type of the rule at each key: an operation's position and its type arguments'
  tags. -/
  St : Nat × Array Ty → Type
  /-- The rule at each key, if the interpretation has one; an application at a key with none ends
  ill-typed. -/
  op : (key : Nat × Array Ty) → Option (Op (Ty.decode Run H) W (St key))
  /-- The tag of the unit type. -/
  unit : Ty
  /-- The unit value. -/
  unitVal : Ty.decode Run H unit
  /-- The tag of the Booleans. -/
  bool : Ty
  /-- A Boolean literal's value. -/
  ofBool : Bool → Ty.decode Run H bool
  /-- The truth value of a Boolean. -/
  asBool : Ty.decode Run H bool → Bool
  /-- A Boolean literal's truth value is itself. -/
  asBool_ofBool : ∀ b, asBool (ofBool b) = b
  /-- The tag of the integers. -/
  int : Ty
  /-- An integer literal's value. -/
  ofInt : Int → Ty.decode Run H int
  /-- The tag of the floating-point numbers. -/
  float : Ty
  /-- A floating-point literal's value. -/
  ofFloat : Float → Ty.decode Run H float
  /-- The tag of the strings. -/
  str : Ty
  /-- A string literal's value, where the carrier has one. -/
  ofStr : String → Option (Ty.decode Run H str)
  /-- Where a new cell may go in a state. -/
  fresh : State (Ty.decode Run H) W → Nat → Prop
  /-- A new cell goes where there is none. -/
  fresh_free : ∀ s l, fresh s l → s.cells l = none
  /-- A finite state has a place for a new cell. -/
  fresh_finite : ∀ s : State (Ty.decode Run H) W, s.Finite → ∃ l, fresh s l
  /-- Where a new captures cell may go in a state. -/
  freshCaps : State (Ty.decode Run H) W → Nat → Prop
  /-- A new captures cell goes where there is none, never at `0`. -/
  freshCaps_free : ∀ s j, freshCaps s j → j ≠ 0 ∧ s.caps j = none
  /-- A finite state has a place for a new captures cell. -/
  freshCaps_finite : ∀ s : State (Ty.decode Run H) W, s.Finite → ∃ j, freshCaps s j
  /-- The locations. -/
  Loc : Type
  /-- The locations live in a state. -/
  live : State (Ty.decode Run H) W → Loc → Prop
  /-- That a location holds the same contents in two states. -/
  same : Loc → State (Ty.decode Run H) W → State (Ty.decode Run H) W → Prop
  /-- The locations a value names. -/
  refs : (t : Ty) → Ty.decode Run H t → Loc → Prop
  /-- The tag of `base.Loc`, where its carrier is the sets of locations. -/
  locTag : Option ((t : Ty) ×' Ty.decode Run H t = (Loc → Prop))
  /-- The values a value is made of, one level down. -/
  parts : (t : Ty) → Ty.decode Run H t → Dyn (Ty.decode Run H) → Prop
  /-- The worlds the havoc of the state may give from a world. -/
  havoc : W → W → Prop

namespace Interp

variable (Γ : Interp)

/-- The carrier of each tag. -/
abbrev I : Ty → Type := Ty.decode Run Γ.H

/-- The interpretation's states. -/
abbrev S : Type := State Γ.I Γ.W

/-- The tag of a closed type, if its heads have tags. -/
def tag {env : Env Unit} {k : Kind} (t : TypeExpr env #[] k) : Option Ty := codeWith Γ.head t

/-- The tags of a function's parameters and of its result. -/
def sig {env : Env Unit} {α : Type} (fn : Func env α) : Option (List Ty × Ty) := do
  pure (← fn.params.toList.mapM fun d => Γ.tag d.type, ← Γ.tag fn.retType)

/-- The value `v` as the truth value it is, if it is a Boolean. -/
def truth (v : Dyn Γ.I) : Option Bool :=
  if h : v.1 = Γ.bool then some (Γ.asBool (h ▸ v.2)) else none

/-- The truth value of a Boolean is itself. -/
theorem truth_ofBool (b : Bool) : Γ.truth ⟨Γ.bool, Γ.ofBool b⟩ = some b := by
  simp [truth, Γ.asBool_ofBool]

/-- The state type of a paused rule: its operation's rule's, by its key, or none for one of the
machine's instructions, which does not run again. -/
abbrev StOf : Option (Nat × Array Ty) → Type
  | some key => Γ.St key
  | none => Empty

end Interp

end

end Strata.Dyn.ContractSem
