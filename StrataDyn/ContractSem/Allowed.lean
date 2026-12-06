/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Clause

set_option autoImplicit false

/-!
# Contracts

A contract denotes a precondition and a completion relation of a typed call.

* **Pre**: every `requires` clause holds, in order, in the state at the call (`preVerdict`).
* **Allowed**, what a caller may rely on after a legal call: every `ensures` clause satisfied,
  read with the state at the call, the result and the exit state, each on its own: a checked
  clause holds, a free one is undefined or holds; the `writes` frame, read at the call: every
  location live at the call and outside it holds at exit what it held at the call, with no
  constraint where there is no frame or a frame region is undefined; and what every call keeps
  (`Lawful`): the call law, a parameter that the translation reading the module supplies; every
  cell live at the call is live at exit with its tag, and every captures cell unchanged; and, from
  sound arguments in a sound state, a valid result, arguments still valid and a sound state.
* A reply at which a clause or the frame is **unsupported**, or a clause's value is not a Boolean,
  makes the contract unread at the call (`Unsupp`), which ends the caller unsupported there.  Such
  a reply need only keep what every call keeps, not satisfy the other clauses, so a contract
  unsupported at some reply that its other clauses exclude is still unread: the reading is
  conservative.  A clause whose run blocks at a reply, where none of its runs is unsupported, is
  undefined there: a checked one excludes the reply; a free one lifts only its own restriction, so
  where its own domain is false the other clauses still decide.
* **Admitted** entries: the precondition holds, and the arguments are sound: valid in a sound
  state.

A **sound state** (`StateOK`) is finite, and every value its cells and captures cells hold is
valid in it, so a value the caller keeps stays valid across a call that keeps the cells' tags.

**The call law of cells** (`cellLaw`) is a call law about cells alone: a call changes no
live cell that no ref reachable from its arguments names, and grants no access to one, by its
result or by what any value reachable from its arguments at the call reaches at exit, so an alias
the caller kept is covered.  A fresh cell is unconstrained.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type}

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **The precondition** of the call `c` in the state `s`. -/
def Pre (c : Invocation Γ M) (s : Γ.S) : Prop := preVerdict Γ (den Γ M) c s = .ok

/-- The ensures clauses of `c`, at the state at the call `s`, the result `v` and the exit state
`s'`, each satisfied. -/
def Post (c : Invocation Γ M) (s : Γ.S) (v : Γ.I c.ret) (s' : Γ.S) : Prop :=
  ∀ k ∈ c.fn.contract.ensures.toList, Clause.Ok Γ M k ⟨c.vals, s, s', 0⟩ [⟨c.ret, v⟩]

/-- The `writes` frame of `c`, read at `s`, holds from `s` to `s'`. -/
def FrameOk (c : Invocation Γ M) (s s' : Γ.S) : Prop :=
  match frameOf Γ (den Γ M) c s with
  | .none => True
  | .some ls => FrameHolds Γ s s' ls
  | .unsupported _ => False

/-- Every cell live at `s` is live at `s'`, with its tag, and every captures cell of `s` is
unchanged. -/
def Kept (s s' : Γ.S) : Prop :=
  (∀ l x, s.cells l = some x → ∃ y, s'.cells l = some y ∧ y.1 = x.1) ∧
    ∀ j xs, s.caps j = some xs → s'.caps j = some xs

/-- **A sound state**: finite, and every value its cells and captures cells hold is valid there. -/
def StateOK (s : Γ.S) : Prop :=
  s.Finite ∧ (∀ l x, s.cells l = some x → Valid Γ M s x) ∧
    ∀ j xs, s.caps j = some xs → ∀ x ∈ xs, Valid Γ M s x

/-- **Sound arguments** of `c` in `s`: valid there, in a sound state. -/
def Sound (c : Invocation Γ M) (s : Γ.S) : Prop :=
  (∀ x ∈ c.args.toList, Valid Γ M s x) ∧ StateOK Γ M s

/-- **What every call keeps**, from `s` to the result `v` in `s'`, under the call law `law`: the
law; the live cells and the captures cells; and, from sound arguments, a valid result,
arguments still valid, and a sound state. -/
def Lawful (law : Law Γ M) (c : Invocation Γ M) (s : Γ.S) (v : Γ.I c.ret) (s' : Γ.S) : Prop :=
  law c s v s' ∧ Kept Γ s s' ∧
    (Sound Γ M c s → (∀ x ∈ ⟨c.ret, v⟩ :: c.args.toList, Valid Γ M s' x) ∧ StateOK Γ M s')

/-- **What a caller may rely on** after a call of `c` from `s` that returns `v` in `s'`, under the
call law `law`. -/
def Allowed (law : Law Γ M) (c : Invocation Γ M) (s : Γ.S) (v : Γ.I c.ret) (s' : Γ.S) : Prop :=
  Post Γ M c s v s' ∧ FrameOk Γ M c s s' ∧ Lawful Γ M law c s v s'

/-- **A contract unread at the call**, for the reason `w`: an `ensures` clause, read as a truth
value, or the frame is unsupported at some reply that keeps what every call keeps. -/
def Unsupp (law : Law Γ M) (c : Invocation Γ M) (s : Γ.S) (w : Why) : Prop :=
  ∃ (v : Γ.I c.ret) (s' : Γ.S), Lawful Γ M law c s v s' ∧
    ((∃ k ∈ c.fn.contract.ensures.toList,
      SpecVal.bool Γ (Region.den Γ M k.region ⟨c.vals, s, s', 0⟩ [⟨c.ret, v⟩]) = .unsupported w) ∨
      frameOf Γ (den Γ M) c s = .unsupported w)

/-- **An admitted entry**: the precondition holds, and the arguments are sound. -/
structure Admitted (e : Entry Γ M) : Prop where
  pre : Pre Γ M e.call e.state
  sound : Sound Γ M e.call e.state

/-- **The call law of cells**: a call of `c` from `s` changes no live cell that no ref reachable
from its arguments names; and, by its result `v` or by what any value reachable from its arguments
at `s` reaches at `s'`, grants no access to a live cell no ref reachable from its arguments named
at `s`. -/
def cellLaw : Law Γ M := fun c s v s' =>
  (∀ l, s.cells l ≠ none → ¬ ReachesCell Γ s c.args.toList l → s'.cells l = s.cells l) ∧
    ∀ l, s.cells l ≠ none →
      (ReachesCell Γ s' [⟨c.ret, v⟩] l ∨
        ∃ w, Reach Γ s c.args.toList w ∧ ReachesCell Γ s' [w] l) →
      ReachesCell Γ s c.args.toList l

end

/-! ## Storing at a free location -/

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- The state `s` with the value `x` in the free cell `l`. -/
abbrev State.put (s : Γ.S) (l : Nat) (x : Dyn Γ.I) : Γ.S :=
  { s with cells := fun l' => if l' = l then some x else s.cells l' }

/-- **A valid value stays valid when a free cell is filled**: no handle it reaches names the free
cell. -/
theorem Valid.put {s : Γ.S} {l : Nat} (hl : s.cells l = none) (x : Dyn Γ.I) {v : Dyn Γ.I}
    (hv : Valid Γ M s v) : Valid Γ M (s.put l x) v := by
  have hreach : ∀ w, Reach Γ (s.put l x) [v] w → Reach Γ s [v] w := by
    intro w h
    induction h with
    | root h => exact .root h
    | part _ hp ih => exact .part ih hp
    | cell hr hc ih =>
      obtain ⟨y, hy, -⟩ := hv _ ih
      have hne : Ref.loc (σ := Exec.Run) _ ≠ l := fun he => by rw [he, hl] at hy; cases hy
      simp only [hne, ↓reduceIte] at hc
      exact .cell ih hc
    | caps _ hc hx ih => exact .caps ih hc hx
  intro w hw
  have hok := hv w (hreach w hw)
  revert hok
  unfold HandleOK
  split
  · next r =>
    rintro ⟨z, hz, ht⟩
    have hne : Ref.loc (σ := Exec.Run) r ≠ l := fun he => by rw [he, hl] at hz; cases hz
    exact ⟨z, by simp only [hne, ↓reduceIte]; exact hz, ht⟩
  · exact id
  · exact id

/-- **A sound state stays sound when a free cell is filled with a value valid in it.** -/
theorem StateOK.put {s : Γ.S} (h : StateOK Γ M s) {l : Nat} (hl : s.cells l = none) {x : Dyn Γ.I}
    (hx : Valid Γ M s x) : StateOK Γ M (s.put l x) := by
  obtain ⟨hfin, hcells, hcaps⟩ := h
  refine ⟨hfin.store l x, fun l' y hy => ?_, fun j xs hj y hy => (hcaps j xs hj y hy).put hl x⟩
  by_cases he : l' = l
  · simp only [he, ↓reduceIte, Option.some.injEq] at hy
    subst hy
    exact hx.put hl _
  · simp only [he, ↓reduceIte] at hy
    exact (hcells l' y hy).put hl x

end

end

end Strata.Dyn.ContractSem
