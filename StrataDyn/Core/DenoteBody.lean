/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Denote

set_option autoImplicit false

/-!
# Values of one unfolding

A datatype's carrier, unfolded once, is the sum of its constructors' alternatives, each the
product of its fields: `alternatives (cs.map g)` for the constructors `cs`, with `g c` the
product of the fields of `c` (`coreBody`, `dynBody`). This module names the values of such a
sum, by the constructors: the value of a constructor's alternative (`inj`), the constructor a
value is (`ctorIdx`), its alternative (`proj`), and the alternative of a given constructor if it
is that one (`get?`). They are defined by structural recursion on the constructors, so the kernel
reduces them on concrete values. `alternativesEquiv` packs the first three as a bijection with a
constructor and its alternative, and `fieldsEquiv` reads a product of fields as a heterogeneous
list.

`Equiv`, a bijection, and `varsOf`, the meaning of a datatype's type parameters at an instance,
are what a choice of carriers states its unfoldings with.
-/

namespace Strata.Dyn.CoreTypes.Denote

open Lambda

public section

/-! ### Bijections -/

/-- A bijection, Mathlib's `Equiv`, which this package does not depend on. -/
structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Equiv

/-- The identity. -/
@[expose] def refl (α : Type) : Equiv α α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- The inverse. -/
@[expose] def symm {α β : Type} (e : Equiv α β) : Equiv β α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

/-- The composite, `e` first. -/
@[expose] def trans {α β γ : Type} (e : Equiv α β) (f : Equiv β γ) : Equiv α γ :=
  ⟨f.toFun ∘ e.toFun, e.invFun ∘ f.invFun,
    fun x => by simp only [Function.comp, f.left_inv, e.left_inv],
    fun y => by simp only [Function.comp, e.right_inv, f.right_inv]⟩

/-- The cast along an equation of types. -/
@[expose] def ofEq {α β : Type} (h : α = β) : Equiv α β :=
  ⟨cast h, cast h.symm, fun _ => cast_cast _ _ _ |>.trans (cast_eq _ _),
    fun _ => cast_cast _ _ _ |>.trans (cast_eq _ _)⟩

/-- A bijection's inverse is injective. -/
theorem invFun_injective {α β : Type} (e : Equiv α β) {a b : β} (h : e.invFun a = e.invFun b) :
    a = b := by
  have := congrArg e.toFun h
  rwa [e.right_inv, e.right_inv] at this

/-- A bijection of each fibre, as one of the dependent pairs. -/
@[expose] def sigmaCongrRight {ι : Type} {F G : ι → Type} (e : ∀ i, Equiv (F i) (G i)) :
    Equiv (Σ i, F i) (Σ i, G i) :=
  ⟨fun p => ⟨p.1, (e p.1).toFun p.2⟩, fun p => ⟨p.1, (e p.1).invFun p.2⟩,
    fun ⟨i, x⟩ => by simp only [(e i).left_inv],
    fun ⟨i, y⟩ => by simp only [(e i).right_inv]⟩

end Equiv

/-- The meanings of the type variables `params` at the positions of `Xs`, and `Unit` for any
other variable. -/
@[expose] def varsOf (params : List TyIdentifier) (Xs : List Type) : TyIdentifier → Type :=
  fun v => ((params.zip Xs).lookup v).getD Unit

/-! ### Values of a sum of alternatives -/

section
variable {β : Type} (g : β → Type)

/-- The value of the alternative of the constructor `j`. -/
@[expose] def inj : {cs : List β} → (j : Fin cs.length) → g cs[j] → alternatives (cs.map g)
  | _ :: _, ⟨0, _⟩, x => .inl x
  | _ :: _, ⟨j + 1, h⟩, x => .inr (inj ⟨j, Nat.lt_of_succ_lt_succ h⟩ x)

/-- The constructor a value is. -/
@[expose] def ctorIdx : {cs : List β} → alternatives (cs.map g) → Fin cs.length
  | [], v => (v : Empty).elim
  | _ :: _, .inl _ => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: _, .inr v => (ctorIdx v).succ

/-- A value's alternative. -/
@[expose] def proj : {cs : List β} → (v : alternatives (cs.map g)) → g cs[ctorIdx g v]
  | [], v => (v : Empty).elim
  | _ :: _, .inl x => x
  | _ :: _, .inr v => proj v

/-- The value's alternative, if it is the constructor `j`. -/
@[expose] def get? : {cs : List β} → alternatives (cs.map g) → (j : Fin cs.length) →
    Option (g cs[j])
  | [], v, _ => (v : Empty).elim
  | _ :: _, .inl x, ⟨0, _⟩ => some x
  | _ :: _, .inl _, ⟨_ + 1, _⟩ => none
  | _ :: _, .inr _, ⟨0, _⟩ => none
  | _ :: _, .inr v, ⟨j + 1, h⟩ => get? v ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The value of a constructor's alternative is that constructor. -/
@[simp] theorem ctorIdx_inj : ∀ {cs : List β} (j : Fin cs.length) (x : g cs[j]),
    ctorIdx g (inj g j x) = j
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨j + 1, h⟩, x => by
    show (ctorIdx g (inj g ⟨j, Nat.lt_of_succ_lt_succ h⟩ x)).succ = _
    rw [ctorIdx_inj]
    rfl

/-- The alternative of the value of a constructor's alternative is the value it was made
from. -/
theorem proj_inj : ∀ {cs : List β} (j : Fin cs.length) (x : g cs[j]),
    proj g (inj g j x) ≍ x
  | _ :: _, ⟨0, _⟩, _ => .rfl
  | _ :: _, ⟨j + 1, h⟩, x => proj_inj (cs := _) ⟨j, Nat.lt_of_succ_lt_succ h⟩ x

/-- A value is the value of its alternative. -/
@[simp] theorem inj_ctorIdx_proj : ∀ {cs : List β} (v : alternatives (cs.map g)),
    inj g (ctorIdx g v) (proj g v) = v
  | [], v => (v : Empty).elim
  | _ :: _, .inl _ => rfl
  | _ :: _, .inr v => congrArg Sum.inr (inj_ctorIdx_proj v)

/-- The value of a constructor's alternative has that alternative. -/
@[simp] theorem get?_inj_self : ∀ {cs : List β} (j : Fin cs.length) (x : g cs[j]),
    get? g (inj g j x) j = some x
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: _, ⟨j + 1, h⟩, x => get?_inj_self (cs := _) ⟨j, Nat.lt_of_succ_lt_succ h⟩ x

/-- The value of a constructor's alternative has no other constructor's. -/
theorem get?_inj_ne : ∀ {cs : List β} {k j : Fin cs.length} (x : g cs[k]), k ≠ j →
    get? g (inj g k x) j = none
  | _ :: _, ⟨0, _⟩, ⟨0, _⟩, _, hne => absurd rfl hne
  | _ :: _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _ => rfl
  | _ :: _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _ => rfl
  | _ :: _, ⟨k + 1, hk⟩, ⟨j + 1, hj⟩, x, hne =>
    get?_inj_ne (cs := _) (k := ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
      (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) x fun h => hne (by cases h; rfl)

/-- **A value of a sum of alternatives is a constructor and a value of its alternative.** -/
@[expose] def alternativesEquiv (cs : List β) :
    Equiv (alternatives (cs.map g)) (Σ j : Fin cs.length, g cs[j]) where
  toFun v := ⟨ctorIdx g v, proj g v⟩
  invFun p := inj g p.1 p.2
  left_inv := inj_ctorIdx_proj g
  right_inv := fun ⟨j, x⟩ => Sigma.ext (ctorIdx_inj g j x) (proj_inj g j x)

end

/-! ### Products of fields -/

section
variable {α : Type} (F : α → Type)

/-- A product of fields as a heterogeneous list. -/
@[expose] def fieldsToHList : (l : List α) → fields (l.map F) → HList F l
  | [], _ => .nil
  | _ :: l, (x, xs) => .cons x (fieldsToHList l xs)

/-- A heterogeneous list as a product of fields. -/
@[expose] def fieldsOfHList : {l : List α} → HList F l → fields (l.map F)
  | [], .nil => ()
  | _ :: _, .cons x xs => (x, fieldsOfHList xs)

/-- **A product of fields is a heterogeneous list of them.** -/
@[expose] def fieldsEquiv (l : List α) : Equiv (fields (l.map F)) (HList F l) where
  toFun := fieldsToHList F l
  invFun := fieldsOfHList F
  left_inv := by
    induction l with
    | nil => intro p; cases p; rfl
    | cons _ l ih => intro ⟨x, xs⟩; exact congrArg (Prod.mk x) (ih xs)
  right_inv := by
    induction l with
    | nil => intro xs; cases xs; rfl
    | cons _ l ih => intro xs; cases xs with
      | cons x xs => exact congrArg (HList.cons x) (ih xs)

end

end

end Strata.Dyn.CoreTypes.Denote
