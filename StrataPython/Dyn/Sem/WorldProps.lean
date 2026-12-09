/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.World
public import StrataPython.Dyn.Sem.StoreProps

set_option autoImplicit false

/-!
# Properties of the world

The module table: a new entry keeps every entry (`Modules.extends_addNew`) and the model modules
(`Modules.addNew_models`).  `Same` is a preorder
(`Same.refl`, `Same.trans`), which makes Python's world a `WorldSpec` (`spec`).  A new object, or
a change of an object made since the start, keeps `Same` and `ImmEq` (`same_allocObj`,
`immEq_allocObj`, `same_updObj`, `immEq_updObj`).  `Frozen` is a preorder (`Frozen.refl`,
`Frozen.trans`), and a new object, or a change of an object that keeps its class, a tuple's items
and a function's code and captures, keeps it (`frozen_allocObj`, `frozen_updObj`).
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec

@[expose] public section

variable {σ : Type} [Store σ]

/-- Every module table extends itself. -/
theorem Modules.Extends.refl (m : Modules σ) : m.Extends m :=
  fun _ _ h => h

/-- A world is the same as itself: `Same` is reflexive, as a read-only update needs. -/
theorem Same.refl (s : Start) (w : World σ) : Same s w w :=
  ⟨Nat.le_refl _, fun _ _ _ h => h, Modules.Extends.refl _, rfl, rfl⟩

/-- Extending module tables is transitive. -/
theorem Modules.Extends.trans {m₁ m₂ m₃ : Modules σ} (h₁ : m₁.Extends m₂) (h₂ : m₂.Extends m₃) :
    m₁.Extends m₃ := fun k e he => h₂ k e (h₁ k e he)

/-- `Same` is transitive: two updates that each keep the state an operation must leave alone keep
it together. -/
theorem Same.trans {s : Start} {w₁ w₂ w₃ : World σ} (h₁ : Same s w₁ w₂) (h₂ : Same s w₂ w₃) :
    Same s w₁ w₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun id o hid ho => h₂.2.1 id o hid (h₁.2.1 id o hid ho),
    h₁.2.2.1.trans h₂.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.trans h₁.2.2.2.2⟩

/-- Every world keeps its own objects: `Frozen` is reflexive, as a read-only update needs. -/
theorem Frozen.refl (w : World σ) : Frozen w w := fun _ o h =>
  ⟨o, h, rfl, fun _ h => h, fun fo h => ⟨fo, h, rfl⟩⟩

/-- `Frozen` is transitive, so that a run of updates keeps the objects of the world before the
first. -/
theorem Frozen.trans {w₁ w₂ w₃ : World σ} (h₁ : Frozen w₁ w₂) (h₂ : Frozen w₂ w₃) :
    Frozen w₁ w₃ := fun id o h =>
  let ⟨o₂, h₂', hc₂, ht₂, hf₂⟩ := h₁ id o h
  let ⟨o₃, h₃, hc₃, ht₃, hf₃⟩ := h₂ id o₂ h₂'
  ⟨o₃, h₃, hc₃.trans hc₂, fun xs hx => ht₃ xs (ht₂ xs hx), fun fo hx =>
    let ⟨fo₂, hx₂, he₂⟩ := hf₂ fo hx
    let ⟨fo₃, hx₃, he₃⟩ := hf₃ fo₂ hx₂
    ⟨fo₃, hx₃, he₃.trans he₂⟩⟩

/-- An update that leaves the store as it is keeps every object. -/
theorem Frozen.of_store {w w' : World σ} (h : w'.store = w.store) : Frozen w w' := by
  rw [Frozen, h]; exact Frozen.refl w

/-- Python's world, for the effects: at every level, no update changes an existing object's class,
a tuple's payload, or a function's code and captures (`Frozen`). -/
def spec : Effects.WorldSpec (World σ) Start :=
  { immEq := ImmEq, same := Same, same_refl := Same.refl,
    same_trans := fun _ _ _ _ => Same.trans, inCall := HasInCall.inCall,
    step := Frozen, step_refl := Frozen.refl }

/-- A new module entry keeps every entry of the table. -/
theorem Modules.extends_addNew (m : Modules σ) (name : String) (obj : ObjId) (dict : Option ObjId) :
    m.Extends (m.addNew name obj dict) := by
  intro k e he
  unfold Modules.addNew
  split
  · exact he
  · rename_i h₀
    by_cases hk : name = k
    · subst hk
      simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at h₀
      rw [h₀] at he
      cases he
    · simp [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, hk, he]

/-- A new module keeps the model modules. -/
theorem Modules.addNew_models (m : Modules σ) (name : String) (obj : ObjId) (dict : Option ObjId) :
    (m.addNew name obj dict).models = m.models := by
  unfold Modules.addNew; split <;> rfl

/-! ## How the parts of the world change -/

/-- An allocation changes no protected state. -/
theorem same_allocObj (s : Start) (o : Obj σ) (w : World σ) : Same s w (w.allocObj o) := by
  refine ⟨by simp [World.allocObj, ObjStore.size_alloc], fun id o' _ h => ?_,
    Modules.Extends.refl _, rfl, rfl⟩
  have hlt : id < w.store.size := by
    simp only [ObjStore.get?, ObjStore.size] at h ⊢
    exact (Array.getElem?_eq_some_iff.mp h).1
  simp only [World.allocObj]
  rw [ObjStore.get?_alloc_lt _ _ hlt]
  exact h

/-- Two worlds that a `pure` operation can't tell apart stay so after the same allocation. -/
theorem immEq_allocObj {s : Start} (o : Obj σ) {w₁ w₂ : World σ} (h : ImmEq s w₁ w₂) :
    ImmEq s (w₁.allocObj o) (w₂.allocObj o) := by
  obtain ⟨hs, hn, ho, hm⟩ := h
  refine ⟨by simp [World.allocObj, ObjStore.size_alloc, hs], fun id hid => ?_, fun id hid => ?_,
    hm⟩
  · simp only [World.allocObj, ObjStore.get?_alloc, hs, hn id hid]
  · simp only [World.allocObj, ObjStore.get?_alloc, hs]
    split
    · rfl
    · exact ho id hid

/-- An update of an object made since the start changes no protected state. -/
theorem same_updObj {s : Start} {id : ObjId} (hid : s.storeSize ≤ id) (f : Obj σ → Obj σ)
    (w : World σ) : Same s w (w.updObj id f) := by
  refine ⟨by simp [World.updObj, ObjStore.size_update], fun id' o hlt h => ?_,
    Modules.Extends.refl _, rfl, rfl⟩
  simp only [World.updObj]
  rw [ObjStore.get?_update_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hid))]
  exact h

/-- Two worlds that a `pure` operation can't tell apart stay so after the same update of an
object made since the start. -/
theorem immEq_updObj {s : Start} {id : ObjId} (hid : s.storeSize ≤ id) (f : Obj σ → Obj σ)
    {w₁ w₂ : World σ} (h : ImmEq s w₁ w₂) : ImmEq s (w₁.updObj id f) (w₂.updObj id f) := by
  obtain ⟨hs, hn, ho, hm⟩ := h
  refine ⟨by simp [World.updObj, ObjStore.size_update, hs], fun id' hid' => ?_,
    fun id' hid' => ?_, hm⟩
  · simp only [World.updObj]
    by_cases he : id = id'
    · subst he; rw [ObjStore.get?_update_self, ObjStore.get?_update_self, hn id hid']
    · rw [ObjStore.get?_update_ne _ _ he, ObjStore.get?_update_ne _ _ he]; exact hn id' hid'
  · simp only [World.updObj]
    have hne : id ≠ id' := Nat.ne_of_gt (Nat.lt_of_lt_of_le hid' hid)
    rw [ObjStore.get?_update_ne _ _ hne, ObjStore.get?_update_ne _ _ hne]
    exact ho id' hid'

/-- An allocation keeps every object. -/
theorem frozen_allocObj (o : Obj σ) (w : World σ) : Frozen w (w.allocObj o) := by
  intro id o' h
  have hlt : id < w.store.size := by
    simp only [ObjStore.get?, ObjStore.size] at h ⊢
    exact (Array.getElem?_eq_some_iff.mp h).1
  exact ⟨o', by simp only [World.allocObj]; rw [ObjStore.get?_alloc_lt _ _ hlt]; exact h, rfl,
    fun _ h => h, fun fo h => ⟨fo, h, rfl⟩⟩

/-- **A change of an object that keeps its class, a tuple's items, and a function's code and
captures keeps every object.** -/
theorem frozen_updObj {id : ObjId} {f : Obj σ → Obj σ} (hf : ∀ o, Obj.Frozen o (f o))
    (w : World σ) : Frozen w (w.updObj id f) := by
  intro id' o h
  simp only [World.updObj]
  by_cases he : id = id'
  · subst he
    rw [ObjStore.get?_update_self, h]
    exact ⟨f o, rfl, hf o⟩
  · rw [ObjStore.get?_update_ne _ _ he]
    exact ⟨o, h, rfl, fun _ h => h, fun fo h => ⟨fo, h, rfl⟩⟩

end

end StrataPython.Dyn.Sem
