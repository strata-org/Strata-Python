/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.ModelStart

set_option autoImplicit false

/-!
# The start binds each attribute to its named adapter

* `modelStart_binds`: every world that `modelStart` makes binds each attribute of the run's model
  modules to its named adapter (`startBinds`): the attribute's entry of the model table is the
  value whose adapter is a function object of the store, made as `py.mkClosure[[]]` makes it, whose
  code is the function of the adapters' module that the attribute names.
* `modelStart_attrsOf`: and its model table gives the attributes of every model module, so that
  the module's import hook finds them (`importModel_read`).
* `adapterIndex_only`: in a module whose functions have distinct names, as the linker makes them,
  the adapter's function is the only function of its name.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn

public section

/-- A map in `Except` over a list that succeeds gives a result for each element, the step's
result at it. -/
private theorem mapM_ok {α β ε : Type} {g : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
      ∃ hl : ys.length = xs.length, ∀ (k : Nat) (hk : k < xs.length), g xs[k] = .ok (ys[k]'(hl ▸ hk))
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | error e => simp only [hx, bind, Except.bind] at h; exact nomatch h
    | ok b =>
      cases hr : xs.mapM g with
      | error e => simp only [hx, hr, bind, Except.bind] at h; exact nomatch h
      | ok bs =>
        simp only [hx, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hk⟩ := mapM_ok hr
        refine ⟨by simp only [List.length_cons, hl], fun k hk' => ?_⟩
        cases k with
        | zero => exact hx
        | succ k => exact hk k (by simp only [List.length_cons] at hk'; omega)

/-- A resolved attribute is the attribute, with its module and its adapter's index. -/
private theorem resolveAttr_ok {lm : LModule PySem.model.at} {ma : String × ModelAttr}
    {r : String × ModelAttr × Nat} (h : resolveAttr lm ma = .ok r) :
    r = (ma.1, ma.2, r.2.2) ∧ adapterIndex lm ma.2.adapter = .ok r.2.2 := by
  unfold resolveAttr at h
  cases ha : adapterIndex lm ma.2.adapter with
  | error e => simp only [ha, bind, Except.bind] at h; exact nomatch h
  | ok i =>
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- The function object that the start makes for an adapter is that adapter's. -/
private theorem isAdapterObj_adapterObj {lm : LModule PySem.model.at} {f : String} {i : Nat}
    (h : adapterIndex lm f = .ok i) : isAdapterObj lm f (adapterObj i f) = true := by
  simp only [isAdapterObj, adapterObj, h, beq_self_eq_true, Bool.and_self]

/-- **The start binds each attribute to its named adapter**: every world that `modelStart` makes
satisfies `startBinds`, so the value of each attribute holds, as its adapter, a function object of
the first function of the adapters' module of the attribute's adapter name, which is the only one
when the module's functions have distinct names (`adapterIndex_only`). A call of the attribute
calls that object (`Proto.callN`). -/
theorem modelStart_binds {lm : LModule PySem.model.at} {rm : RunModels} {w : World Run}
    (h : modelStart lm rm = .ok w) : startBinds lm rm w = true := by
  unfold modelStart at h
  cases hc : rm.check with
  | error e => simp only [hc, bind, Except.bind] at h; exact nomatch h
  | ok u =>
    cases hf : (ModelModules.flat rm.modules).mapM (resolveAttr lm) with
    | error e => simp only [hc, hf, bind, Except.bind] at h; exact nomatch h
    | ok fs =>
      simp only [hc, hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hl, hk⟩ := mapM_ok hf
      simp only [startBinds, startWorld, beq_self_eq_true, Bool.true_and, List.size_toArray,
        List.length_map, List.length_zipIdx, hl, List.all_eq_true]
      intro ⟨⟨m, a⟩, k⟩ hmem
      obtain ⟨-, hk0, hget0⟩ := List.mem_zipIdx hmem
      have hk' : k < (ModelModules.flat rm.modules).length := by omega
      have hget : (ModelModules.flat rm.modules)[k] = (m, a) := by
        simp only [Nat.sub_zero] at hget0; exact hget0.symm
      obtain ⟨hr, ha⟩ := resolveAttr_ok (hk k hk')
      have hfs : fs[k]'(hl ▸ hk') = (m, a, (fs[k]'(hl ▸ hk')).2.2) := by rw [hget] at hr; exact hr
      rw [hget] at ha
      generalize (fs[k]'(hl ▸ hk')).2.2 = i at hfs ha
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem (hl ▸ hk'), Option.map_some, hfs, Nat.zero_add]
      simp only [beq_self_eq_true, Bool.true_and, ObjStore.get?]
      rw [show adapterBase + k = (w0 : World Run).store.objs.size + k from rfl,
        Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hk'),
        Option.map_some, hfs]
      exact isAdapterObj_adapterObj ha

/-- The function that `findFunc` finds is the module's function at its index, of the name it
looks for. -/
private theorem findFunc_some {lm : LModule PySem.model.at} {code : Name}
    {b : LBody PySem.model.at} {i : Nat} (h : findFunc lm code = some (b, i)) :
    lm.funcs[i]? = some b ∧ b.name = code := by
  unfold findFunc at h
  exact ⟨Array.mem_zipIdx_iff_getElem?.mp (Array.mem_of_find?_eq_some h),
    by simpa using Array.find?_some h⟩

/-- An adapter's index is that of the function that `findFunc` finds for its name. -/
private theorem adapterIndex_findFunc {lm : LModule PySem.model.at} {f : String} {i : Nat}
    (h : adapterIndex lm f = .ok i) :
    ∃ b, findFunc lm (ModelModules.adapterCode f) = some (b, i) := by
  unfold adapterIndex at h
  cases hf : findFunc lm (ModelModules.adapterCode f) with
  | none => simp only [hf] at h; exact nomatch h
  | some p =>
    obtain ⟨b, i'⟩ := p
    simp only [hf] at h
    split at h
    · exact nomatch h
    · split at h
      · simp only [Except.ok.injEq] at h; exact ⟨b, h ▸ rfl⟩
      · split at h <;> exact nomatch h

/-- **The adapter is the only function of its name** in a module whose functions have distinct
names, as `link` makes them, since it refuses a function named twice: every function of the module
named as the adapter `f`'s code is the one whose index the start takes. Without that hypothesis a
module could hold a second function of the name, which the start would not see. -/
theorem adapterIndex_only {lm : LModule PySem.model.at} {f : String} {i : Nat}
    (hu : (lm.funcs.toList.map (·.name)).Nodup) (h : adapterIndex lm f = .ok i)
    {j : Nat} (hj : j < lm.funcs.size) (hn : lm.funcs[j].name = ModelModules.adapterCode f) :
    j = i := by
  obtain ⟨b, hb⟩ := adapterIndex_findFunc h
  obtain ⟨hi, hbn⟩ := findFunc_some hb
  have hi' : i < lm.funcs.size := by
    rcases Nat.lt_or_ge i lm.funcs.size with h' | h'
    · exact h'
    · simp only [Array.getElem?_eq_none h'] at hi; exact nomatch hi
  have hbi : lm.funcs[i] = b := by
    simpa only [Array.getElem?_eq_getElem hi', Option.some.injEq] using hi
  have hl : j < (lm.funcs.toList.map (·.name)).length := by simpa using hj
  have hl' : i < (lm.funcs.toList.map (·.name)).length := by simpa using hi'
  exact (List.Nodup.getElem_inj hu (hi := hl) (hj := hl')).mp
    (by simp only [List.getElem_map, Array.getElem_toList, hn, hbi, hbn])

/-- **The start's model table gives the attributes of every model module**: so its import hook
finds them, in the start's world and, since no rule writes the table, in every world of the
run. -/
theorem modelStart_attrsOf {lm : LModule PySem.model.at} {rm : RunModels} {w : World Run}
    (h : modelStart lm rm = .ok w) {module : String} {attrs : Array ModelAttr}
    (hm : (module, attrs) ∈ rm.modules) : (w.modules.models.attrsOf module).isSome := by
  unfold modelStart at h
  cases hc : rm.check with
  | error e => simp only [hc, bind, Except.bind] at h; exact nomatch h
  | ok u =>
    cases hf : (ModelModules.flat rm.modules).mapM (resolveAttr lm) with
    | error e => simp only [hc, hf, bind, Except.bind] at h; exact nomatch h
    | ok fs =>
      simp only [hc, hf, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hc : (rm.modules.map (·.1)).contains module = true :=
        Array.contains_iff_mem.mpr (Array.mem_map.mpr ⟨_, hm, rfl⟩)
      simp only [ModelTable.attrsOf, startWorld, hc, ↓reduceIte, Option.isSome_some]

end

end StrataPython.Dyn.Sem
