/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.ModelStart

set_option autoImplicit false

/-!
# The start binds each attribute to its named adapter

* `modelStartBy_binds`: every world that `modelStartBy` makes, at any index of the adapters'
  functions, binds each attribute to the function at its adapter's index (`startBinds`).
* `modelStart_binds`: every world that `modelStart` makes binds each attribute of the run's model
  modules to its named adapter (`startBinds`): the attribute's entry of the model table is the
  value whose adapter is a function object of the store, made as `py.mkClosure[[]]` makes it, whose
  code is the function of the adapters' module that the attribute names.
* `modelStart_attrsOf`: and its model table gives the attributes of every model module, so that
  the module's import hook finds them (`importModel_read`).
* `modelStartBy_classes`: each row of its model table's classes holds the class that the module
  table keeps under the class's key, where the models' maker keeps it (`keptClass?`).
* `adapterIndexAt_only`: in a module of any run model whose functions have distinct names, as the
  linker makes them, the adapter's function is the only function of its name; `adapterIndex_only`
  at the Python semantics.
* `adapterIndex_eq_at`: the Python semantics' adapter index is the general one (`adapterIndexAt`)
  at its run model's tags of Python's calling convention.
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
private theorem resolveAttr_ok {index : AdapterIndex} {ma : String × ModelAttr}
    {r : String × ModelAttr × Nat} (h : resolveAttr index ma = .ok r) :
    r = (ma.1, ma.2, r.2.2) ∧ index ma.2.adapter = .ok r.2.2 := by
  unfold resolveAttr at h
  cases ha : index ma.2.adapter with
  | error e => simp only [ha, bind, Except.bind] at h; exact nomatch h
  | ok i =>
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- The function object that the start makes for an adapter is that adapter's. -/
private theorem isAdapterObj_adapterObj {index : AdapterIndex} {f : String} {i : Nat}
    (h : index f = .ok i) : isAdapterObj index f (adapterObj i f) = true := by
  simp only [isAdapterObj, adapterObj, h, beq_self_eq_true, Bool.and_self]

/-- **A world that the start makes** is the start's world of the set's attributes, each with its
module and its adapter's index, and of its classes as the start made them: resolving the
attributes and making the classes both succeed. Of its methods it says only that the world is made
from some list of them. -/
private theorem modelStartBy_ok {index : AdapterIndex} {rm : RunModels} {w : World Run}
    (h : modelStartBy index rm = .ok w) :
    ∃ fs ms made, (ModelModules.flat rm.modules).mapM (resolveAttr index) = .ok fs ∧
      startClasses (ModelClasses.flat rm.classes) = .ok made ∧
      w = startWorld rm fs ms made.1 made.2 := by
  unfold modelStartBy at h
  cases hc : rm.check with
  | error _ => simp only [hc, bind, Except.bind] at h; exact nomatch h
  | ok _ =>
  cases hl : classClash? rm with
  | some _ =>
    simp only [hc, hl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    exact nomatch h
  | none =>
  cases hf : (ModelModules.flat rm.modules).mapM (resolveAttr index) with
  | error _ => simp only [hc, hl, hf, bind, Except.bind] at h; exact nomatch h
  | ok fs =>
  cases hm : (ModelClasses.methods rm.classes).mapM (resolveMethod index) with
  | error _ => simp only [hc, hl, hf, hm, bind, Except.bind] at h; exact nomatch h
  | ok ms =>
  cases hs : startClasses (ModelClasses.flat rm.classes) with
  | error _ =>
    simp only [hc, hl, hf, hm, hs, bind, Except.bind] at h; exact nomatch h
  | ok made =>
  simp only [hc, hl, hf, hm, hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  exact ⟨fs, ms, made, rfl, rfl, h.symm⟩

/-- **The start binds each attribute to its named adapter**, at every index of the adapters'
functions: every world that `modelStartBy` makes satisfies `startBinds`, so the value of each
attribute holds a plain function object whose code is the function at the index of its named
adapter, with no cells. A call of the attribute calls that object (`Proto.callN`). -/
theorem modelStartBy_binds {index : AdapterIndex} {rm : RunModels} {w : World Run}
    (h : modelStartBy index rm = .ok w) : startBinds index rm w = true := by
  obtain ⟨fs, ms, made, hf, -, rfl⟩ := modelStartBy_ok h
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
  simp only [beq_self_eq_true, Bool.true_and, ObjStore.get?, ObjStore.size]
  rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_toArray, List.getElem?_append_left (by simpa [List.length_map] using hl ▸ hk')]
  simp only [List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hk'), Option.map_some, hfs]
  exact isAdapterObj_adapterObj ha

/-- **The start binds each attribute to its named adapter** in the module that the Python semantics
runs: the function of the adapters' module of the attribute's adapter name, which is the only one
when the module's functions have distinct names (`adapterIndex_only`). -/
theorem modelStart_binds {lm : LModule PySem.model.at} {rm : RunModels} {w : World Run}
    (h : modelStart lm rm = .ok w) : startBinds (adapterIndex lm) rm w = true :=
  modelStartBy_binds h

/-- The function that `findFunc` finds is the module's function at its index, of the name it
looks for. -/
private theorem findFunc_some {M : RunModel} {lm : LModule M} {code : Name}
    {b : LBody M} {i : Nat} (h : findFunc lm code = some (b, i)) :
    lm.funcs[i]? = some b ∧ b.name = code := by
  unfold findFunc at h
  exact ⟨Array.mem_zipIdx_iff_getElem?.mp (Array.mem_of_find?_eq_some h),
    by simpa using Array.find?_some h⟩

/-- An adapter's index is that of the function that `findFunc` finds for its name. -/
private theorem adapterIndexAt_findFunc {M : RunModel} {params : List Ty} {ret : Ty}
    {lm : LModule M} {f : String} {i : Nat} (h : adapterIndexAt params ret lm f = .ok i) :
    ∃ b, findFunc lm (ModelModules.adapterCode f) = some (b, i) := by
  unfold adapterIndexAt at h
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
theorem adapterIndexAt_only {M : RunModel} {params : List Ty} {ret : Ty} {lm : LModule M}
    {f : String} {i : Nat} (hu : (lm.funcs.toList.map (·.name)).Nodup)
    (h : adapterIndexAt params ret lm f = .ok i)
    {j : Nat} (hj : j < lm.funcs.size) (hn : lm.funcs[j].name = ModelModules.adapterCode f) :
    j = i := by
  obtain ⟨b, hb⟩ := adapterIndexAt_findFunc h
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

/-- The Python semantics' adapter index is the general one (`adapterIndexAt`) at its run model's
tags of Python's calling convention. -/
theorem adapterIndex_eq_at (lm : LModule PySem.model.at) :
    adapterIndex lm = adapterIndexAt pyCallParams pyCallRet lm := rfl

/-- **The adapter is the only function of its name** in a module that the Python semantics runs
whose functions have distinct names (`adapterIndexAt_only`). -/
theorem adapterIndex_only {lm : LModule PySem.model.at} {f : String} {i : Nat}
    (hu : (lm.funcs.toList.map (·.name)).Nodup) (h : adapterIndex lm f = .ok i)
    {j : Nat} (hj : j < lm.funcs.size) (hn : lm.funcs[j].name = ModelModules.adapterCode f) :
    j = i :=
  adapterIndexAt_only hu h hj hn

/-- **The start's model table gives the attributes of every model module**: so its import hook
finds them, in the start's world and, since no rule writes the table, in every world of the
run. -/
theorem modelStart_attrsOf {lm : LModule PySem.model.at} {rm : RunModels} {w : World Run}
    (h : modelStart lm rm = .ok w) {module : String} {attrs : Array ModelAttr}
    (hm : (module, attrs) ∈ rm.modules) : (w.modules.models.attrsOf module).isSome := by
  obtain ⟨fs, ms, made, -, -, rfl⟩ := modelStartBy_ok h
  have hc : (rm.modules.map (·.1)).contains module = true :=
    Array.contains_iff_mem.mpr (Array.mem_map.mpr ⟨_, hm, rfl⟩)
  simp only [ModelTable.attrsOf, startWorld, hc, ↓reduceIte, Option.isSome_some]

/-- The classes that the start made are those that the module table keeps under their keys,
each the object that its making returned (`startClasses`). -/
private theorem startClasses_kept {cs : List (String × RunModelClass)}
    {made : World Run × Array ObjId} (h : startClasses cs = .ok made) :
    ∀ x ∈ cs.zip made.2.toList, keptClass? made.1 x.1.1 x.1.2.name = some x.2 := by
  unfold startClasses at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · next vs w _ =>
    cases hi : vs.mapM classObj with
    | error e => simp only [hi, bind, Except.bind] at h; exact nomatch h
    | ok ids =>
      cases hc : (cs.zip ids).all fun x => keptClass? w x.1.1 x.1.2.name == some x.2 with
      | false =>
        simp only [hi, hc, bind, Except.bind, Bool.false_eq_true, ↓reduceIte, throw,
          throwThe, MonadExceptOf.throw] at h
        exact nomatch h
      | true =>
        simp only [hi, hc, bind, Except.bind, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at h
        subst h
        intro x hx
        simp only at hx
        exact beq_iff_eq.mp (List.all_eq_true.mp hc x hx)

/-- A row of the classes' rows is that of a class of the set, made as the object paired with it. -/
private theorem classRows_mem {cs : ModelClasses} {ids : Array ObjId} {b : Nat}
    {r : ModelClassRow} (h : r ∈ classRows cs ids b) :
    ∃ m c id, ((m, c), id) ∈ (ModelClasses.flat cs).zip ids.toList ∧ r.module = m ∧
      r.name = c.name ∧ r.cls = id := by
  unfold classRows at h
  obtain ⟨⟨⟨⟨m, c⟩, id⟩, j⟩, hx, rfl⟩ := Array.mem_map.mp h
  exact ⟨m, c, id, (List.of_mem_zip (List.mem_toArray.mp hx)).1, rfl, rfl, rfl⟩

/-- The start's world keeps under each key the class that the classes' making kept there: it
adds only objects, after the others, and the model table. -/
private theorem keptClass?_startWorld {rm : RunModels} {fs : List (String × ModelAttr × Nat)}
    {ms : List (String × String × ModelAttr × Nat)} {wc : World Run} {ids : Array ObjId}
    {module name : String} {id : ObjId} (h : keptClass? wc module name = some id) :
    keptClass? (startWorld rm fs ms wc ids) module name = some id := by
  unfold keptClass? at h ⊢
  simp only [startWorld]
  cases he : wc.modules.map[Modules.modelClassModule module name]? with
  | none => simp only [he, bind, Option.bind] at h; exact nomatch h
  | some e =>
    simp only [he, bind, Option.bind] at h ⊢
    cases ho : wc.store.get? e.obj with
    | none => simp only [ho] at h; exact nomatch h
    | some o =>
      have hlt : e.obj < wc.store.objs.size := (Array.getElem?_eq_some_iff.mp ho).1
      have ho' : ObjStore.get? ⟨wc.store.objs ++ ((fs.map fun x => adapterObj x.2.2 x.2.1.adapter) ++
          ms.map fun x => adapterObj x.2.2.2 x.2.2.1.adapter).toArray⟩ e.obj = some o := by
        simp only [ObjStore.get?, Array.getElem?_append_left hlt]; exact ho
      rw [ho']; rw [ho] at h; exact h

/-- **Each row of the start's classes holds the class kept under its key**: in every world that
`modelStartBy` makes, the object of each row of its model table's classes is the class that the
module table keeps under the key of the row's module and name (`keptClass?`,
`Modules.modelClassModule`), where the models' maker keeps the class it made and returned. So a
read of a class of the run by its row and a read by its key agree. -/
theorem modelStartBy_classes {index : AdapterIndex} {rm : RunModels} {w : World Run}
    (h : modelStartBy index rm = .ok w) {r : ModelClassRow} (hr : r ∈ w.modules.models.classes) :
    keptClass? w r.module r.name = some r.cls := by
  obtain ⟨fs, ms, made, -, hc, rfl⟩ := modelStartBy_ok h
  have hr' : r ∈ classRows rm.classes made.2 (made.1.store.size + fs.length) := hr
  obtain ⟨m, c, id, hx, hm, hn, hi⟩ := classRows_mem hr'
  rw [hm, hn, hi]
  exact keptClass?_startWorld (startClasses_kept hc ((m, c), id) hx)

end

end StrataPython.Dyn.Sem
