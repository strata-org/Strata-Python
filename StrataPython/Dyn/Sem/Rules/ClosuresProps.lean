/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Rules.Closures

set_option autoImplicit false

/-!
# `closureValues` gives a function's cell objects in capture order, or `none`

`closureValues_cellObjs`: on captures that are all cell objects, `closureValues` gives their
objects, in the order of the captures, which is what a function's `__closure__` shows.
`closureValues_some`: when `closureValues` gives an array, every capture has the cell object's
tag, so a capture of any other type, such as a machine cell, anywhere among the captures, makes it
give `none`.

`cellObjTags` and `cellObjPayload` are the tags and the payload of a list of cell objects, which
the first statement needs.
-/

namespace StrataPython.Dyn.Sem.Rules

open Strata.Dyn.Exec

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ]

/-- The tags of `n` cell objects, each the tag `tc`. -/
@[instance_reducible] def cellObjTags (tc : TagOf σ CellObj) : (n : Nat) → TagsOf σ (List.replicate n CellObj)
  | 0 => TagsOf.nil
  | n + 1 => @TagsOf.cons σ _ _ CellObj (List.replicate n CellObj) tc (cellObjTags tc n)

/-- The payload of the cell objects `cs`, in their order. -/
def cellObjPayload : (cs : List CellObj) → Payload (List.replicate cs.length CellObj)
  | [] => ()
  | [c] => c
  | c :: d :: cs => (c, cellObjPayload (d :: cs))

/-- **`closureValues` gives the cell objects in capture order**: on captures that are all cell
objects, with the tag `tc`, it gives the object of each, in the order of the captures. -/
theorem closureValues_cellObjs (tc : TagOf σ CellObj) (cs : List CellObj) :
    @closureValues σ _ _ tc (List.replicate cs.length CellObj) (cellObjTags tc cs.length)
      (cellObjPayload cs) = some (cs.map (·.obj)).toArray := by
  suffices hl : closureList tc (List.replicate cs.length CellObj) (cellObjTags tc cs.length)
      (cellObjPayload cs) = some (cs.map (·.obj)) by
    simp [closureValues, hl]
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [cellObjPayload, closureList, cellObjTags, TagsOf.cons, cellValue?]
    | cons d rest =>
      simp only [List.length, List.replicate, cellObjPayload, cellObjTags] at ih ⊢
      simp [closureList, TagsOf.tail, TagsOf.cons, cellValue?, ih]

/-- A capture for which `cellValue?` gives an object has the tag `tc` of a cell object. -/
private theorem cellValue?_some (tc : TagOf σ CellObj) {a : Type} (t : TagOf σ a) (x : a)
    (v : Value) (h : cellValue? tc t x = some v) : t.tag = tc.tag := by
  unfold cellValue? at h
  split at h
  · assumption
  · cases h

/-- When `closureList` gives a list, the tag of every capture is the tag `tc` of a cell object. -/
private theorem closureList_some (tc : TagOf σ CellObj) : (cs : List Type) → (ts : TagsOf σ cs) →
    (p : Payload cs) → (vs : List Value) → closureList tc cs ts p = some vs →
    ∀ t ∈ ts.tags, t = tc.tag
  | [], ⟨tags, hok⟩, _, _, _ => by
    intro t ht
    cases tags with
    | nil => cases ht
    | cons _ _ => cases hok
  | [_], ⟨tags, hok⟩, x, _, h => by
    intro t ht
    match tags, hok with
    | [t0], _ =>
      simp only [closureList, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, _⟩ := h
      have ht0 : t = t0 := by simpa using ht
      subst ht0
      exact cellValue?_some tc _ x v hv
  | _ :: b :: cs, ⟨tags, hok⟩, (x, rest), _, h => by
    intro t ht
    match tags, hok with
    | t0 :: tl, hok =>
      simp only [closureList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, ws, hws, _⟩ := h
      rcases List.mem_cons.mp ht with h0 | h1
      · subst h0
        exact cellValue?_some tc _ x v hv
      · exact closureList_some tc (b :: cs) ⟨tl, (List.cons.inj hok).2⟩ rest ws hws t h1

/-- **A capture of another type gives no `__closure__`**: when `closureValues` gives an array,
the tag of every capture is the tag `tc` of a cell object.  So a capture of any other type, such as
a machine cell, anywhere among the captures, makes `closureValues` give `none`. -/
theorem closureValues_some (tc : TagOf σ CellObj) (cs : List Type) [ts : TagsOf σ cs]
    (cells : Payload cs) (vs : Array Value) (h : closureValues tc cs cells = some vs) :
    ∀ t ∈ ts.tags, t = tc.tag := by
  simp only [closureValues, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, _⟩ := h
  exact closureList_some tc cs ts cells l hl

end

end StrataPython.Dyn.Sem.Rules
