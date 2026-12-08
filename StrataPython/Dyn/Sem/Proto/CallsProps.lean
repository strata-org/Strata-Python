/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Calls

set_option autoImplicit false

/-!
# Properties of the call binder's definitions

* `alignDefaults_getElem?`: `alignDefaults` gives the last positional parameters a function's
  `__defaults__`, in order, and the others no default.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

/-- **`alignDefaults` gives the defaults to the last positional parameters**: when the tuple `ds`
has at most `nPos` items, the `i`-th of the `nPos` positional parameters has no default when it
comes before the last `ds.size` of them, and otherwise the item of `ds` at its place among those
last ones; there is no entry past the `nPos` parameters. -/
theorem alignDefaults_getElem? {V : Type} (nPos : Nat) (ds : Array V) (h : ds.size ≤ nPos)
    (i : Nat) :
    (alignDefaults nPos ds)[i]? =
      if h₁ : i < nPos - ds.size then some none
      else if h₂ : i < nPos then some (some (ds[i - (nPos - ds.size)]'(by omega)))
      else none := by
  rw [alignDefaults]
  split
  · rename_i h₁
    rw [Array.getElem?_append_left (by simpa using h₁)]
    simp [h₁]
  · rename_i h₁
    rw [Array.getElem?_append_right (by simp; omega)]
    simp only [Array.size_replicate, Array.getElem?_map]
    split
    · rw [Array.getElem?_eq_getElem (by omega)]; rfl
    · rw [Array.getElem?_eq_none (by omega)]; rfl

end

end StrataPython.Dyn.Sem.Proto
