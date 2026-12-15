/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import StrataDyn.Util.Suffixes

/-!
# The block writer of a pass over a function's bodies

The regions pass (`StrataDyn/Lower/Regions.lean`) and the lowering (`StrataDyn/Lower.lean`)
each rewrite a function's blocks one instruction at a time into new ones.  Both write the same
way: the function's names and labels, with fresh ones named after a stem (`ValueNames`,
`Suffixes`); the blocks finished so far and the one open; a region written apart from the open
block; and a fragment's values bound where it lands.  `Writer` is that state, its operations
pure functions of it, which each pass lifts into its own monad.  Every instruction written
satisfies `P`, a property the pass keeps of its output (the lowering's: no successors), so the
blocks finished keep it too.
-/

namespace Strata.Dyn.Lower

public section

variable {env : Env Unit} {α : Type} {P : Instruction env α → Prop}

/-- The names and labels of the function so far, the blocks finished, and the open block, every
instruction of which satisfies `P`. -/
structure Writer (env : Env Unit) (α : Type) (P : Instruction env α → Prop) where
  values : ValueNames
  labels : Suffixes
  blocks : Array (Block env α) := #[]
  label : Label := ⟨.base⟩
  params : Array (ValDecl env) := #[]
  instrs : Array (Instruction env α) := #[]
  info : α
  blocks_ok : ∀ b ∈ blocks, ∀ i ∈ b.instrs, P i := by simp
  instrs_ok : ∀ i ∈ instrs, P i := by simp

namespace Writer

/-- The writer of a function whose values are named `names` and whose blocks, at any depth, are
labelled `labels`, before anything is written. -/
def of (names : Array Name) (labels : Array Name) (info : α) : Writer env α P :=
  { values := .of names, labels := .of labels, info }

/-- The names of the function's values, those written so far included. -/
def names (w : Writer env α P) : Array Name := w.values.names

/-- A fresh value named after `stem`. -/
def freshVal (w : Writer env α P) (stem : Name) : ValId × Writer env α P :=
  let (v, values) := w.values.fresh stem
  (v, { w with values })

/-- A fresh label named after `stem`. -/
def freshLabel (w : Writer env α P) (stem : Name) : Label × Writer env α P :=
  let (name, labels) := w.labels.fresh stem
  (⟨name⟩, { w with labels })

/-- A value for each of a fragment's names `names`, where it lands: `bound i` where it is bound
there (an operand, the result it stands for), else a fresh one named after it. -/
def bind (w : Writer env α P) (names : Array Name) (bound : Nat → Option ValId) :
    Array ValId × Writer env α P :=
  names.zipIdx.foldl (init := (#[], w)) fun (vals, w) (name, i) =>
    match bound i with
    | some v => (vals.push v, w)
    | none => let (v, w) := w.freshVal name; (vals.push v, w)

/-- `i`, which satisfies `P`, appended to the open block. -/
def emit (w : Writer env α P) (i : Instruction env α) (h : P i) : Writer env α P :=
  { w with
    instrs := w.instrs.push i
    instrs_ok := fun j hj => (Array.mem_push.mp hj).elim (w.instrs_ok j) (· ▸ h) }

/-- The block `label`, taking `params` and annotated `info`, opened. -/
def start (w : Writer env α P) (label : Label) (params : Array (ValDecl env)) (info : α) :
    Writer env α P :=
  { w with label, params, instrs := #[], info, instrs_ok := by simp }

/-- The open block closed by `term`. -/
def finish (w : Writer env α P) (term : Terminator env α) : Writer env α P :=
  { w with
    blocks := w.blocks.push ⟨w.label, w.params, w.instrs, term, w.info⟩
    blocks_ok := fun b hb => (Array.mem_push.mp hb).elim (w.blocks_ok b) fun e => e ▸ w.instrs_ok }

/-- `bs`, whose instructions satisfy `P`, appended to the finished blocks. -/
def append (w : Writer env α P) (bs : Array (Block env α)) (h : ∀ b ∈ bs, ∀ i ∈ b.instrs, P i) :
    Writer env α P :=
  { w with
    blocks := w.blocks ++ bs
    blocks_ok := fun b hb => (Array.mem_append.mp hb).elim (w.blocks_ok b) (h b) }

/-- The writer with nothing finished, its names, labels and open block kept: where a region is
written apart (`resume`). -/
def apart (w : Writer env α P) : Writer env α P := { w with blocks := #[], blocks_ok := by simp }

/-- After a region was written apart from `outer` into `inner`: `inner`'s names and labels,
`outer`'s blocks and open block. -/
def resume (outer inner : Writer env α P) : Writer env α P :=
  { outer with values := inner.values, labels := inner.labels }

end Writer

end

end Strata.Dyn.Lower
