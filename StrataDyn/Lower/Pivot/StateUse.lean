/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.State
public import Std.Data.HashSet
import all StrataDyn.Lower.State

set_option autoImplicit false

/-!
# The state use, one scan per function

`Lower.directUse` scans all of a function's blocks, and reads its frame, once per state variable.
`directUseFast` scans them once, into the set of the operations they apply, and reads the frame
once; `stateUseFast` is `Lower.stateUse` with it, which compiled code runs (`stateUse_eq_fast`).
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lower

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- `s` with the operation `i` applies, if it applies one. -/
def addApplied (s : Std.HashSet Name) : Instruction env α → Std.HashSet Name
  | .apply _ _ r .. => s.insert r.name
  | .const .. => s

/-- The operations the instructions of `fn` apply, in its body, its regions and its contract. -/
def appliedNames (fn : Func env α) : Std.HashSet Name :=
  fn.allBlocks.foldl (fun s b => b.instrs.foldl addApplied s) ∅

/-- Folding `f`, whose step adds `n` exactly where `q` holds of the element, holds `n` where the
start does or `q` holds of an element. -/
private theorem contains_foldl {β : Type} {f : Std.HashSet Name → β → Std.HashSet Name}
    {q : β → Bool} {n : Name} (hf : ∀ s x, (f s x).contains n = (s.contains n || q x)) :
    ∀ (xs : List β) (s : Std.HashSet Name), (xs.foldl f s).contains n = (s.contains n || xs.any q)
  | [], s => by simp
  | x :: xs, s => by simp [contains_foldl hf xs, hf, Bool.or_assoc]

omit [base ≼ env] in
/-- `appliedNames` holds exactly the operations `Func.applies` finds. -/
private theorem contains_appliedNames (fn : Func env α) (n : Name) :
    (appliedNames fn).contains n = fn.applies (· == n) := by
  have hi : ∀ s (i : Instruction env α),
      (addApplied s i).contains n = (s.contains n || i.applies (· == n)) := by
    intro s i
    cases i <;> simp [addApplied, Instruction.applies, Std.HashSet.contains_insert, Bool.or_comm]
  have hb : ∀ s (b : Block env α),
      (b.instrs.foldl addApplied s).contains n =
        (s.contains n || b.instrs.any (·.applies (· == n))) := by
    intro s b
    rw [← Array.foldl_toList, contains_foldl hi, Array.any_toList]
  simp [appliedNames, Func.applies, contains_foldl hb]

/-- `Lower.directUse`, with the function's blocks scanned once (`appliedNames`), its frame once. -/
def directUseFast [Core.Target env] (vars : Array (StateVar env)) (write : Bool)
    (fn : Func env α) : Array String :=
  let applied := appliedNames fn
  let kept := externKeeps (Core.Target.policy env) ((framed fn).any (·.tests.isEmpty))
  (vars.filter fun v =>
    (fn.extern && !(write && kept v)) ||
      applied.contains (if write then v.set else v.get)).map (·.name)

/-- `directUseFast`, which scans a function's blocks once, gives the same state variables as
`Lower.directUse`. -/
private theorem directUseFast_eq : @directUseFast = @directUse := by
  funext _ _ _ _ vars write fn
  simp only [directUseFast, directUse, contains_appliedNames]

/-- `Lower.stateUse`, with `directUseFast` for `Lower.directUse`. -/
def stateUseFast [Core.Target env] (m : Module.Raw env α) :
    Except Core.Policy.Global (StateUse env) := do
  let policy := Core.Target.policy env
  let vars ← policy.stateVars.mapM fun g =>
    match TypeArg.check? env #[] g.type with
    | some ⟨.type, type⟩ =>
      pure { name := g.name, type, get := policy.varGetName g, set := policy.varSetName g }
    | _ => throw g
  return { vars, reads := throughCalls m (directUseFast vars false)
           writes := throughCalls m (directUseFast vars true) }

/-- **`stateUseFast` is `Lower.stateUse`**, so that code compiled in a module that imports this one
runs the fast one, while every proof stays about `Lower.stateUse`. -/
@[csimp] theorem stateUse_eq_fast : @Lower.stateUse = @Pivot.stateUseFast := by
  funext _ _ _ _ m
  rw [stateUseFast, directUseFast_eq]
  rfl

end

end Strata.Dyn.Pivot
