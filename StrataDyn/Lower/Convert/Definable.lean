/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Functions with definitions

A call tells a verifier nothing of the callee's result but its contract, and a helper the
lowering writes has none.  So a function of the module that the caller offers as *definable*
reaches Core as a function with a definition, which a verifier can unfold, when it qualifies
(`unfoldable`): its body is then read as one expression, the way a contract's clause is.  The
body is the module's own: a demoted body whose paths join with a value keeps it in a cell,
which a function with a definition does not make, so such a function stays a procedure.  A
call of it is an application.

An expression has no place for a statement, so the assertions of the body are the function's
*domain*, by kind: for each assertion, that its condition holds or the path to it is not
taken (`Domain`, read as a clause's is); a guarded selector's or a called function's, where
the branches on the path do not decide it, likewise.  A path that ends in `unreachable` has
no value, and the definition is what the other paths return; the path is outside the domain,
by the kind of the first assertion of `false` on it, the gap's `unmodelled` on an unmodelled
path, or else by `fault`.  The function is declared without preconditions; each use asserts
each part of its domain under its kind, at the arguments, before it applies the function
(`Definition.applied`): the checks are the conversion's own.

The parts are asserted in the order of the kinds, not in the order the body reaches them, so
where two parts fail at one call the use would report the earlier kind's, and the body's run
the kind of the assertion it reaches first.  So a function whose domain has parts of more than
one kind stays a procedure, which asserts each where the body does, and so does each function
that calls one (the pivot's `definitions`).

`unfoldable_mem` is exported: what `unfoldable` picks is among its functions.  It stays beside
`unfoldable`, the choice it is a fact of.

A function that reads or writes a state variable itself (`Lower.stateless`, by the state use's
own classifier) stays a procedure too, whatever the target declares of its state operations: the
state is a procedure's parameters, and a definition's body and domain are over its formals. -/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- Whether `fn` reaches Core as a function with a definition, given the functions `defined`
that do: it has a body that returns on some path and no contract; no block of it is on a cycle;
every block ends in a jump, a branch or `unreachable`; a code constant is read only as a call's
callee, Core having no value of one; and every instruction is a constant, a call of a function
of `defined`, or applies, without successors or regions, an operation
without effect that neither chooses its result, makes a cell, nor assumes anything but a
downcast or what the assertion just before it checks.  So it allocates nothing, and reads no
state where the target declares its state operations with effects (the pivot's `definitions`
keeps one that does a procedure on any target), makes no choice, has no loop, does not recurse,
calls only such functions, and blocks a run only at a downcast, which the definition takes as
known on the rest of its path (`Place.definition`): trusted, and not checked by a run of the
definition. -/
def unfoldableGiven (defined : Array Name) (fn : Func env α) : Bool :=
  let callee : Std.HashMap ValId Name := fn.blocks.foldl (init := {}) fun acc b =>
    b.instrs.foldl (init := acc) fun acc i =>
      match i with
      | .const _ d (.func f) => acc.insert d.id f
      | _ => acc
  let value (vs : Array ValId) : Bool := vs.any (callee.contains ·)
  let effectFree {isig : InsnSig env} (_ : InsnRef env isig) : Bool := isig.effect == .pure
  -- An assumption blocks a run where it fails, which an expression cannot: only one that
  -- restates the assertion before it, which fails first, or a downcast, a path condition of
  -- the definition, qualifies.
  let assumes (b : Block env α) (k : Nat) (name : Name) : Bool :=
    (Core.Justification.of? name).any fun why => why != .downcast && !Lower.restates b k
  -- The reference check of the blocks' acyclicity, whose compiled form is Kahn's (`acyclicFast`).
  fn.blocks.any (·.term.succs.any (·.label = Label.exit)) && Body.acyclicB fn.blocks.toList &&
    fn.contract.regions.isEmpty && fn.contract.writes.isNone && fn.contract.reads.isNone &&
    fn.blocks.all fun b => b.term.plain?.isSome &&
      !value (b.term.args ++ b.term.succs.flatMap (·.args)) && b.instrs.zipIdx.all fun
      | (.const .., _) => true
      | (.apply _ _ r _ args succs regions, k) =>
        succs.isEmpty && regions.isEmpty &&
          if r.name == (Base.callCode.ref (e := env)).name then
            ((args[0]? >>= (callee[·]?)).map defined.contains).getD false && !value (args.extract 1)
          else !value args && effectFree r && !Lower.chooses r.name && !assumes b k r.name &&
            r.name != (Base.refNew.ref (e := env)).name

/-- The functions of `fns` that reach Core as functions with definitions (`unfoldableGiven`),
each after those it calls. -/
def unfoldable (fns : Array (Func env α)) : Array (Func env α) :=
  Lower.untilStable (·.size) (fun acc => fns.foldl (init := acc) fun acc fn =>
      if acc.any (·.name == fn.name) || !unfoldableGiven (acc.map (·.name)) fn then acc
      else acc.push fn)
    fns.size #[]

omit [Core.Vocab.env ≼ env] in
/-- `unfoldable` picks among its functions: a definition's origin is a function of the module. -/
theorem unfoldable_mem {fns : Array (Func env α)} {fn : Func env α} (h : fn ∈ unfoldable fns) :
    fn ∈ fns := by
  refine Lower.untilStable_inv (P := fun acc => ∀ f ∈ acc, f ∈ fns) _ _ (by simp)
    (fun acc hacc => ?_) _ fn h
  rw [← Array.foldl_toList]
  have hkeep : ∀ (l : List (Func env α)) (acc : Array (Func env α)), (∀ f ∈ l, f ∈ fns) →
      (∀ f ∈ acc, f ∈ fns) → ∀ f ∈ l.foldl (fun acc fn =>
        if acc.any (·.name == fn.name) || !unfoldableGiven (acc.map (·.name)) fn then acc
        else acc.push fn) acc, f ∈ fns := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
      intro acc hl hacc
      refine ih _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) ?_
      dsimp only
      split
      · exact hacc
      · intro f hf
        rcases Array.mem_push.mp hf with hf | rfl
        · exact hacc f hf
        · exact hl _ List.mem_cons_self
  exact hkeep _ _ (fun f hf => Array.mem_toList_iff.mp hf) hacc

end Convert

end

end Strata.Dyn
