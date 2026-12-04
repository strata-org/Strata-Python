/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A region read as an expression

What reading a region as one expression needs: which body of a function is read (`Reading`), where
the reading is defined (`Domain`), what each of its values is and is built from (`Bound`, `Prov`),
and of a binder's body, which the contract semantics reads as one region, that it is pure
(`Region.Pure`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-! ## Contracts

A clause of a contract is a region that returns a `base.Bool`: a body of its own, which sees the
function's parameters and, in an `ensures` clause, takes the function's result.  Core's clause is
one expression over the procedure's inputs and its output, so a clause is read as an expression (the
pivot's fold): each instruction's result stands for its expression over what is bound so far, an
edge binds the target's parameters to the arguments it passes, a return is the value returned, and a
`branch` is the `if`-`then`-`else` of what its arms return.  The clause's blocks form an acyclic
graph (`Func.WF`), so the reading ends.

**Defined, and value.**  A clause is read as two expressions (`Domain`, `Bound`): where it is
*defined*, every read in it succeeding and every operation within its domain, and its *value*.  A
**guarded selector** needs its constructor's tester at its operand, a **read of a sequence** its
index in range (`Definition.guarded`), an assertion its condition, and an applied function its
domain.  A need that the path decides (the fold's `Path.decides`: the tester was tested there and
found true or taken as known, or the datatype has no other constructor) is no part of "defined"; the
decision is syntactic, on the expressions the tests and the operand stand for.  A branch is an
`if`-`then`-`else` of what its arms need, written as a conjunction or a disjunction with the test
where an arm needs nothing or can never hold, and a path that ends in `unreachable` is defined
nowhere.  A clause that is checked, a `requires` or a defined function's `ensures`, is "defined and
value"; a `free ensures`, which is only assumed, is "defined implies value", so that a clause that
is not defined fails where it is checked and assumes nothing where it is assumed.  Where a clause is
defined everywhere it is its value alone.  A `requires` of a function with a body, which Core
assumes at its entry where nothing has checked it, must be exact, and is refused where it is not
defined because the lowering leaves an operand unmodelled and its branches do not decide that: there
it would assume what the source does not say.  (An extern function's `ensures`, assumed after each
call, is free.)

What has no expression is still rejected: a call of a procedure, a havoc, a state operation that
changes the state, and, in a clause, an assumption, except one of what the assertion just before it
states (`Lower.restates`), which holds on the rest of the path.  A `requires` clause reads the
locals of the state, which are their values at the call there; an `ensures` clause reads them at the
exit.

**The state at the call**, in an `ensures` clause.  The lowering inlines the region of a `base.old`
between `core.callState` and `core.atCall`, and on a path between the two a read of a state variable
is Core's `old x`, its value at the call, or the input `x` itself for a variable the procedure does
not take `inout`: so what the region returns, the tests of its branches and what its reads need are
all over the state at the call.  The parameters are inputs, which nothing assigns, and the region
sees no other value of the clause.  A map of the state at the call, whatever Core calls it, has no
entry for an object the call makes: each value of a clause carries what it is built from (`Bound`,
`Prov`), the join of its parts, and a map built from the state at the call is read only at a key
built from parameters, literals and that state, and no map built from it or from a frozen state map
is observed whole (the map rule, `Reach`).

**A `writes` frame** has no Core form here: the threading of the heap states it after each call, at
the references the caller holds, and the procedure keeps every state variable it takes `inout`.  So
only an extern has one, a premise; a function with a body and a frame, empty or not, is refused
(`framedBody`), since nothing would check the body against it.  A `reads` frame, which a caller
learns nothing from, is rejected.

Logical binders, over the integers or the strings, are read the same way, for their domain and
value.  The variable is bound at its own sort and closed under the binder, in its explicit triggers
too, each a pattern of its own, alternatives to the others; nested binders close outer captures at
the right depth.  Body-domain obligations become universally quantified obligations, while the
formula itself keeps its guards.  Triggers are patterns, not executed computations.

The pivot's `clauseStep` gives each clause its label (`Lower/Convert.lean`, "Labels"). -/

/-- Which body of a function is being read: its own, as commands or, for a function with a
definition, as one expression; the region of a loop head's invariant; or a region of its
contract. -/
inductive Reading where
  | body | definition | invariant | requires | ensures
deriving DecidableEq

/-- Where a region read as an expression means something: a condition for each kind of
`Core.AssertKind.all`, the kind of the assertion a command would state where the region
needs it.  A function's definition takes each as a part of its domain; a clause is *defined*
where all of them hold. -/
structure Domain (α : Type) where
  conds : List (Core.AssertKind × Expr)
  /-- The sites of its downcasts, each with its role and its annotation: a definition's, taken as
  known on the rest of their path (`Role.assumes`); a contract region's, guards, each a part of
  the conditions above, as receipts (`Role.receipt`). -/
  sites : Array (Role × α) := #[]
  /-- The shared helpers of its region that it calls, by position: a helper's sites are the
  reading's where a call of it survives (the fold's `readRegion`). -/
  calls : Array Nat := #[]

namespace Domain

/-- Everywhere. -/
def top : Domain α := { conds := Core.AssertKind.all.map (·, boolLit true) }

/-- Where `cond` holds, under `kind`. -/
def need (kind : Core.AssertKind) (cond : Expr) : Domain α :=
  { conds := Core.AssertKind.all.map fun k => (k, if k = kind then cond else boolLit true) }

def zipWith (f : Expr → Expr → Expr) (d₁ d₂ : Domain α) : Domain α :=
  { conds := List.zipWith (fun (k, a) (_, b) => (k, f a b)) d₁.conds d₂.conds
    sites := d₁.sites ++ d₂.sites, calls := d₁.calls ++ d₂.calls }

/-- `d`, and the site `a` of an assumption, its role and its annotation. -/
def withSite (d : Domain α) (a : Role × α) : Domain α :=
  { d with sites := d.sites.push a }

/-- The condition under which all hold. -/
def defined (d : Domain α) : Expr := d.conds.foldl (fun e (_, part) => conj e part) (boolLit true)

/-- Where `d₁` holds and then `d₂`: what follows a condition that never holds needs
nothing more, so the first of them alone names the kind. -/
def and (d₁ d₂ : Domain α) : Domain α :=
  if d₁.conds.any (·.2 == boolLit false) then d₁ else zipWith conj d₁ d₂

/-- `d₁` where `cond` holds, `d₂` where it does not. -/
def ite (cond : Expr) (d₁ d₂ : Domain α) : Domain α := zipWith (choice cond) d₁ d₂

/-- The conditions that do not hold everywhere, by kind. -/
def parts (d : Domain α) : List (Core.AssertKind × Expr) :=
  d.conds.filter (·.2 != boolLit true)

/-- Whether the condition of `kind` holds everywhere. -/
def total (d : Domain α) (kind : Core.AssertKind) : Bool :=
  !d.parts.any (·.1 == kind)

/-- `d` with each condition that `decided` decides, by kind, holding everywhere: what a path
decides of a helper's domain at its call, where the helper's own reading, from no path, could not. -/
def deciding (d : Domain α) (decided : Core.AssertKind → Expr → Bool) : Domain α :=
  { d with conds := d.conds.map fun (k, e) => (k, if decided k e then boolLit true else e) }

end Domain

/-- `d`, then what an instruction that means something only where `cond` holds, under `kind`,
needs: nothing where the path decides it (the fold's `Path.decided`). -/
def Domain.needing (d : Domain α) (decided : Bool) (kind : Core.AssertKind) (cond : Expr) :
    Domain α :=
  if decided then d else d.and (.need kind cond)

/-- What a value of a region read as an expression is built from, as far as reading a map that
lacks objects needs: `atCall`, a read of the state at the call; `fresh`, what that state may
lack, the call's result, a read of the state after the call, or an address made into a
reference; `frozen`, a read of a frozen field's map, which holds at an address not yet handed
out what the object made there will hold, of which nothing is known; `indices`, the quantifiers'
indices, each ranging over every address, those not yet handed out too.  A value is built from what
its operands are, and from what its operation itself reads (the match's `opReads`): the join of
them, so no operation, a map read or a constructor say, loses where a part came from.  Parameters
and literals are of none.  The map rule (`Reach`) is the one rule that reads it. -/
structure Prov where
  atCall : Bool := false
  fresh : Bool := false
  frozen : Bool := false
  indices : List ValId := []
deriving BEq

/-- Each: the join of the lattice. -/
instance : Max Prov :=
  ⟨fun a b => ⟨a.atCall || b.atCall, a.fresh || b.fresh, a.frozen || b.frozen,
    b.indices.foldl (fun l x => if l.contains x then l else x :: l) a.indices⟩⟩

/-- A value of a region read as an expression. -/
structure Bound where
  expr : Expr

/-- `a` where `cond` holds and `b` where it does not. -/
def Bound.ite (cond a b : Bound) : Bound :=
  { expr := if a.expr == b.expr then a.expr else .ite dynLoc cond.expr a.expr b.expr }

/-- The value of a branch on `cond` whose arms return `e₁` and `e₂`: their `if`-`then`-`else`,
or what one arm returns where the other returns none. -/
def Bound.branch (cond : Bound) : Option Bound → Option Bound → Option Bound
  | some a, some b => some (cond.ite a b)
  | a, b => a <|> b

/-- **No instruction of the region `r`, at any depth, is a code literal or writes**: a binder's
body applies no function by its code and changes nothing (`Reason.codeInBinder`). -/
def _root_.Strata.Dyn.Region.Pure (r : Region env α) : Prop :=
  ∀ b ∈ Block.withNestedList r.blocks.toList, ∀ i ∈ b.instrs.toList,
    i.func? = Option.none ∧ i.effect ≠ .writes

end Convert

end

end Strata.Dyn
