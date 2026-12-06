/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem
public import StrataDyn.IR

set_option autoImplicit false

/-!
# Outcomes and obligations

How a run of an activation ends (`End`), where (`Site`), and what can fail (`Obl`).

* **Completed**, with a value and a state.  A raise is a value of the result type, so a
  completion is never blamed.
* **Failed**, at a site, with a cause, and with the chain of call sites through which the failure
  came up from callees read by body, outermost first (empty when the failure is the activation's
  own).  The causes: a rule's own failure (a false assertion, a reached `unreachable`, an
  operation outside its domain, a bad cell or call), a strict binder with an undefined index, a
  `requires` clause that does not hold (at the call, so the caller is blamed), a checked `ensures`
  clause or the `writes` frame of a defined function that does not hold (at an exit).  A false
  assertion is a rule's failure at its site: the site's operation tells it from another.
* **Unsupported**, at a site, with the chain: the interpretation declines (a gap, or a logical
  service with no answer), or the configuration is ill-typed (a value of the wrong tag, a missing
  value, an operation without a rule).  Never evidence of safety.
* **Blocked**, at a site: an assumption is false.  Not a behaviour; nothing is owed for it.

An obligation is a check (a site that can stop a run failed or unsupported) or a head invariant
(a loop invariant's instruction, which fails at a visit by its own condition).
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

/-- Where something happens: a function, the regions a rule is running in it, outermost first,
each by its instruction's point and its slot, and a point of the innermost body. -/
structure Site where
  fn : Name
  path : List (Point × Nat)
  point : Point
  deriving DecidableEq

/-- Why a run failed. -/
inductive Cause where
  /-- A rule's own failure. -/
  | fault (f : Fault)
  /-- A strict binder with an index at which its body is undefined. -/
  | domain
  /-- `requires` clause `k`, at the call. -/
  | requires (k : Nat)
  /-- Checked `ensures` clause `k`, at an exit. -/
  | ensures (k : Nat)
  /-- The `writes` frame of a defined function, at an exit. -/
  | frame
  deriving DecidableEq

/-- Why a run is unsupported: the interpretation declines, or the configuration is ill-typed. -/
inductive Why where
  | declined
  | illTyped
  deriving DecidableEq

/-- How a run ends, with results of type `R` and states `S`. -/
inductive End (R S : Type) where
  | done (v : R) (s : S)
  | failed (via : List Site) (p : Site) (c : Cause)
  | unsupported (via : List Site) (p : Site) (why : Why)
  | blocked (p : Site)

namespace End

variable {R R' S : Type}

/-- The same end, with `f` of a completion's value. -/
def map (f : R → R') : End R S → End R' S
  | .done v s => .done (f v) s
  | .failed via p c => .failed via p c
  | .unsupported via p w => .unsupported via p w
  | .blocked p => .blocked p

/-- How a rule's fault at `p` ends a run, by polarity: a failure, a bad cell or a bad call as
failed, a false assumption as blocked, a gap as unsupported.  No rule should stop with the
machine's own faults; one that does is declined too. -/
def ofFault (p : Site) : Fault → End R S
  | .failure m => .failed [] p (.fault (.failure m))
  | .badCell l => .failed [] p (.fault (.badCell l))
  | .badCall f => .failed [] p (.fault (.badCall f))
  | .blocked _ => .blocked p
  | .gap _ | .outOfFuel | .missingRules _ | .invalid _ | .noFunction _ =>
    .unsupported [] p .declined

/-- A callee's end that is not a completion, as its caller's at the call site `cs`: a failure or
an unsupported end one call site longer, a block as it is. -/
def lift (cs : Site) : End R S → Option (End R' S)
  | .done .. => none
  | .failed via p c => some (.failed (cs :: via) p c)
  | .unsupported via p w => some (.unsupported (cs :: via) p w)
  | .blocked p => some (.blocked p)

end End

/-- An obligation: a check at a site, or the head invariant whose instruction is at a site. -/
inductive Obl where
  | check (p : Site)
  | head (p : Site)
  deriving DecidableEq

/-- An obligation of a procedure activation, reached through the chain `via` of calls of
transparent functions, outermost first. -/
structure Anchored where
  via : List Site
  leaf : Obl
  deriving DecidableEq

end

end Strata.Dyn.ContractSem
