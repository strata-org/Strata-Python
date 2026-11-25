/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# The results of a verification run

A front end that verifies a program through Dyn gathers what each stage gave into a `RunResult`:
the refusals of the stages that read the program, the clause checks (each checks that a property's
contract clauses have the form that the property needs), a stage that didn't finish, the obligations
that the verifier reported, the approximations of the lowering, and the rules of an earlier pass that
nothing checked, each with its module. `Outcome.of` (`Decide.lean`) decides the run from it.

An obligation has a verdict, which the verifier's adapter reads from Strata's result.
-/

namespace Strata.Dyn.Verify

public section

@[expose] section

/-- Whether an obligation holds, by its validity query: `unsat` of the obligation's negation under its
path's assumptions. -/
inductive Verdict where
  | proved
  /-- The solver found a model of the obligation's negation, so it can't be verified. -/
  | cannotVerify
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- What an obligation checks. -/
inductive Kind where
  /-- A callee's `requires`, at a call. -/
  | precondition
  /-- An exception that may leave the program. -/
  | escape
  /-- Code that the lowering doesn't model. -/
  | gap
  /-- One of the front end's own checks: a fault of the lowering, e.g. a primitive's domain, or a
  well-formedness check of the verifier. -/
  | fault
  /-- A checked `ensures`. -/
  | postcondition
  deriving DecidableEq, Repr, Inhabited

/-- Where something is in the source: its module, and a byte range in that module's source. -/
structure Site where
  module : String
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One obligation that the verifier checked. -/
structure Obligation where
  /-- The verifier's label. -/
  id : String
  kind : Kind
  verdict : Verdict
  /-- The property it belongs to, e.g. a tag from the clause's message. -/
  property : Option String := none
  /-- The message of the clause it comes from. -/
  clause : Option String := none
  /-- The function whose `requires` it checks, for a precondition. -/
  callee : Option String := none
  site : Option Site := none
  deriving DecidableEq, Repr, Inhabited

/-- A stage's refusal of the program, e.g. a construct that the translator doesn't support. -/
structure Refusal where
  stage : String
  /-- The ID of the rule that refuses, if the stage has rules. -/
  rule : Option String := none
  message : String
  site : Option Site := none
  deriving DecidableEq, Repr, Inhabited

/-- Why a stage didn't finish. -/
inductive Incomplete.Why where
  /-- The stage isn't in this build. -/
  | missing
  /-- The run's time budget ended. -/
  | budget
  /-- The stage failed, with its message. -/
  | failed (message : String)
  /-- A tool of the run's setup gave the stage a wrong input, e.g. a malformed file that the tool
  wrote for this run; with the check's message. -/
  | internal (message : String)
  /-- The stage refused an input that the run's setup pins, not the program, e.g. a model that the
  setup supplies; with the check's message. -/
  | invalidSetup (message : String)
  deriving DecidableEq, Repr, Inhabited

/-- A stage that didn't finish. -/
structure Incomplete where
  stage : String
  why : Incomplete.Why
  /-- The diagnostic text of a tool that the stage runs, when the tool gave one, e.g. the message of
  the tool that refused a model. -/
  detail : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- An instruction that the lowering didn't give all of its behaviours, e.g. a havoc of a call's
result that drops the call's exceptions and effects. -/
structure Approximation where
  description : String
  site : Option Site := none
  deriving DecidableEq, Repr, Inhabited

/-- Where a model module comes from. -/
inductive ModuleOrigin where
  /-- A model module supplied to the run as a file. -/
  | task
  /-- A model module that a tool generated for the program. -/
  | generated
  deriving DecidableEq, Repr, Inhabited

/-- The result of checking that every clause tagged with a property has the property's shape. -/
inductive ShapeCheck.Result where
  | passed
  /-- A clause doesn't have the shape: where its module comes from, and the check's message. -/
  | failed (origin : ModuleOrigin) (message : String)
  deriving DecidableEq, Repr, Inhabited

/-- The clause check of one property, e.g. that every clause tagged with a property that denies some
operations is a `requires` that is false in every state. -/
structure ShapeCheck where
  /-- The property's tag. -/
  tag : String
  result : ShapeCheck.Result
  deriving DecidableEq, Repr, Inhabited

/-- A clause check that failed: the property's tag, where the failing clause's module comes from,
and the check's message. -/
structure ShapeFailure where
  tag : String
  origin : ModuleOrigin
  message : String
  deriving DecidableEq, Repr, Inhabited

/-- A rule of an earlier pass that nothing checked in a module, and that nothing covers: the module,
and the rule's id. -/
structure UncoveredRule where
  module : String
  rule : String
  deriving DecidableEq, Repr, Inhabited

/-- Everything a verification run gave. -/
structure RunResult where
  refusals : Array Refusal := #[]
  /-- The clause checks, one per property whose clauses need a form. An empty array passes: the
  decision doesn't know which properties need a clause check. -/
  shapeChecks : Array ShapeCheck := #[]
  incomplete : Option Incomplete := none
  obligations : Array Obligation := #[]
  approximations : Array Approximation := #[]
  /-- The rules that an earlier pass left unchecked and that nothing covers, each with its module. -/
  uncoveredRules : Array UncoveredRule := #[]
  deriving Repr, Inhabited

end

end -- public section

end Strata.Dyn.Verify
