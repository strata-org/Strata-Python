/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# The premises a lowered program assumes

The chain to Core assumes some statements that nothing in the program checks: what the threading
of the heap states at an entry, after a call and after a havoc of the state.  A verdict on the
program rests on each, so each has a **kind**, and the kind says what makes the statement true
of the Core image of a real run: a lemma about the chain, proved or owed, or what the end-to-end
statement assumes of the world.  What a call of an extern leaves rests on what any reply of an
extern may do, which holds of every extern, and a frozen field on the policy; where that comes
from, by the kind of extern, is the specialiser's to establish, and noted on the premise
(`Premise.root`).  The kinds are listed
here once (`Premise.all`); the threading of the heap names each assumption it states after its
kind, and the check of a converted program (`Lower.Audit.checkPremises`) refuses an assumption on
the lowering's word that names no kind and is no gap.

A gap's assumption (`Lower.modelledOnly`, `Lower.unmodelled`) is no premise: it follows its own
check, the assertion of kind `unmodelled` of the same condition, and a check after it records
the gap (`Convert.Statement.gapsBefore`).  A fact's, a downcast's and a model's clauses are the
analysis's and the specification's, not the chain's.
-/

namespace Strata.Dyn.Lower

public section

/-- What makes a premise true of the Core image of a real run: a lemma that proves it, by name;
a proof not yet made, by what it proves; or what the end-to-end statement assumes of the world,
in words. -/
inductive Discharge where
  | proved (lemma : Lean.Name)
  | owed (proof : String)
  | upstream (assumed : String)
deriving BEq, Repr

/-- `d` in words. -/
def Discharge.text : Discharge → String
  | .proved l => s!"proved: {l}"
  | .owed p => s!"owed: {p}"
  | .upstream a => s!"upstream: {a}"

/-- What a statement about every extern rests on, by the kind of the extern: a model of an SDK,
or a summary of a built-in. -/
structure ByExtern where
  sdkModel : String
  summary : String
deriving BEq, Repr

/-- `b` in words. -/
def ByExtern.text (b : ByExtern) : String :=
  s!"for an SDK model, {b.sdkModel}; for a summary of a built-in, {b.summary}"

/-- A kind of statement the chain assumes and nothing in the program checks: what it is
justified by, the word its assumptions are named after (the last part of their names, after what
they speak of), what they state, what discharges them, and, where the discharge rests on a law of
every extern, where that law comes from by the kind of extern. -/
structure Premise where
  justification : Core.Justification
  kind : String
  states : String
  discharge : Discharge
  root : Option ByExtern := none
deriving BEq, Repr

namespace Premise

/-- An entry's start, the threading's invariant of what it is given. -/
def start : Premise where
  justification := .lowering
  kind := "start"
  states := "at an entry, the counter is not negative and each reference a parameter holds is \
    allocated under it"
  discharge := .owed "a proof that the Core image of a typed start, and of every frame a call \
    builds, satisfies the threading's invariant"

/-- What any reply of an extern may do, in words. -/
private def replyLaw : String :=
  "a reply changes only the object store, keeps every older object and returns fresh plain data, \
    and an error reply is an exception"

/-- What discharges what a call of a function without a body leaves, whatever the function. -/
private def replyImage : Discharge :=
  .owed s!"a proof that the Core image of any reply such that {replyLaw} has the counter grown \
    and the result's objects allocated"

/-- Where it comes from that every reply of an extern is such a reply (`replyLaw`). -/
private def replyRoot : ByExtern where
  sdkModel := "the SDK's replies are such replies, and the model's contract and declared frame \
    are true of the SDK"
  summary := "the built-in summary's contract is true of the built-in"

/-- What a call of a function without a body leaves of the counter and its result. -/
def reply : Premise where
  justification := .specification
  kind := "reply"
  states := "after a call of a function without a body, the counter did not go down and each \
    reference the result holds is allocated under it"
  discharge := replyImage
  root := some replyRoot

/-- What a call of a function without a body keeps of a frozen field, by the policy's choice:
the reply law says nothing of fields. -/
def frozen : Premise where
  justification := .specification
  kind := "frozen"
  states := "after a call of a function without a body, every object allocated before it keeps \
    each frozen field"
  discharge := .owed "the choice of whoever writes the policy to freeze only fields that no \
    extern writes at an object that the extern did not make"
  root := some
    { sdkModel := "the policy freezes no field that the SDK writes at an object it did not make"
      summary := "the policy freezes no field that the built-in writes at an object it did not \
        make" }

/-- What a call of a function without a body keeps by its frame. -/
def frame : Premise where
  justification := .specification
  kind := "frame"
  states := "after a call of a function without a body, every object allocated before it keeps \
    each field its declared frame leaves alone, and so does each global where the frame's tests \
    hold"
  discharge := .upstream (ByExtern.text
    { sdkModel := "the SDK model's declared frame is true of the SDK"
      summary := "the built-in summary's contract is true of the built-in" })

/-- What a havoc of the state, the policy's own summary of an operation, keeps. -/
def havoc : Premise where
  justification := .lowering
  kind := "havoc"
  states := "after `core.havocState`, the counter did not go down and every object allocated \
    before keeps each frozen field"
  discharge := .owed "a proof that the counter never decreases along a typed run's image, and \
    that no step of it writes a frozen field of an object allocated before"

/-- What a call of a function with a body leaves of the counter. -/
def call : Premise where
  justification := .lowering
  kind := "call"
  states := "after a call of a function with a body that may raise the counter, the counter did \
    not go down"
  discharge := .owed "a proof that the threading keeps the counter monotone across a call of a \
    function with a body"

/-- The premises the threading of the heap states. -/
def threading : List Premise := [start, reply, frozen, frame, havoc, call]

/-- Every premise, each kind once. -/
def all : List Premise := threading

/-- The premise of the justification `j` and the kind `kind`, if one is. -/
def find? (j : Core.Justification) (kind : String) : Option Premise :=
  all.find? fun p => p.justification == j && p.kind == kind

/-- The name of an assumption of `p` that speaks of `subject`, a state variable or what it
states of one: the subject, then the kind. -/
def name (p : Premise) (subject : Name) : Name := .str subject p.kind

/-- `p` on one line: its justification and kind, what it states, its discharge, and its root. -/
def text (p : Premise) : String :=
  s!"{p.justification.word}.{p.kind}: {p.states}; {p.discharge.text}" ++
    ((p.root.map fun r => s!"; root: {r.text}").getD "")

end Premise

end

end Strata.Dyn.Lower
