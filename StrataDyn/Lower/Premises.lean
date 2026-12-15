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
(`Premise.root`).  An extern the lowering generates, which stands for what a comprehension's
iterations do, has no such root: each law of it is a premise of the lowering's own, owed
(`Premise.generated?`).  The kinds are listed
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
a summary of a built-in, or an extern the lowering generates. -/
structure ByExtern where
  sdkModel : String
  summary : String
  generated : String
deriving BEq, Repr

/-- `b` in words. -/
def ByExtern.text (b : ByExtern) : String :=
  s!"for an SDK model, {b.sdkModel}; for a summary of a built-in, {b.summary}; for an extern the \
    lowering generates, {b.generated}"

/-- What a law of an extern the lowering generates rests on: nothing upstream (`generated?`). -/
private def generatedRoot : String :=
  "nothing upstream: the law is a premise of the lowering's own, of comprehensions, owed"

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
  generated := generatedRoot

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
        make"
      generated := generatedRoot }

/-- What a call of a function without a body keeps by its frame. -/
def frame : Premise where
  justification := .specification
  kind := "frame"
  states := "after a call of a function without a body, every object allocated before it keeps \
    each field its declared frame leaves alone, and so does each global where the frame's tests \
    hold"
  discharge := .upstream (ByExtern.text
    { sdkModel := "the SDK model's declared frame is true of the SDK"
      summary := "the built-in summary's contract is true of the built-in"
      generated := generatedRoot })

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
  states := "after a call of a function with a body, the counter did not go down"
  discharge := .owed "a proof that the threading keeps the counter monotone across a call of a \
    function with a body"

/-- What a call of a function with a body and a `writes` frame written empty keeps, which each
of the callee's exits asserts (`core.kept`, `Lower.policyFrames`): the callee's own clause,
assumed at the caller and asserted at its exits, as a checked `ensures` clause is. -/
def kept : Premise where
  justification := .specification
  kind := "kept"
  states := "after a call of a function with a body whose writes frame is written empty, every \
    object allocated before it keeps every field, and each global that is not frozen is kept, \
    as each exit of the callee asserts"
  discharge := .owed "a proof that a checked clause assumed at a call, such as a checked ensures \
    clause of a function with a body, is justified by the callee's exit assertions"

/-- What a call of a function with a body and no frame, which may raise the counter and whose
exits check the frozen fields (`core.keptFrozen`), keeps of them. -/
def keptFrozen : Premise where
  justification := .lowering
  kind := "keptFrozen"
  states := "after a call of a function with a body and no frame that may raise the counter and \
    whose exits check the frozen fields, every object allocated before it keeps each frozen field"
  discharge := .owed "a proof that what a body's exits assert of the frozen fields, checked in its \
    own procedure, holds of the state after each call of it"

/-- The premises the threading of the heap states. -/
def threading : List Premise := [start, reply, frozen, frame, havoc, call, kept, keptFrozen]

/-- A law of a comprehension's lowering, of the kind `kind`, stating `states`, owed `proof`: what
a language's encoding of comprehensions assumes of the list or dict it chooses, a dead end of its
representative step, or what a call of the extern it generates for the iterations leaves. -/
def comprehension (kind states proof : String) : Premise where
  justification := .lowering
  kind := kind
  states := states
  discharge := .owed proof

/-- What discharges a law of the general encoding of comprehensions. -/
private def generalImage : String :=
  "a proof that the list or dict the general encoding chooses for a comprehension, and its \
    representative step, are the Core image of every run of the comprehension"

/-- What discharges a law of the summary of a comprehension, whose element is checked at one
arbitrary index of the source. -/
private def summaryImage : String :=
  "a proof that the Core image of every run of a summarised comprehension is a run of the \
    summary: of one that raises, the summary's whose index is that of the first element that \
    raises; of one that does not, the summary's whose list is as long as the source and holds at \
    each index the element's normal value at the source's element there"

/-- What discharges a law of the extern a comprehension's lowering generates for the iterations
of comprehensions whose terms make objects or call. -/
private def iterationsImage : String :=
  "a proof that what the iterations of a comprehension whose terms make do to the state, each \
    term calling only functions of the empty frame and changing no object it did not make, is \
    what is stated after the call of the extern standing for them"

/-- What a call of the extern standing for the iterations keeps by its frame (`frame`'s law). -/
def compFrame : Premise :=
  comprehension "comp_frame"
    "after a call of the extern the lowering generates for a comprehension's iterations, every \
      object allocated before it keeps each field its declared frame leaves alone, and so does \
      each global where the frame's tests hold"
    iterationsImage

/-- What a call of the extern standing for the iterations leaves of the counter and its result
(`reply`'s law). -/
def compReply : Premise :=
  comprehension "comp_reply"
    "after a call of the extern the lowering generates for a comprehension's iterations, the \
      counter did not go down and each reference the result holds is allocated under it"
    iterationsImage

/-- What a call of the extern standing for the iterations keeps of a frozen field (`frozen`'s
law). -/
def compFrozen : Premise :=
  comprehension "comp_frozen"
    "after a call of the extern the lowering generates for a comprehension's iterations, every \
      object allocated before it keeps each frozen field"
    iterationsImage

/-- The state variables a call of the extern standing for the iterations keeps. -/
def compKeeps : Premise :=
  comprehension "comp_keeps"
    "a call of the extern the lowering generates for a comprehension's iterations keeps each \
      state variable its signature does not take `inout`"
    iterationsImage

/-- The laws of a comprehension's lowering: of the general encoding, its fresh list no longer
than its source, each of its elements an iteration's at a witness index, each entry of its fresh
dict an iteration's at a witness, and the dead end after its representative step, which stands
for the step covering every iteration; of the summary, its fresh list as long as its source and
its elements pointwise; and of the extern it generates for the iterations, what a call of it
leaves.  `comp_elements` is the kind of both encodings' element laws, so it states each, and what
discharges each.  The extern's laws name no assumption: the program names those after
threading's premise of the same law, and the census cites these at their rows (`generated?`). -/
def comprehensions : List Premise := [
  comprehension "comp_size"
    "in the general encoding, a comprehension's fresh list is no longer than its source"
    generalImage,
  comprehension "comp_length" "a summarised comprehension's fresh list is as long as its source"
    summaryImage,
  comprehension "comp_elements"
    "each element of a comprehension's fresh list is an iteration's value: summarised, pointwise, \
      the element's normal value at the source's element of the same index; in the general \
      encoding, the iteration's at a witness index of the source, which need not be the \
      element's own and may be another element's too, so weaker than pointwise: it states \
      neither the order of the kept elements nor how often each is kept"
    s!"summarised, {summaryImage}; in the general encoding, {generalImage}",
  comprehension "comp_entries"
    "each key a dict comprehension's fresh dict holds, with the value it holds there, is one the \
      iteration stores at a witness of every `for` clause; not that each key it stores is held"
    generalImage,
  comprehension "comp_dead"
    "in the general encoding, no run goes on after a comprehension's representative step"
    generalImage,
  compFrame, compReply, compFrozen, compKeeps]

/-- Every premise, each kind once. -/
def all : List Premise := threading ++ comprehensions

/-- The premise of the law `p` states of every extern, for the extern the lowering generates for
a comprehension's iterations, where `p` is one of those laws: of threading's frame, reply or
frozen fields, the comprehension's own. -/
def generated? (p : Premise) : Option Premise :=
  [(frame, compFrame), (reply, compReply), (frozen, compFrozen)].lookup p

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
