/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Decide
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# The properties that a proved run claims

A profile names the properties that a run's obligations belong to, and gives each one a shape, which
says what a "proved" needs to claim it. The shapes are defined here; a profile only chooses among
them. Each shape claims its property at every site that could break it, so every claim holds on
every run:
- `escape`: the property of every escape goal. Exactly one property has this shape.
- `deny`: every clause tagged with the property is a `requires` that is false in every state, so a
  proved run reaches no call of a function that carries it. That every operation that may break the
  property carries it is a trusted entry, which the property names.
- `requires`: every clause tagged with the property is a `requires` with one of the property's clause
  forms, and every function with a form carries it. What each form means for the property, and that
  every point that could break the property is a call of a function that carries one, is a trusted
  entry, which the property names. The forms are a text that the front end reads.

A clause's tag is its message's text before the first ":", when that text is a tag of the profile
(`Profile.tagOf?`). A clause of a model module without a tag gets the escape property. The front end
checks the clauses of each `deny` and `requires` property and records the result in the run
(`RunResult.shapeChecks`).

`Profile.problem` refuses a profile that breaks these rules. `Summary.of` decides the run
(`Outcome.of`), and gives claims and trusted entries only for a proved run under a profile that
`Profile.problem` doesn't refuse; a run that `Outcome.of` proves under a profile that it refuses has
no verdict instead, and any other run keeps its decision and its reason. Of each property,
`Property.claimed` then reads only that a clause check of its tag passed and that the profile has the
trusted entry that it rests on (`claimed_backed` in `ClaimsProps.lean`).
-/

namespace Strata.Dyn.Verify

public section

@[expose] section

/-- A verdict as a report prints it. -/
def Verdict.text : Verdict → String
  | .proved => "proved"
  | .cannotVerify => "cannot-verify"
  | .unknown => "unknown"

/-- What a proved run needs to claim a property, besides being proved. -/
inductive Shape where
  /-- The property of every escape goal. -/
  | escape
  /-- Every clause tagged with the property is a `requires` that is false in every state. The
  trusted entry says that every operation that may break the property carries such a clause; the
  check name is the word that a report uses for a check of such a clause, if any. -/
  | deny (trustedEntry : String) (checkName : Option String)
  /-- Every clause tagged with the property is a `requires` with one of the clause forms that the
  text `forms` holds, and every function with a form carries it. The trusted entry says what each form
  means for the property, and that every point that could break it is a call of such a function. -/
  | requires (trustedEntry : String) (forms : String)
  deriving DecidableEq, Repr, Inhabited

/-- The trusted entry that a claim of shape `s` rests on: none for `escape`. -/
def Shape.trustedEntry? : Shape → Option String
  | .escape => none
  | .deny e _ => some e
  | .requires e _ => some e

/-- The runs on which a claim of shape `s` holds, the field `holds` of the claim in a report: every
run, for each of the three shapes. The match names each shape, so a shape added later must say on
which runs its claim holds. -/
def Shape.holds : Shape → String
  | .escape => "every run"
  | .deny .. => "every run"
  | .requires .. => "every run"

/-- A property that a run's obligations may belong to: the tag that its clauses' messages start
with, the id that a report gives it, and its shape. -/
structure Property where
  tag : String
  id : String
  shape : Shape
  deriving DecidableEq, Repr, Inhabited

/-- A trusted assumption, with its stable id: its fixed text, or the stage that lists it, e.g. an
admission pass that lists its trust kinds. -/
inductive TrustedEntry where
  | text (id : String) (text : String)
  | fromStage (id : String) (stage : String)
  deriving DecidableEq, Repr, Inhabited

/-- The id of a trusted entry. -/
def TrustedEntry.id : TrustedEntry → String
  | .text id _ => id
  | .fromStage id _ => id

/-- What a profile says about a model module. -/
structure ModuleEntry where
  module : String
  /-- The property of the module's clauses that have no tag, which `Profile.problem` checks is the
  escape property. -/
  defaultProperty : String
  /-- The name that a report gives each function of the module. -/
  displayNames : List (String × String)
  deriving DecidableEq, Repr, Inhabited

/-- A verification profile: the properties, the model modules, and the trusted entries that every
proved run under the profile rests on. -/
structure Profile where
  properties : List Property
  modules : List ModuleEntry := []
  trusted : List TrustedEntry
  deriving DecidableEq, Repr, Inhabited

/-- The property of `p` with shape `escape`, the first one if there are several. -/
def Profile.escape? (p : Profile) : Option Property :=
  p.properties.find? (·.shape == .escape)

/-- The property of `p` with tag `t`. -/
def Profile.property? (p : Profile) (t : String) : Option Property :=
  p.properties.find? (·.tag == t)

/-- The report id of the property of `p` with tag `t`. -/
def Profile.reportId? (p : Profile) (t : String) : Option String :=
  (p.property? t).map (·.id)

/-- Whether `p` has a trusted entry with id `e`. -/
def Profile.hasTrusted (p : Profile) (e : String) : Bool :=
  p.trusted.any (·.id == e)

/-- The tag of a clause whose message is `msg`: the text before the message's first ":", when that
text is the tag of a property of `p`. A message without ":" has no tag. -/
def Profile.tagOf? (p : Profile) (msg : String) : Option String :=
  match msg.splitOn ":" with
  | pre :: _ :: _ => if p.properties.any (·.tag == pre) then some pre else none
  | _ => none

/-- The property of a clause whose message is `msg`, in a module that is a model module of origin
`o`, or none for the program's own module: for a model module, the clause's tag, or the escape
property when it has none; for the program's own module, no property, so that the program's own text
never names one. The front end's clause checks of the `deny` and `requires` properties read the tag
in the same way, with `tagOf?`, on every clause of every model module, of either origin. -/
def Profile.clauseProperty (p : Profile) (o : Option ModuleOrigin) (msg : String) : Option String :=
  match o with
  | none => none
  | some _ => (p.tagOf? msg).orElse fun _ => p.escape?.map (·.tag)

/-- The first string of `xs` that occurs twice, given the set `seen` of those before them. -/
def firstRepeated (xs : List String) (seen : Std.HashSet String := {}) : Option String :=
  match xs with
  | [] => none
  | x :: rest => if seen.contains x then some x else firstRepeated rest (seen.insert x)

/-- Two distinct strings of `xs` of which the first starts with the second, if any. In sorted order,
a string that starts with another comes right after it or after strings that also start with it, so
comparing neighbours suffices. -/
def prefixPair (xs : List String) : Option (String × String) :=
  go (xs.toArray.qsort (· < ·)).toList
where
  /-- The first neighbours `a`, `b` of a sorted list such that `b` starts with `a`, as `(b, a)`. -/
  go : List String → Option (String × String)
    | a :: b :: rest => if a != b && b.startsWith a then some (b, a) else go (b :: rest)
    | _ => none

/-- Why profile `p` can't be used, if it can't:
- a tag that is empty or holds ":", which no clause's tag can equal;
- a tag or a report id named twice, or a tag that starts with another tag;
- no property of shape `escape`, or two;
- a trusted id named twice;
- a `deny` or `requires` property whose trusted entry names no trusted entry of `p`;
- a `requires` property whose forms are empty;
- a module named twice, or a module whose default property isn't the escape property's tag.

With no module entries, it checks only the properties and the trusted entries. -/
def Profile.problem (p : Profile) : Option String :=
  let tags := p.properties.map (·.tag)
  let escapes := p.properties.filter (·.shape == .escape)
  if let some t := tags.find? (fun t => t.isEmpty || t.contains ':') then
    some s!"the tag '{t}' is empty or holds ':', so no clause can have it"
  else if let some t := firstRepeated tags then some s!"the profile names the tag '{t}' twice"
  else if let some (b, a) := prefixPair tags then some s!"the tag '{b}' starts with the tag '{a}'"
  else if let some i := firstRepeated (p.properties.map (·.id)) then
    some s!"the profile names the report id '{i}' twice"
  else if escapes.isEmpty then some "no property has the shape escape"
  else if escapes.length > 1 then
    some s!"the properties {", ".intercalate (escapes.map (s!"'{·.tag}'"))} all have the shape escape"
  else if let some e := firstRepeated (p.trusted.map (·.id)) then
    some s!"the profile names the trusted entry '{e}' twice"
  else if let some (q, e) := p.properties.findSome? (fun q => q.shape.trustedEntry?.bind fun e =>
      if p.hasTrusted e then none else some (q, e)) then
    some s!"the property '{q.tag}' rests on the trusted entry '{e}', which the profile doesn't have"
  else if let some q := p.properties.find? (fun q => match q.shape with
      | .requires _ forms => forms.all Char.isWhitespace
      | _ => false) then
    some s!"the property '{q.tag}' has the shape requires but no clause forms"
  else if let some m := firstRepeated (p.modules.map (·.module)) then
    some s!"the profile names the module '{m}' twice"
  else if let some m := p.modules.find? (fun m => escapes.all (·.tag != m.defaultProperty)) then
    some s!"the default property '{m.defaultProperty}' of the module '{m.module}' is not the escape property"
  else none

/-- Whether the clause check of the property with tag `t` passed in run `r`. -/
def RunResult.shapePassed (r : RunResult) (t : String) : Bool :=
  r.shapeChecks.any fun c => c.tag == t && c.result == .passed

/-- Whether a proved run `r` claims property `q` of profile `p`: always for `escape`; for `deny` and
`requires`, only when a clause check of `q`'s tag passed in `r` and `p` has the trusted entry that `q`
rests on. -/
def Property.claimed (p : Profile) (r : RunResult) (q : Property) : Bool :=
  match q.shape.trustedEntry? with
  | none => true
  | some e => r.shapePassed q.tag && p.hasTrusted e

/-- The properties of `p` that a proved run `r` claims, in the profile's order. -/
def claimsOf (p : Profile) (r : RunResult) : List Property :=
  p.properties.filter (·.claimed p r)

/-- What a run gives before a front end writes it down: why it got its decision, the properties
that it claims, and the trusted entries that the claims rest on. -/
structure Summary where
  outcome : Outcome
  claims : List Property
  trusted : List TrustedEntry
  deriving Repr, Inhabited

/-- The decision of a summary. -/
def Summary.decision (s : Summary) : Decision :=
  s.outcome.decision

/-- The summary of run `r` under profile `p`, where `own` lists the front end's own trusted entries
for this run. A run that `Outcome.of` doesn't prove keeps its outcome, and claims nothing. A proved
run under a profile that `Profile.problem` refuses has no verdict, at the stage "profile", whatever
the profile's trusted entries; so a profile with two properties of one tag or one report id claims
nothing. Only a proved run under any other profile claims properties and lists trusted entries: every
trusted entry of `p`, then `own`. -/
def Summary.of (p : Profile) (own : List TrustedEntry) (r : RunResult) : Summary :=
  let outcome := Outcome.of r
  if outcome.decision = .proved then
    match p.problem with
    | some why =>
      { outcome := .incomplete { stage := "profile", why := .invalidSetup why }, claims := [], trusted := [] }
    | none => { outcome, claims := claimsOf p r, trusted := p.trusted ++ own }
  else { outcome, claims := [], trusted := [] }

end

end -- public section

end Strata.Dyn.Verify
