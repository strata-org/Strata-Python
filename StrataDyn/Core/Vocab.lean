/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDyn.DSL
public import StrataDyn.Attr
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Core's vocabulary as Dyn instructions

`Vocab` is the fixed part of every Core-shaped environment (`coreEnvOf E` in the design,
`#dyn_core_env` here): Core's operators and commands as Dyn instructions over the base's `Int`,
`Bool`, `String` and `Unit`, under the namespace `core`. No instruction has successors.
Only the logical universal binders, over the integers without a trigger or with one or two, and
over the strings with one, own regions; these are specification expressions, not computational
owners. Once a module's own operations
are gone it is in Core's control form; the datatypes a language needs, and their testers and selectors, are what
`#dyn_core_env` adds on top (`StrataDyn/Core/Env.lean`).

* `forallInt`, `forallIntTrigger` and `forallIntTriggers` retain their integer parameter as a
  logical binder; the last has two alternative triggers, either of which instantiates it.
  `forallStrTrigger` is the one-trigger binder over the strings, such as a dict's keys, and
  `forallStrFree` its free form, as `forallIntFree` is `forallInt`'s.
  Their rules report a gap: a quantified formula does not execute on Dyn's engine.
* The integer operators are total, as Core's: `div` and `mod` are Euclidean (`Int.ediv`,
  `Int.emod`), so the remainder is never negative and a zero divisor gives `0`; Python's
  divisor-sign remainder is a table's fragment over them.
* An assertion has a kind (`AssertKind`: property, fault or unmodelled) and an assumption a
  justification (`Justification`: fact, lowering or specification).  Both are closed, so each
  is an instruction of its own, `assertFault` or `assumeFact` say (`AssertKind.insn`,
  `Justification.insn`), not an operand; an assertion's name is its result's.  An assertion
  faults (`Fault.failure`) and an assumption blocks (`Fault.blocked`) when the condition is
  false; the kind or the justification is in the message.
* A loop invariant is mainline's `base.loopInvariant`, whose region is its condition.  Who
  states it (`Supplier`: the source, the analysis, the lowering or a gap of the lowering) is
  provenance on its annotation (`Supplied`), never syntax: a module read from text states only
  the source's.
* `initial [a]` is a value of any type that no run reads.  A rule cannot make a value of an
  arbitrary type, so its rule is a gap, and a module that applies it does not run on the rules;
  the conversion to Core declares a local without a value.  Demotion does not use it: a default
  must not fault (`Core.placeholders`).
* `chooseInt` and `chooseBool` are the havoc of a primitive, chosen by the run's oracle.
  `choose [a]` is the havoc of any other type: its rule is a gap (`Fault.gap`), since a havoc of a
  non-primitive is for verification and never executes.
* `isOk`, `getOk_value`, `isError` and `getError_err` are the testers and guarded selectors of
  the base's `Except`, named as `#dyn_core_env` names a generated datatype's
  (`Core.Policy.testerName`, `selectorName`), under `core` whatever the target's namespace, so
  that the accessor index finds them the same way (`Core.Accessors.naming`); a selector on the
  other constructor faults.  The base's `Unit` has one constructor and needs
  none.
* A call needs nothing new: `const @f` and `base.callCode` are Dyn's, and the conversion to
  Core recognises the pair.
* Some operations are for a contract or for what the threading of the heap states, and never
  execute, so their rules are gaps.  The lowering inlines the region of a `base.old` into its
  `ensures` clause between `callState` and `atCall(v)`, which wraps the region's result: the
  conversion to Core reads every state variable between the two in the state at the call.  `noLoc`, `objLoc(v)` and `anyLoc` are sets of locations, what
  a fragment gives a frame: none, every field of the objects `v` holds a reference to, and
  all of them, with which the frame names no object.  `allocated(v)` is that every reference
  `v` holds is allocated, which the threading of the heap turns into a function of `v` and
  the counter.  `same(lhs, rhs)` is Core's equality at any type, which a rule cannot ask of a
  type parameter: the threading states a frame with it.  `havocState` is the state after an
  operation of which nothing is known, part of the policy's havoc of one that writes or calls:
  the threading chooses each state variable such an operation may change.
* `kept` and `keptFrozen` are what a body keeps, checked at an exit, as an assertion of kind
  fault: that every object allocated where the function started keeps every field and each
  global its value (a `writes` frame written empty), or only each frozen field and each frozen
  global, and in both that the counter is not below what it was.  The lowering ends each exit of
  such a body with one, and the threading of the heap writes it out over the state variables, as
  it read them where the function started; their rules are gaps.

* `Map k v` is Core's total map, with `mapSelect` and `mapUpdate`; a sequence is the base's
  `Sequence a`, with `seqEmpty`, `seqLength`, `seqSelect`, `seqUpdate`, `seqBuild`, which
  adds one element at the end, and `seqContains`, whose rule is a gap.  `seqSelect` and `seqUpdate` fault on an index outside
  `[0, length)`; the conversion asserts the index in range and emits Core's total forms,
  `Sequence.select!` and `Sequence.update!`.  A constant map is not here: a rule cannot
  ask for the equality of a type parameter, so a map value carries its keys' (`MapVal`), and
  `#dyn_core_env` generates the constant map of each key type a policy uses
  (`StrataDyn/Core/Heap.lean`).

The rules are in `VocabRules`, and `#dyn_coverage Vocab (complete)` holds, so a table for any
extension covers the vocabulary.
-/

namespace Strata.Dyn.Core

/-- Core's operators and commands as Dyn instructions: the fixed part of a Core-shaped
environment. -/
public environment Vocab extends Base where
  namespace core
  open base
  /-- A logical universal integer binder, not computational control. -/
  pure insn forallInt (&body (index : Int) : Bool) : Bool
  /-- Universally assume a partial predicate only where its body is defined. -/
  pure insn forallIntFree (&body (index : Int) : Bool) : Bool
  /-- A universal integer binder with one explicit trigger expression. -/
  pure insn forallIntTrigger [a] (&body (index : Int) : Bool) (&trigger (index : Int) : a) : Bool
  /-- A universal integer binder with two alternative triggers: either instantiates it. -/
  pure insn forallIntTriggers [a b] (&body (index : Int) : Bool) (&trigger (index : Int) : a)
    (&alternative (index : Int) : b) : Bool
  /-- A universal string binder with one explicit trigger expression. -/
  pure insn forallStrTrigger [a] (&body (key : String) : Bool) (&trigger (key : String) : a) : Bool
  /-- Universally assume a partial predicate over the strings only where its body is defined,
  with one explicit trigger expression. -/
  pure insn forallStrFree [a] (&body (key : String) : Bool) (&trigger (key : String) : a) : Bool
  /-- Integer addition, Core's `Int.Add`. -/
  pure insn add (lhs rhs : Int) : Int
  /-- Integer subtraction, Core's `Int.Sub`. -/
  pure insn sub (lhs rhs : Int) : Int
  /-- Integer multiplication, Core's `Int.Mul`. -/
  pure insn mul (lhs rhs : Int) : Int
  /-- Euclidean quotient (`Int.ediv`): `0` when `rhs` is `0`. -/
  pure insn div (lhs rhs : Int) : Int
  /-- Euclidean remainder (`Int.emod`), never negative: `lhs` when `rhs` is `0`. -/
  pure insn mod (lhs rhs : Int) : Int
  /-- Integer negation, Core's `Int.Neg`. -/
  pure insn neg (operand : Int) : Int
  /-- Equality of integers, Core's equality. -/
  pure insn eq (lhs rhs : Int) : Bool
  /-- Disequality of integers, Core's `Bool.Not` of its equality. -/
  pure insn ne (lhs rhs : Int) : Bool
  /-- Integer order, Core's `Int.Lt`. -/
  pure insn lt (lhs rhs : Int) : Bool
  /-- Integer order, Core's `Int.Le`. -/
  pure insn le (lhs rhs : Int) : Bool
  /-- Integer order, Core's `Int.Gt`. -/
  pure insn gt (lhs rhs : Int) : Bool
  /-- Integer order, Core's `Int.Ge`. -/
  pure insn ge (lhs rhs : Int) : Bool
  /-- Boolean negation, Core's `Bool.Not`. -/
  pure insn boolNot (operand : Bool) : Bool
  /-- Boolean conjunction, Core's `Bool.And`, of two evaluated operands. -/
  pure insn boolAnd (lhs rhs : Bool) : Bool
  /-- Boolean disjunction, Core's `Bool.Or`, of two evaluated operands. -/
  pure insn boolOr (lhs rhs : Bool) : Bool
  /-- Boolean implication, Core's `Bool.Implies`, of two evaluated operands. -/
  pure insn boolImplies (lhs rhs : Bool) : Bool
  /-- Equality of booleans, Core's equality. -/
  pure insn boolEq (lhs rhs : Bool) : Bool
  /-- Equality of strings, Core's equality. -/
  pure insn strEq (lhs rhs : String) : Bool
  /-- String concatenation, Core's `Str.Concat`. -/
  pure insn strConcat (lhs rhs : String) : String
  /-- The decimal digits of `value` where it is not negative, else the empty string (Core's
  `Str.FromInt`). -/
  pure insn strFromInt (value : Int) : String
  /-- Fault unless `cond` holds: an assertion of kind property, a finding about the source
  program. -/
  pure insn assertProperty (cond : Bool) : Unit
  /-- Fault unless `cond` holds: an assertion of kind fault, an operation outside its domain,
  which no run of the source program does. -/
  pure insn assertFault (cond : Bool) : Unit
  /-- Fault unless `cond` holds: an assertion of kind unmodelled, code the lowering does not
  cover. -/
  pure insn assertUnmodelled (cond : Bool) : Unit
  /-- Block unless `cond` holds: an assumption justified by a fact the analysis established. -/
  pure insn assumeFact (cond : Bool) : Unit
  /-- Block unless `cond` holds: an assumption the lowering itself justifies. -/
  pure insn assumeLowering (cond : Bool) : Unit
  /-- Block unless `cond` holds: an assumption a specification states, such as a model's
  clause or an entry premise. -/
  pure insn assumeSpecification (cond : Bool) : Unit
  /-- Block unless `cond` holds: a downcast, the class the analysis gave a value where a typed
  module casts it.  Trusted, never checked: a command assumes it, and an expression reads it as
  known on its path, not as what the expression needs. -/
  pure insn assumeDowncast (cond : Bool) : Unit
  /-- An initial value of a type without another: what a cell holds before its first write.
  Its rule is a gap. -/
  pure insn initial [a] : a
  /-- An integer chosen by the run's oracle: the havoc of an integer. -/
  pure insn chooseInt : Int
  /-- A boolean chosen by the run's oracle: the havoc of a boolean. -/
  pure insn chooseBool : Bool
  /-- The havoc of a value of any type.  Its rule is a gap: a havoc of a non-primitive is for
  verification and never executes. -/
  pure insn choose [a] : a
  /-- The havoc of the state: whatever an operation of which nothing is known may change is
  chosen.  Which variables those are is the policy's, and the threading of the heap writes
  them out.  Its rule is a gap. -/
  insn havocState : Unit
  /-- Whether `v` is `base.ok`. -/
  pure insn isOk [e a] (v : Except e a) : Bool
  /-- The field `value` of `v`, which must be `base.ok`: a fault otherwise. -/
  pure insn getOk_value [e a] (v : Except e a) : a
  /-- Whether `v` is `base.error`. -/
  pure insn isError [e a] (v : Except e a) : Bool
  /-- The field `err` of `v`, which must be `base.error`: a fault otherwise. -/
  pure insn getError_err [e a] (v : Except e a) : e
  /-- `v`, read in the state at the call: only in an `ensures` clause, where what `v` is
  computed from is read in that state. -/
  reads insn atCall [a] (v : a) : a
  /-- What follows, up to the next `atCall`, reads the state at the call: only in an `ensures`
  clause. -/
  reads insn callState : Unit
  /-- `lhs = rhs` at any type. -/
  pure insn same [a] (lhs rhs : a) : Bool
  /-- Whether every reference `v` holds is allocated: its address is at least zero and below
  the allocation counter. -/
  reads insn allocated [a] (v : a) : Bool
  /-- No location: the set a frame gets for a value that holds no state. -/
  pure insn noLoc : Loc
  /-- Every field of the objects `v` holds a reference to. -/
  pure insn objLoc [a] (v : a) : Loc
  /-- Every location: a frame that names it states nothing. -/
  pure insn anyLoc : Loc
  /-- `core.Map k v`, a total map from `k` to `v`: Core's `Map`. -/
  type Map (k) (+v)
  /-- `m[key]`. -/
  pure insn mapSelect [k v] (m : Map k v) (key : k) : v
  /-- `m[key := value]`. -/
  pure insn mapUpdate [k v] (m : Map k v) (key : k) (value : v) : Map k v
  /-- The empty sequence. -/
  pure insn seqEmpty [a] : Sequence a
  /-- The number of elements of `s`. -/
  pure insn seqLength [a] (s : Sequence a) : Int
  /-- The element of `s` at `index`, which must be in `[0, length)`: a fault otherwise. -/
  pure insn seqSelect [a] (s : Sequence a) (index : Int) : a
  /-- `s` with `value` at `index`, which must be in `[0, length)`: a fault otherwise. -/
  pure insn seqUpdate [a] (s : Sequence a) (index : Int) (value : a) : Sequence a
  /-- `s` with `value` added at the end. -/
  pure insn seqBuild [a] (s : Sequence a) (value : a) : Sequence a
  /-- Whether `value` is an element of `s`. -/
  pure insn seqContains [a] (s : Sequence a) (value : a) : Bool
  /-- Fault unless every object allocated where the function started keeps every field it had
  then, each global its value and the allocation counter is not below what it was: a body's
  `writes` frame written empty, checked at an exit, an assertion of kind fault.  Its rule is a
  gap. -/
  reads insn kept : Unit
  /-- Fault unless every object allocated where the function started keeps each frozen field it
  had then, each frozen global its value and the allocation counter is not below what it was:
  what a body without a frame keeps, checked at an exit, an assertion of kind fault.  Its rule is
  a gap. -/
  reads insn keptFrozen : Unit
  end core

/-- The logical binders whose regions remain specification structure. -/
public def logicalOwner (name : Name) : Bool :=
  name == Vocab.forallInt.name || name == Vocab.forallIntFree.name ||
    name == Vocab.forallIntTrigger.name || name == Vocab.forallIntTriggers.name ||
    name == Vocab.forallStrTrigger.name || name == Vocab.forallStrFree.name

/-- The free logical binders: each holds where its body is defined. -/
public def freeBinder (name : Name) : Bool :=
  name == Vocab.forallIntFree.name || name == Vocab.forallStrFree.name

/-- The operations whose regions a body keeps to the conversion to Core: the logical binders,
and mainline's loop invariant (`base.loopInvariant`), whose region is its condition.  The
conversion reads each kind as its own, so an invariant is never taken for a binder. -/
public def keepsRegions (name : Name) : Bool :=
  logicalOwner name || name == bn "loopInvariant"

/-- `core.Map k v` at run time: the value at every key not written, and the entries written,
one per key.  It carries the equality of its keys, which a rule cannot ask of a type
parameter. -/
public structure MapVal (K V : Type) where
  eq : K → K → Bool
  default : V
  entries : Array (K × V) := #[]

attribute [dyn_type Vocab.Map] MapVal

/-- What a failed assertion means. -/
public inductive AssertKind where
  /-- A finding about the source program: an `assert` of it, an exception that escapes, an
  obligation of a checking policy, a failed precondition of a library function. -/
  | property
  /-- An operation outside its domain, which no run of the source program does: the recheck of
  a fact, a guarded selector's constructor, a primitive's domain, an `unreachable`. -/
  | fault
  /-- Code the lowering does not cover. -/
  | unmodelled
deriving DecidableEq, Repr

/-- What an assumption rests on. -/
public inductive Justification where
  /-- A fact the analysis established. -/
  | fact
  /-- The lowering itself, such as the representation invariant. -/
  | lowering
  /-- A specification: a library model's assumed clause, an entry premise. -/
  | specification
  /-- A downcast of a typed module: the class the analysis gave a value, trusted. -/
  | downcast
deriving DecidableEq, Repr

/-- Who states a loop invariant (`base.loopInvariant`): the source, a claim to prove; the
analysis, as a fact at the head; the lowering itself, as the threading's heap invariant; or the
lowering's gap, the condition under which it models what follows.  Each is checked where the
loop is entered and at the end of every iteration, under its kind (`Supplier.kind`), and assumed
at the head: a source invariant is a property, and a gap is never a fault nor a property. -/
public inductive Supplier where
  | source
  | fact
  | lowering
  | gap
deriving DecidableEq, Repr

@[expose] public section

def AssertKind.all : List AssertKind := [.property, .fault, .unmodelled]

def Justification.all : List Justification := [.fact, .lowering, .specification, .downcast]

/-- The kind as a word: what a message and Core's label carry. -/
def AssertKind.word : AssertKind → String
  | .property => "property"
  | .fault => "fault"
  | .unmodelled => "unmodelled"

/-- The justification as a word: what a message and Core's label carry. -/
def Justification.word : Justification → String
  | .fact => "fact"
  | .lowering => "lowering"
  | .specification => "specification"
  | .downcast => "downcast"

/-- The assertion of each kind. -/
def AssertKind.insn : AssertKind → Name
  | .property => Vocab.assertProperty.name
  | .fault => Vocab.assertFault.name
  | .unmodelled => Vocab.assertUnmodelled.name

/-- The assumption under each justification. -/
def Justification.insn : Justification → Name
  | .fact => Vocab.assumeFact.name
  | .lowering => Vocab.assumeLowering.name
  | .specification => Vocab.assumeSpecification.name
  | .downcast => Vocab.assumeDowncast.name

/-- The supplier as a word: what the catalog of a program's invariants says of each. -/
def Supplier.word : Supplier → String
  | .source => "source"
  | .fact => "fact"
  | .lowering => "lowering"
  | .gap => "gap"

/-- The kind of the check of an invariant where the loop is entered and at the end of every
iteration. -/
def Supplier.kind : Supplier → AssertKind
  | .source => .property
  | .fact | .lowering => .fault
  | .gap => .unmodelled

def Supplier.all : List Supplier := [.source, .fact, .lowering, .gap]

/-- The kind of the assertion named `insn`, if it is one. -/
def AssertKind.of? (insn : Name) : Option AssertKind := all.find? (·.insn == insn)

/-- The justification of the assumption named `insn`, if it is one. -/
def Justification.of? (insn : Name) : Option Justification := all.find? (·.insn == insn)

end

public section

/-- An annotation `info` of a module, with who states the loop invariant it annotates.  Its
constructor is this module's own: elsewhere an annotation is made as the source's
(`Supplied.source`), and only a module that imports this one whole makes one of another
supplier, by convention the chain's builders of invariants, in a later stage of the chain.  The
conversion takes a supplier other than the source's only with the chain's seal on the whole stage
(`Lower.Sealed`, `Lower.toCoreSupplied`), since an annotation can be copied onto another invariant,
and every other module's invariants as the source's (`Lower.toCore`).  Both are guards by name. -/
structure Supplied (α : Type) where
  private mk ::
  info : α
  supplier : Supplier

/-- `info`, annotating what the source states. -/
def Supplied.source {α : Type} (info : α) : Supplied α := ⟨info, .source⟩

/-- What an annotation prints, its attributes, is its `info`'s. -/
instance {α : Type} [HasAttrs α] : HasAttrs (Supplied α) := ⟨(HasAttrs.attrs ·.info)⟩

end

namespace VocabRules

open Strata.Dyn.Exec

@[expose] public section

variable {ε : Eff} {E : Type}

@[dyn_sem Vocab.forallInt]
def forallInt (_body : Exec.Region ε [Int] Bool) : Sem ε E Bool :=
  semanticGap "core.forallInt: a logical formula does not execute"

@[dyn_sem Vocab.forallIntFree]
def forallIntFree (_body : Exec.Region ε [Int] Bool) : Sem ε E Bool :=
  semanticGap "core.forallIntFree: a logical formula does not execute"

@[dyn_sem Vocab.forallIntTrigger]
def forallIntTrigger {a : Type} (_body : Exec.Region ε [Int] Bool) (_trigger : Exec.Region ε [Int] a) :
    Sem ε E Bool := semanticGap "core.forallIntTrigger: a logical formula does not execute"

@[dyn_sem Vocab.forallIntTriggers]
def forallIntTriggers {a b : Type} (_body : Exec.Region ε [Int] Bool)
    (_trigger : Exec.Region ε [Int] a) (_alternative : Exec.Region ε [Int] b) : Sem ε E Bool :=
  semanticGap "core.forallIntTriggers: a logical formula does not execute"

@[dyn_sem Vocab.forallStrTrigger]
def forallStrTrigger {a : Type} (_body : Exec.Region ε [String] Bool)
    (_trigger : Exec.Region ε [String] a) : Sem ε E Bool :=
  semanticGap "core.forallStrTrigger: a logical formula does not execute"

@[dyn_sem Vocab.forallStrFree]
def forallStrFree {a : Type} (_body : Exec.Region ε [String] Bool)
    (_trigger : Exec.Region ε [String] a) : Sem ε E Bool :=
  semanticGap "core.forallStrFree: a logical formula does not execute"

@[dyn_sem Vocab.add] def add (a b : Int) : Int := a + b
@[dyn_sem Vocab.sub] def sub (a b : Int) : Int := a - b
@[dyn_sem Vocab.mul] def mul (a b : Int) : Int := a * b
@[dyn_sem Vocab.div] def div (a b : Int) : Int := Int.ediv a b
@[dyn_sem Vocab.mod] def mod (a b : Int) : Int := Int.emod a b
@[dyn_sem Vocab.neg] def neg (a : Int) : Int := -a
@[dyn_sem Vocab.eq] def eq (a b : Int) : Bool := a == b
@[dyn_sem Vocab.ne] def ne (a b : Int) : Bool := a != b
@[dyn_sem Vocab.lt] def lt (a b : Int) : Bool := decide (a < b)
@[dyn_sem Vocab.le] def le (a b : Int) : Bool := decide (a ≤ b)
@[dyn_sem Vocab.gt] def gt (a b : Int) : Bool := decide (a > b)
@[dyn_sem Vocab.ge] def ge (a b : Int) : Bool := decide (a ≥ b)
@[dyn_sem Vocab.boolNot] def boolNot (a : Bool) : Bool := !a
@[dyn_sem Vocab.boolAnd] def boolAnd (a b : Bool) : Bool := a && b
@[dyn_sem Vocab.boolOr] def boolOr (a b : Bool) : Bool := a || b
@[dyn_sem Vocab.boolImplies] def boolImplies (a b : Bool) : Bool := !a || b
@[dyn_sem Vocab.boolEq] def boolEq (a b : Bool) : Bool := a == b
@[dyn_sem Vocab.strEq] def strEq (a b : String) : Bool := a == b
@[dyn_sem Vocab.strConcat] def strConcat (a b : String) : String := a ++ b
@[dyn_sem Vocab.strFromInt] def strFromInt (n : Int) : String := if 0 ≤ n then toString n else ""

/-- An assertion of kind `kind`. -/
def assert (kind : AssertKind) (cond : Bool) : Sem ε E Unit :=
  if cond then pure () else semanticFailure s!"core.assert: false condition ({kind.word})"

/-- An assumption justified by `why`. -/
def assume (why : Justification) (cond : Bool) : Sem ε E Unit :=
  Exec.assume cond s!"core.assume: false condition ({why.word})"

@[dyn_sem Vocab.assertProperty] def assertProperty : Bool → Sem ε E Unit := assert .property
@[dyn_sem Vocab.assertFault] def assertFault : Bool → Sem ε E Unit := assert .fault
@[dyn_sem Vocab.assertUnmodelled] def assertUnmodelled : Bool → Sem ε E Unit := assert .unmodelled
@[dyn_sem Vocab.assumeFact] def assumeFact : Bool → Sem ε E Unit := assume .fact
@[dyn_sem Vocab.assumeLowering] def assumeLowering : Bool → Sem ε E Unit := assume .lowering
@[dyn_sem Vocab.assumeSpecification] def assumeSpecification : Bool → Sem ε E Unit :=
  assume .specification
@[dyn_sem Vocab.assumeDowncast] def assumeDowncast : Bool → Sem ε E Unit := assume .downcast
@[dyn_sem Vocab.initial] def initial {a : Type} : Sem ε E a :=
  semanticGap "core.initial: an initial value of this type has no rule"

@[dyn_sem Vocab.chooseInt] def chooseInt : Sem ε E Int := Exec.chooseInt

@[dyn_sem Vocab.chooseBool] def chooseBool : Sem ε E Bool := do
  return (← Exec.choose 1).val == 1

@[dyn_sem Vocab.choose] def choose {A : Type} : Sem ε E A :=
  semanticGap "core.choose: a havoc of a non-primitive does not execute"

@[dyn_sem Vocab.havocState] def havocState : Sem ε E Unit :=
  semanticGap "core.havocState: a havoc of the state does not execute"

@[dyn_sem Vocab.isOk] def isOk {e a : Type} (v : Except e a) : Bool :=
  match v with
  | .ok _ => true
  | .error _ => false

@[dyn_sem Vocab.getOk_value] def getOk_value {e a : Type} (v : Except e a) : Sem ε E a :=
  match v with
  | .ok x => pure x
  | .error _ => semanticFailure "core.getOk_value: expected base.ok"

@[dyn_sem Vocab.isError] def isError {e a : Type} (v : Except e a) : Bool :=
  match v with
  | .ok _ => false
  | .error _ => true

@[dyn_sem Vocab.getError_err] def getError_err {e a : Type} (v : Except e a) : Sem ε E e :=
  match v with
  | .ok _ => semanticFailure "core.getError_err: expected base.error"
  | .error x => pure x

/-- The gap of an operation only a contract applies. -/
def contractOnly {α : Type} (name : String) : Sem ε E α :=
  semanticGap s!"core.{name}: a contract's operation does not execute"

@[dyn_sem Vocab.mapSelect] def mapSelect {K V : Type} (m : MapVal K V) (key : K) : V :=
  ((m.entries.find? (m.eq ·.1 key)).map (·.2)).getD m.default

@[dyn_sem Vocab.mapUpdate] def mapUpdate {K V : Type} (m : MapVal K V) (key : K) (value : V) :
    MapVal K V :=
  { m with entries := (m.entries.filter (!m.eq ·.1 key)).push (key, value) }

@[dyn_sem Vocab.seqEmpty] def seqEmpty {A : Type} : Array A := #[]

@[dyn_sem Vocab.seqLength] def seqLength {A : Type} (s : Array A) : Int := s.size

@[dyn_sem Vocab.seqSelect] def seqSelect {A : Type} (s : Array A) (index : Int) : Sem ε E A :=
  if h : 0 ≤ index ∧ index.toNat < s.size then pure s[index.toNat]
  else semanticFailure s!"core.seqSelect: index {index} out of range"

@[dyn_sem Vocab.seqUpdate] def seqUpdate {A : Type} (s : Array A) (index : Int) (value : A) :
    Sem ε E (Array A) :=
  if 0 ≤ index ∧ index.toNat < s.size then pure (s.set! index.toNat value)
  else semanticFailure s!"core.seqUpdate: index {index} out of range"

@[dyn_sem Vocab.seqBuild] def seqBuild {A : Type} (s : Array A) (value : A) : Array A :=
  s.push value

/-- A gap: like `same`, it needs the equality of a type parameter, which a rule cannot ask. -/
@[dyn_sem Vocab.seqContains] def seqContains {A : Type} (_s : Array A) (_value : A) :
    Sem ε E Bool :=
  semanticGap "core.seqContains: equality at a type parameter has no rule"

@[dyn_sem Vocab.atCall] def atCall {a : Type} (_v : a) : Sem ε E a := contractOnly "atCall"
@[dyn_sem Vocab.callState] def callState : Sem ε E Unit := contractOnly "callState"
@[dyn_sem Vocab.same] def same {a : Type} (_lhs _rhs : a) : Sem ε E Bool := contractOnly "same"
@[dyn_sem Vocab.allocated] def allocated {a : Type} (_v : a) : Sem ε E Bool :=
  contractOnly "allocated"
@[dyn_sem Vocab.noLoc] def noLoc : Sem ε E NoLoc := contractOnly "noLoc"
@[dyn_sem Vocab.objLoc] def objLoc {a : Type} (_v : a) : Sem ε E NoLoc := contractOnly "objLoc"
@[dyn_sem Vocab.anyLoc] def anyLoc : Sem ε E NoLoc := contractOnly "anyLoc"

/-- The gap of a check of what a body keeps, which compares the state with the one the function
started in, which a rule does not see: the threading of the heap writes it out. -/
def keptGap (name : String) : Sem ε E Unit :=
  semanticGap s!"core.{name}: what a body keeps is checked where the threading of the heap \
    writes it"

@[dyn_sem Vocab.kept] def kept : Sem ε E Unit := keptGap "kept"
@[dyn_sem Vocab.keptFrozen] def keptFrozen : Sem ε E Unit := keptGap "keptFrozen"

end
end VocabRules

#dyn_coverage Vocab (complete)

end Strata.Dyn.Core
