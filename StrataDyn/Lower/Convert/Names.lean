/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Stage
public import StrataDyn.Lower.Initializer
public import StrataDyn.Lower.Shape
public import StrataDyn.Lower.Facts
public import StrataDyn.Lower.State
public import StrataDyn.Uses
public import StrataDyn.LoopsFast
public import StrataDyn.Demote
public import StrataDyn.Core.Vocab
public import StrataDyn.Core.Policy
public import StrataDyn.Core.Accessors
public import StrataDyn.Core.Types
public import StrataDyn.Core.Admit.Refusal
public import StrataDyn.RefToReg
public import StrataDyn.NameProps
public import Strata.Languages.Core.Program
public import Strata.Languages.Core.ProgramType
public import Strata.Languages.Core.AbstractionMarkers
public import Std.Data.HashMap
import StrataDyn.Env.WF
import Std.Data.HashSet

set_option autoImplicit false

/-!
# What the conversion's output names

The names the conversion gives a Dyn module's parts in Core (`valueName`, `procedureName`,
`stateVarLocal`, …), why it refuses a module (`Reason`), the table of what the program states
(`Statement`), the public label maps of the source site, with a clause's message written on one
line (`messageText`), and the converted module (`Converted`).  That the names do not collide is
proved in `NamesProps.lean`.
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

/-! ## Naming -/

/-- The Core identifier of the Dyn value named `n`: `Name.escaped`, injective. -/
def valueName (n : Name) : String := n.escaped

/-- The Dyn block named `n` as a site of its function: `Name.escaped`, injective. -/
def labelName (n : Name) : String := n.escaped

/-- The Core procedure of the Dyn function named `n`: `Name.escaped`, injective. -/
def procedureName (n : Name) : String := n.escaped

/-- The output parameter of every procedure.  An escaped name is empty or starts with `.` or
`#`, so no value is named so; `out` itself is a keyword of Core's syntax. -/
def outputName : String := "result"

/-- The site of the `unreachable` that ends the block named `n`.  No `valueName` starts with
`^`, so it is no instruction's site. -/
def terminatorSite (n : Name) : String := "^" ++ labelName n

/-- What starts the site of every clause of the contract's `kind`, `requires` or `ensures`:
`@requires.`.  No `valueName` and no `terminatorSite` starts with `@`. -/
def clausePrefix (kind : String) : String := s!"@{kind}."

/-- The site of the clause at position `i` of the contract's `kind`: `@requires.0`, so it is no
instruction's or block's site. -/
def clauseSite (kind : String) (i : Nat) : String := clausePrefix kind ++ toString i

/-- The label of an assertion of kind `kind` at `site`: the kind's word, then the site. -/
def assertLabel (kind : Core.AssertKind) (site : String) : String := kind.word ++ site

/-- The label of an assumption justified by `why` at `site`: the justification's word, then
the site. -/
def assumeLabel (why : Core.Justification) (site : String) : String := why.word ++ site

/-- What a command of a converted program does: assert its condition under a kind, assume it
under a justification, or mark the call of a model (`marks`): an assumption of `true` right after
a call of a procedure without a body, Strata's marker of a front end's model of unseen code
(`Core.externalAssumePrefix`, Strata's), so that a counterexample through the model's contract is not
reported as a run of the program.  It follows the call, so the call's precondition is checked
before it; and it trusts nothing. -/
inductive CmdRole where
  | asserts (kind : Core.AssertKind)
  | assumes (why : Core.Justification)
  | marks
deriving BEq, Repr

/-- What a statement of a converted program does: what a command does (`command`, written as its
role: `asserts`, `assumes`, `marks`), or the receipt of a downcast a contract region guards,
justified by `why` (`receipt`): metadata, no command of its own, since the region asserts its
guard as part of the condition of the statement it is within, so nothing trusts it; the row keeps
the guard's site for what its class does not establish (a dictionary's keys, an integer's
number), which a consumer of the table checks.  A guarded fact, which the condition checks
wholly, leaves none. -/
inductive Role where
  | command (r : CmdRole)
  | receipt (why : Core.Justification)
deriving BEq, Repr

@[match_pattern] abbrev Role.asserts (kind : Core.AssertKind) : Role := .command (.asserts kind)
@[match_pattern] abbrev Role.assumes (why : Core.Justification) : Role := .command (.assumes why)
@[match_pattern] abbrev Role.marks : Role := .command .marks

/-- Whether a label writes the character `c` of a clause's message escaped (`messageText`): the
escape `%`; `|` and `\`, which a printed label, an SMT-LIB quoted symbol, cannot hold; the
ASCII control characters, line breaks among them, which would split a label over lines; and `∀`
and `∃`, which Strata's reader does not read back inside a printed label. -/
def escapedInLabel (c : Char) : Bool :=
  c == '%' || c == '|' || c == '\\' || c.toNat < 0x20 || c.toNat == 0x7f || c == '∀' || c == '∃'

/-- The lower-case hexadecimal digit of `n`, below 16. -/
def hexDigit : Nat → Char
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ => 'f'

/-- The character `c` escaped: `%` and the two hexadecimal digits of a code below `0x80`, else `%u`
and the four of a code below `0x10000`, as every character a label escapes has; `u` is no
hexadecimal digit, so the two forms read apart. -/
def percentChars (c : Char) : List Char :=
  if c.toNat < 0x80 then ['%', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else ['%', 'u', hexDigit (c.toNat / 4096), hexDigit (c.toNat / 256 % 16),
    hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)]

/-- The characters of a site or a name as a label or a catalog writes them (`siteText`): each
that `escapedInLabel` names escaped. -/
def siteChars : List Char → List Char
  | [] => []
  | c :: cs => (if escapedInLabel c then percentChars c else [c]) ++ siteChars cs

/-- **A site or a name as a label or a catalog writes it**: on one line and injective, the
identity on one of printable characters without `%`, `∀` and `∃`. -/
def siteText (s : String) : String := String.ofList (siteChars s.toList)

/-- **The label of the statement `l` of the procedure of the function `f`, unique across the
program**: the procedure's name as a site writes it (`siteText`), `!`, then `l`.  No escaped name has a bare `!` (`Name.isMark`),
so the first one ends the procedure's name (`escapedChars_append_bang`). -/
def inProcedure (f : Name) (l : String) : String := siteText (procedureName f) ++ "!" ++ l

/-- The Core label of the block named `b` of the function `f`: its procedure's name first
(`inProcedure`), so no two procedures share one, nor the checks Core's loop cut names after it. -/
def blockLabel (f b : Name) : String := inProcedure f (labelName b)

/-- A statement's label `l` within its procedure (`inProcedure`), if it has one: what follows the
first `!` that the escape `'` does not precede. -/
def withinProcedure (l : String) : Option String := go l.toList
where
  go : List Char → Option String
  | [] => none
  | '\'' :: _ :: rest => go rest
  | '!' :: rest => some (String.ofList rest)
  | _ :: rest => go rest

/-- The label `l` of a block or a statement of the procedure named `p` in Core as a reader within
`p` reads it: without `p`'s own prefix (`inProcedure`), or as it is, another procedure's or a label
no conversion wrote. -/
def labelWithin (p l : String) : String :=
  ((l.dropPrefix? (siteText p ++ "!")).map (·.toString)).getD l

/-- The label of the command of `r` at `site` in the procedure of `f` (`inProcedure` of
`assertLabel` or `assumeLabel`); a marker's starts with Strata's prefix, which no other label
has, since each starts with an escaped name. -/
def CmdRole.label (f : Name) : CmdRole → String → String
  | .asserts kind => fun site => inProcedure f (siteText (assertLabel kind site))
  | .assumes why => fun site => inProcedure f (siteText (assumeLabel why site))
  | .marks => fun site => _root_.Core.externalAssumePrefix ++ inProcedure f (siteText site)

/-- Where a statement is, which says where the program asserts it and where it assumes it.

* `command`: a command of a procedure's body, which does what its role says where it stands.
* `precondition`: a `requires` clause, asserted at each call of its procedure in the program
  and assumed at its entry: a premise of every invocation from outside the program, whether
  or not the program calls the procedure too.
* `postcondition`: an `ensures` clause, asserted at the exit of its procedure's body and
  assumed after each call, so nothing checks it for a procedure without a body; a free one
  (`Role.assumes`) is asserted nowhere.  A checked one is also a `command` at each exit
  (`exitLabel`).
* `definition`: the definition of a function with one, which holds wherever the function is
  applied.  No statement is placed there, but a path condition is within it: a downcast its
  body takes as known.
* `invariant`: an invariant of a loop head, stated by `supplier` (`Converted.invariants`),
  asserted where the loop is entered and at the end of each iteration and assumed at the head
  by a verifier that cuts the loop; the same item is also a `command`, the head block's leading
  assertion.
* `pathCondition within`: an assumption on an expression's path, within the statement `within`
  (a `command` for the quantifier a command assigns), no command of its own.  In a function's
  definition, a downcast taken as known on the rest of its path (`Role.assumes`): trusted
  wherever that expression is, and attached only to the expressions that read what it guards.
  In a clause, a quantifier's body of a contract or an invariant, a guarded downcast, which the
  statement asserts: its receipt (`Role.receipt`), trusted nowhere. -/
inductive Place where
  | command | precondition | postcondition | definition
  | invariant (supplier : Core.Supplier)
  | pathCondition (within : Place)
deriving BEq, Repr

/-- The place, in words. -/
def Place.word : Place → String
  | .command => "command"
  | .precondition => "precondition"
  | .postcondition => "postcondition"
  | .definition => "definition"
  | .invariant supplier => s!"invariant of the {supplier.word}"
  | .pathCondition within => s!"path condition within the {within.word}"

/-- A statement of a converted program: the procedure or the function with a definition it is
in, its label, what it does, where it is, and the annotation of the instruction, terminator or
clause it came from.  A path condition's label is the label
of the statement it is within, or the name of the local a command assigns the quantifier to.
And what each procedure without a body is assumed to leave as it was, the state variables it
does not take `inout` (`Lower.stateUse`), is its signature's, not a statement.  So what a
program trusts is each statement that assumes, each precondition (of an invocation from
outside; a consumer that knows which procedures are entries may count only theirs), each
postcondition of a procedure without a body, each path condition of a definition, and the
signatures of the procedures without a body. -/
structure Statement (α : Type) where
  procedure : String
  label : String
  role : Role
  place : Place
  origin : α
  /-- Of a check, the gaps its proof may depend on, each by the label of its own check, an
  assertion of kind unmodelled: its own procedure's and those of the procedures it calls, and,
  for a call's precondition, those of the caller's paths to the call.  A gap stops every path of
  Core's that reaches it, where the source's run goes on, so a check whose proof depends on a gap
  whose own check fails may hold in Core and fail in the source.  A check of a callee's body is
  proved for every input its `requires` allows, so a gap on a caller's path to the call does not
  weaken it.  Recorded where the chain meets the conversion (`Pipeline.toCore`), by procedure,
  not by path, over the calls of the source, of the module converted and of the code a pass
  removed (`Lower.Stage.removed`); no verdict here reads it. -/
  gapsBefore : Array String := #[]

/-- The sites `sites`, each an assumption or a guard's receipt with its annotation, as the path
conditions of the statement `label` of `procedure` they are within, `within`. -/
def pathRows {α : Type} (procedure label : String) (within : Place)
    (sites : Array (Role × α)) : Array (Statement α) :=
  sites.map fun (role, origin) => { procedure, label, role, place := .pathCondition within, origin }

/-! ## Refusals -/

/-- Why the conversion refuses a module. -/
inductive Reason where
  /-- A region of the function's contract is not in Core's control form, its `writes` frame
  names a cell or is not in the one form the conversion reads (`Lower.framed`), or it has a
  `reads` frame (`ContractsPlain`, `Lower.FramesRead`). -/
  | contractShape
  /-- A function with a body has a `writes` frame, a claim about the body that nothing checks
  (`Func.FramedExtern`). -/
  | framedBody
  /-- The type adapter rejects the environment (`CoreTypes.checkEnv`). -/
  | adapter (error : CoreTypes.Error)
  /-- The environment, with its target's policy, is not admitted (`Core.Ref.admit`). -/
  | target (refusal : Core.Ref.Refusal)
  /-- The type of the policy's state variable `name` is not a type of the environment. -/
  | stateVarType (name : String)
  /-- The module has ghosts. -/
  | ghosts
  /-- The functions `functions` call each other in a cycle, each the next and the last the
  first, and the stage does not declare that the module's functions count the depth of their
  calls (`Lower.Stage.countingDepth`): a Core procedure recurses without a limit, where the
  source's runs may stop at one. -/
  | callCycle (functions : List Name)
  /-- The search for a cycle of calls finds none, but its order of the functions fails the check
  that each comes once and after every function it calls (`Body.isReverseTopological`), so that
  there is none is not shown, and the stage does not declare that the module's functions count
  the depth of their calls. -/
  | callOrder
  /-- A `float` literal. -/
  | floatLiteral
  /-- A string literal with a code point Core's strings, SMT-LIB strings, cannot hold (one at or
  above U+30000). -/
  | stringLiteral
  /-- The code constant of the function `f`, used other than as a callee. -/
  | codeAsValue (f : Name)
  /-- A region of the function's contract, a clause's or a frame's, or of a loop invariant of its
  body, at any depth, takes the code constant of the function `f`: neither applies a function by
  its code. -/
  | codeInContract (f : Name)
  /-- A binder's body, at any depth, takes the code constant of the function `f`, which no call
  in it reads (`Reason.callInBinder`): a binder's body applies no function by its code
  (`Region.Pure`). -/
  | codeInBinder (f : Name)
  /-- The cell `v`, used other than by `base.refGet` and `base.refSet`. -/
  | cellAsValue (v : Name)
  /-- A local of this Core type, declared ahead, for which the policy gives no initial value. -/
  | noDefault (type : Lambda.LMonoTy)
  /-- The operation `op`, which has no Core form. -/
  | noCoreForm (op : Name)
  /-- The operation `op` reads the state at the call outside an `ensures` clause. -/
  | atCallOutsideEnsures (op : Name)
  /-- A cell operation inside a reading of the state at the call (`core.callState` … `core.atCall`),
  where Dyn reads the cells as they were at the call and the emitted read is of the current local. -/
  | cellAtCall (name : Name)
  /-- The operation `op`, a map read, reads a map built from the state at the call at `key`,
  built from what that state may lack: an object the call makes (`Prov`). -/
  | atCallReadsFresh (op key : Name)
  /-- The operation `op` observes the map `map` whole, which is built from the state at the call
  or from a frozen state map: it says what the map holds at objects not yet made (`Prov`). -/
  | wholeMap (op map : Name)
  /-- Paths of an `ensures` clause reach the block in different states, at the call or after
  it, or the state at the call closes there that is not open, or a binder's region returns in
  another state than it was entered in. -/
  | atCallUneven (block : Label)
  /-- The region of the loop invariant `invariant` needs a condition of kind `kind`, not a
  fault's, to be defined: an obligation an invariant cannot carry, whose check would become a
  premise of the invariant's (an unmodelled part of a source invariant's, say). -/
  | invariantNeeds (invariant : Name) (kind : Core.AssertKind)
  /-- The block has a loop invariant but is the entry or no loop's head. -/
  | headNotLoop (block : Label)
  /-- A cycle of the function's blocks has more than one entry: the edge into `entry` closes it,
  and `entry` does not dominate the block the edge leaves, so no loop head dominates the cycle,
  and Core's verifier, which cuts each loop at its head, cannot cut it. -/
  | irreducible (entry : Label)
  /-- A free binder in what is checked as defined and value, a loop invariant or a clause that is
  not free: it would hold where its body is not defined. -/
  | freeInChecked
  /-- A branch arm leaves the function. -/
  | armLeaves
  /-- A region read as an expression, a clause's or a quantifier's, has a cycle, ends a block
  otherwise than by a jump, a branch or `unreachable`, has an instruction with successors or
  with regions other than a logical binder's, or, a trigger, returns no value. -/
  | regionShape
  /-- A region read as an expression applies the operation `op`, which has no expression. -/
  | notExpression (op : Name)
  /-- The `requires` clause at this position of a function with a body, which Core assumes where
  nothing checks it, needs what the lowering models in a way its branches do not decide. -/
  | requiresUnmodelled (index : Nat)
  /-- The `requires` clause at this position of a function without a body, which each caller
  asserts at its call, needs what the lowering models in a way its branches do not decide: the
  clause's check is the gap's, so no check of kind unmodelled records it for the checks after the
  call. -/
  | callRequiresUnmodelled (index : Nat)
  /-- The checked `ensures` clause at this position, which each caller assumes after its call,
  needs what the lowering models in a way its branches do not decide: the clause's own check is
  the gap's, so no check of kind unmodelled records it for the checks after the call. -/
  | ensuresUnmodelled (index : Nat)
  /-- A free binder, wherever it stands, whose body needs what the lowering models in a way it does
  not decide: it would hold where the lowering does not model it, as a `requires` clause would be
  assumed there (`requiresUnmodelled`).  Its fault parts are where it holds. -/
  | freeUnmodelled
  /-- The value `v` of the function, which Core would hold, has a type that holds a handle, a cell
  or a code pointer (`holdsHandleIn`): Core has no value of one.  A code constant, which only a
  call reads, and a cell, a local of its contents, are not held (`heldValue?`). -/
  | handleValue (v : Name)
  /-- A parameter or the result of the function, or a state variable it takes, has a type that
  holds a handle (`holdsHandleIn`). -/
  | handleSignature
  /-- The value `v` of the function, which Core would hold, has a type that holds a map keyed by
  what may hold a float (`holdsFloatKeyIn`): Dyn compares its keys by `==` and Core by identity. -/
  | floatKeyValue (v : Name)
  /-- A parameter or the result of the function, or a state variable it takes, has a type that
  holds a map keyed by what may hold a float (`holdsFloatKeyIn`). -/
  | floatKeySignature
  /-- A binder's body applies a function: the contract semantics reads the body as a region,
  which makes no call, while Core's quantifier would apply the function's definition. -/
  | callInBinder
  /-- Core's type checker rejects the program. -/
  | coreRejects (message : String)
  /-- What a module at the boundary, checked against its environment, is meant never to have: an
  operand count no signature allows, a value without a name, a ghost in a body, an edge into the
  entry block or with arguments, a contract region with a cycle, a terminator or a region of
  another shape than the boundary admits.  A quantifier's region in a body is the boundary's only
  by its top level, so its shape is a reason of its own (`regionShape`).  A code constant in the
  body of a binder in a trigger, though, reaches it. -/
  | internal (what : String)
deriving BEq

/-- `r` as a sentence. -/
def Reason.text : Reason → String
  | .contractShape => "a region of the contract is not in Core's control form, its `writes` \
      frame names a cell or is not one the conversion reads, or it has a `reads` frame"
  | .framedBody => "a function with a body has a `writes` frame, which nothing checks"
  | .adapter e => s!"the adapter rejects the environment: {repr e}"
  | .target r => s!"the target is not admitted: {r.text}"
  | .stateVarType name => s!"the type of the state variable {name} is not a type of the environment"
  | .ghosts => "ghosts are not converted"
  | .callCycle fs =>
    let chain := " → ".intercalate ((fs ++ fs.take 1).map fun f => s!"@{f.escaped}")
    s!"the calls {chain} form a cycle, and the stage does not declare that the module's \
      functions count the depth of their calls"
  | .callOrder => "the search for a cycle of calls found none, but its order of the functions \
      fails the check that each comes once and after every function it calls, and the stage does \
      not declare that the module's functions count the depth of their calls"
  | .floatLiteral => "a float literal has no Core form"
  | .stringLiteral => "a string literal has a code point a Core string cannot hold"
  | .codeAsValue f => s!"the code pointer @{f.escaped} is used as a value"
  | .codeInContract f => s!"a region of the contract or of a loop invariant takes the code pointer \
      @{f.escaped}, which neither calls nor holds one"
  | .codeInBinder f => s!"a binder's body takes the code pointer @{f.escaped}, which neither \
      calls nor holds one"
  | .cellAsValue v => s!"the cell %{v.escaped} is used as a value"
  | .noDefault t => s!"no default value for a local of type {Std.format t}"
  | .noCoreForm op => s!"{op.escaped} has no Core form"
  | .atCallOutsideEnsures op =>
    s!"{op.escaped} reads the state at the call, which only an `ensures` clause has"
  | .cellAtCall name =>
    s!"{name.escaped} is a cell operation inside a reading of the state at the call, whose cells the conversion does not keep"
  | .atCallReadsFresh op key =>
    s!"{op.escaped} reads a map of the state at the call at %{key.escaped}, which may name an \
      object that state does not have"
  | .wholeMap op map =>
    s!"{op.escaped} observes %{map.escaped} whole, a map of the state at the call or a frozen \
      one, at objects not yet made"
  | .atCallUneven block =>
    s!"^{block.name.escaped} is reached in different states, at the call or after it, or closes \
      the state at the call where it is not open"
  | .invariantNeeds invariant kind =>
    s!"the loop invariant {invariant.escaped} needs a condition of kind {kind.word} to be defined"
  | .headNotLoop block => s!"^{block.name.escaped} has a loop invariant but is not the head of a loop"
  | .irreducible entry => s!"a cycle through ^{entry.name.escaped} has more than one entry, so no \
      loop head dominates it and Core's verifier cannot cut it"
  | .freeInChecked => "a free quantifier in a loop invariant or a checked clause, which it would make hold where it is not defined"
  | .armLeaves => "a branch arm leaves the function"
  | .regionShape => "a region read as an expression has a cycle, a terminator other than a \
      jump, a branch or unreachable, an instruction with successors or a region not a binder's, \
      or no value"
  | .notExpression op => s!"{op.escaped} is not an expression, so a contract cannot apply it"
  | .requiresUnmodelled i => s!"the requires clause {i} is assumed where nothing checks it, and \
      its branches do not decide what the lowering models"
  | .ensuresUnmodelled i => s!"the ensures clause {i} is assumed after each call, and its \
      branches do not decide what the lowering models"
  | .callRequiresUnmodelled i => s!"the requires clause {i} is asserted at each call, and its \
      branches do not decide what the lowering models"
  | .freeUnmodelled => "a free quantifier whose body needs what the lowering models, which it \
      would make hold where the lowering does not model it"
  | .handleValue v => s!"%{v.escaped} has a type that holds a cell or a code pointer, which has no Core value"
  | .handleSignature => "a parameter, the result or a state variable of the function has a type that holds a cell or a code pointer"
  | .floatKeyValue v => s!"%{v.escaped} has a type that holds a map keyed by a type that holds a \
      Float64, whose keys Dyn compares by ==, which no NaN satisfies, and Core by identity"
  | .floatKeySignature => "a parameter, the result or a state variable of the function has a type \
      that holds a map keyed by a type that holds a Float64, whose keys Dyn compares by == and \
      Core by identity"
  | .callInBinder => "a quantifier's body calls a function, which a binder's region cannot"
  | .coreRejects message => s!"the program does not type check: {message}"
  | .internal what => s!"internal: {what}"

instance : ToString Reason := ⟨Reason.text⟩

/-- A refusal of the conversion, where it arises. -/
abbrev Error := Lower.Located Reason

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-! ## The state

Convert knows no state but the policy's **state variables** (`Lower.StateUse`,
`StrataDyn/Lower/State.lean`): each is a Core local named `stateVarLocal`, an input of the
procedure of a function that reads it and `inout` for one that writes it, passed on at each
call as the callee takes it; a read of it is the local and a write an assignment.  A run
initialises them in its entry wrapper (`StrataDyn/Lower/Exec.lean`).  What the variables
stand for, the fields of a heap, is not Convert's business. -/

/-- A state variable's local: its Core identifier, its type, and its initial value. -/
structure StateParam where
  ident : String
  type : LMonoTy
  initial : Core.Expression.Expr
deriving Inhabited

/-- An invariant of a loop head of a converted procedure, for a consumer that attributes a
verifier's checks of it, which do not carry its name: the procedure, the head's label and the
invariant's position among the head's invariants; the label an assertion of it carries, the
kind of who states it (`Core.Supplier.kind`) and its instruction's site (`assertLabel`); who
states it; and the metadata of its instruction.  An attribution, never a premise of the
program. -/
structure Invariant where
  procedure : String
  head : String
  index : Nat
  label : String
  supplier : Core.Supplier
  origin : Imperative.MetaData Core.Expression

/-- What starts the Core identifier of every state variable, and of no other local. -/
def stateVarPrefix : String := "$dyn.state."

/-- The Core identifier of the state variable named `name`. -/
def stateVarLocal (name : String) : String := stateVarPrefix ++ name

/-! ## Labels, as maps of the source site

Every label of an assertion the conversion emits is one of these, a function of the site it is
of and nothing else (the module header's "Labels"); the converter builds no other.  A map gives
the label an assertion of a kind *would* carry at a site; which assertions there are is the
statements table's to say (`Converted.statements`, its `command` rows).  Labels are unique across
the program: each starts with its procedure's name (`inProcedure`), and a procedure's own sites
have distinct labels: an instruction's and a terminator's sites are its result's name or its
block's, a clause's its position, an exit's its clause's and its block's, and each kind has at
most one assertion at a site.  A `requires` label, which a call raises in its caller's run, is
its procedure's, one per clause in the program, shared by every call of it. -/

/-- The site of a statement of the instruction of `fn` that defines `res`: the result's name. -/
def resultSite (fn : Func env α) (res : ValId) : Option String := fn.names[res.id]?.map valueName

/-- The label of the statement of the role `r` of the instruction of `fn` that defines `res`. -/
def resultLabel (fn : Func env α) (res : ValId) (r : CmdRole) : Option String :=
  (resultSite fn res).map (r.label fn.name)

/-- The label of the statement of the role `r` of the terminator of the block named `b` of the
function `f`. -/
def terminatorLabel (f b : Name) (r : CmdRole) : String := r.label f (terminatorSite b)

/-- **The label an assertion of kind `kind` at the point `p` of `fn` would carry**, at any point of
the function's blocks: at an instruction, what its operation asserts, its guard, the part of that
kind of a definition's domain it applies or of a quantifier's it is, or, at a loop head, the item
of that kind of the invariant there; at the terminator, an `unreachable`'s.  A candidate: most
points assert nothing, which the statements table says. -/
def pointLabel (fn : Func env α) (p : Point) (kind : Core.AssertKind) : Option String := do
  let b ← fn.blocks.find? (·.label == p.label)
  if h : p.count < b.instrs.size then resultLabel fn b.instrs[p.count].result.id (.asserts kind)
  else if p.count == b.instrs.size then some (terminatorLabel fn.name b.label.name (.asserts kind))
  else none

/-- The characters of a clause's message as its label writes them (`messageText`): each that
`escapedInLabel` names escaped, and a last space too, which an inventory line would lose. -/
def messageChars : List Char → List Char
  | [] => []
  | c :: cs =>
    (if escapedInLabel c || (c == ' ' && cs.isEmpty) then percentChars c else [c]) ++
      messageChars cs

/-- **A clause's message as its label writes it**: on one line and injective
(`messageText_inj`), the identity on a message of printable characters without `%`, `∀` and `∃`
that does not end in a space. -/
def messageText (message : String) : String := String.ofList (messageChars message.toList)

/-- A clause's message, after its site in its label: nothing without one, `:` for an empty one,
which an inventory line keeps, else `: ` and its text. -/
def messageSuffix : Option String → String
  | none => ""
  | some "" => ":"
  | some m => ": " ++ messageText m

/-- **The label of the `requires` clause at position `k` of `fn`**, the label a call of `fn` raises
in its caller's run: the word of who establishes it (`property` for an extern, `fault`, its
premise, for a function with a body), the procedure between two `$`, which no escaped name has
bare (`Name.isMark`), the clause's site, then its message, in the procedure of `fn`. -/
def requiresLabel (fn : Func env α) (k : Nat) : Option String := do
  let clause ← fn.contract.requires[k]?
  return inProcedure fn.name <| siteText (assertLabel (if fn.extern then .property else .fault)
      ("$" ++ procedureName fn.name ++ "$" ++ clauseSite "requires" k)) ++ messageSuffix clause.message

/-- The label of the `ensures` clause at position `k` of `fn`, in its procedure's specification:
`property`, or `specification` for a free one, its site, then its message, in the procedure of
`fn`. -/
def ensuresLabel (fn : Func env α) (k : Nat) : Option String := do
  let clause ← fn.contract.ensures[k]?
  let word := if clause.free then assumeLabel .specification else assertLabel .property
  return inProcedure fn.name (siteText (word (clauseSite "ensures" k)) ++ messageSuffix clause.message)

/-- **The label of the assertion of the checked `ensures` clause at position `k` of `fn` at the exit
of its block `exit`**: `property`, the clause's site and the exit's (`terminatorSite`), then the
clause's message, in the procedure of `fn`. -/
def exitLabel (fn : Func env α) (k : Nat) (exit : Label) : Option String := do
  let clause ← fn.contract.ensures[k]?
  guard !clause.free
  return inProcedure fn.name
    (siteText (assertLabel .property (clauseSite "ensures" k ++ terminatorSite exit.name)) ++
      messageSuffix clause.message)

end Convert

/-- A converted module: the Core program, annotated by Core's type checker, and what it states,
with where each statement came from. -/
structure Converted (α : Type) where
  program : Core.Program
  /-- Every assertion and assumption of the program, each with the annotation of what it came
  from: its commands, its clauses, its loop heads' invariants, the downcasts its definitions take
  as known, and the receipt of each downcast a contract region guards (`Convert.Statement`). -/
  statements : Array (Convert.Statement α)
  /-- The state variables, parameters of the procedures that use them, which a run
  initialises. -/
  state : Array Convert.StateParam
  /-- Whether an approximating fragment went into the module: then it is for verification only,
  and must never feed execution. -/
  approximate : Bool
  /-- The invariants of the procedures' loop heads, in order of procedure, head and position. -/
  invariants : Array Convert.Invariant := #[]
  /-- The locals each procedure declares ahead of its entry block without a value, by procedure,
  each with its placeholder, if its type has one: the initializer's value, before type checking.
  Each is assigned before it is read, so any value will do; a run needs one that draws no choice
  and that Core's interpreter can make (`Exec.declaredAhead`). -/
  ahead : Array (String × String × Option Core.Expression.Expr) := #[]

/-- The catalog of `c`'s invariants as text, a line each, tab-separated: procedure, head,
position, label and supplier, the procedure and the head as a site writes them (`siteText`). -/
def Converted.catalogText {α : Type} (c : Converted α) : String :=
  String.join (c.invariants.toList.map fun i =>
    s!"{Convert.siteText i.procedure}\t{Convert.siteText i.head}\t{i.index}\t{i.label}\t{i.supplier.word}\n")

/-- `c` with the origin `f` gives of each statement's. -/
def Converted.mapOrigin {α β : Type} (f : α → β) (c : Converted α) : Converted β :=
  { c with statements := c.statements.map fun st => { st with origin := f st.origin } }

end

end Strata.Dyn
