/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF
import Std.Data.HashMap.Lemmas
-- For the names of the vocabulary's references (`Tables.classify_eq_classifyName`).
import all StrataDyn.Base
import all StrataDyn.Core.Vocab
import all StrataDyn.Env

set_option autoImplicit false

/-!
# An operation's Core form

An instruction's operation read once from its name into one form (`Op`, by `Tables.classify`),
with what it takes at its site in its index (`Sig`, `Sig.Args`), and its Core form at what the
site gives it (`Op.emit`): a total, pure function.  How an instruction defines its result
(`Definition`).  The tables of a target (`targetTables`), and
which operations Core types by their operands (`typedByOperands`) or Core evaluates where their
Dyn rule is a gap (`unexecutable`).

`Tables.classify` reads an operation's name, then its operand count
(`Tables.classify_eq_classifyName`).  The tables hold what it makes of each instruction name of
the environment, built once with them (`nameIndex`, the field `Tables.index`), and compiled
code classifies by one lookup there (`Tables.classify_eq_classifyIndexed`, a `@[csimp]`
equation); the kernel and the proofs read the chain of tests itself.
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-! ## How an operation defines its result -/

/-- A condition under which a read means something: `holds`.  For a guarded selector it is the
tester of its constructor at its operand, and `others` are the testers of the datatype's other
constructors there: the guard holds where each of them is false.  For a read of a sequence it
is that the index is in range, and there is no other way to see that it holds. -/
structure Guard where
  holds : Expr
  others : Option (List Expr) := none

/-- How an instruction defines its result. -/
inductive Definition where
  /-- The result is this expression. -/
  | value (e : Expr)
  /-- The instruction is a statement, which does what `role` says of `cond`; its result, a
  `base.Unit`, is a formality. -/
  | stated (role : CmdRole) (cond : Expr)
  /-- The result is the expression `e`, which means something only where `guard` holds.  A
  command asserts it, a fault, its instruction's one assertion of that kind (`pointLabel`); a region
  read as an expression needs it where its branches do not decide it (`Ctx.decides`, `Domain`). -/
  | guarded (guard : Guard) (e : Expr)
  /-- The result is chosen: a havoc. -/
  | chosen
  /-- The instruction is a command and its result, a `base.Unit`, is a formality. -/
  | unit
  /-- The instruction is the command `cmd`, a write of a state variable or of a cell, and its
  result, a `base.Unit`, is a formality. -/
  | effect (cmd : Cmd)
  /-- The command `cmd` initialises the result's own local, a cell's making: the result has no
  Core value but that local. -/
  | init (cmd : Cmd)
  /-- The command writes the result as its `out` argument; the local must exist before it.  The
  call of a model is `marked` (`Role.marks`). -/
  | written (cmd : Cmd) (marked : Bool := false)
  /-- The result is the application `e` of a function with a definition, which means something
  only where each part of `domain`, the function's domain by kind at the arguments, holds.  A
  command asserts each part under its kind; a function's own definition takes each into its
  domain. -/
  | applied (domain : List (Core.AssertKind × Expr)) (e : Expr)
  /-- No Core form: a literal, inlined at its uses, or a code constant, called. -/
  | none

/-- **The expressions a definition reads.** -/
def Definition.exprs : Definition → List Expr
  | .value e => [e]
  | .stated _ c => [c]
  | .guarded g e => g.holds :: (g.others.getD []) ++ [e]
  | .applied domain e => domain.map (·.2) ++ [e]
  | .effect cmd | .init cmd | .written cmd _ => Core.Statement.cmdExprs cmd
  | .chosen | .unit | .none => []

/-- A function that is a Core function with a definition: its formals and their sorts, its
result's sort, and its domain, by kind, each part a condition on the formals. -/
structure Defined where
  formals : List Core.CoreIdent
  domain : List (Core.AssertKind × Expr)
  ins : List LMonoTy
  ret : LMonoTy

/-! ## Where a value lives in Core -/

/-- A literal Core writes at each of its uses: Dyn's constants but a `float`, a code pointer, a
ghost's cell and a string with a code point an SMT-LIB string cannot hold, which Core has no value
of. -/
inductive Lit where
  | unit
  | bool (b : Bool)
  | int (i : Int)
  | str (s : SmtStr)

/-- The literal of the constant `k`, or why Core has none. -/
def Lit.of : Const → Except Reason Lit
  | .unit => pure .unit
  | .bool b => pure (.bool b)
  | .int i => pure (.int i)
  | .str s => match SmtStr.ofString? s with
    | some v => pure (.str v)
    | none => throw .stringLiteral
  | .float _ => throw .floatLiteral
  | .func f => throw (.codeAsValue f)
  | .ghost g => throw (.internal s!"the ghost {g.escaped} has no Core form")

/-- A literal's Core expression, the unit's constructor at `Unit`'s Core type. -/
def Lit.expr : Lit → Expr
  | .unit => applySorted (CoreTypes.constructorName (Base.Unit.unit.ref (e := env)).name) []
      (coreType (Base.Unit : TypeExpr env)) []
  | .bool b => boolLit b
  | .int i => intLit i
  | .str s => .strConst dynLoc s

/-! ## The operation form -/

/-- The vocabulary's operations that are Core's operators applied to their operands, by the
number of their operands. -/
inductive Prim : Nat → Type where
  | mapSelect : Prim 2
  | mapUpdate : Prim 3
  | seqEmpty : Prim 0
  | seqLength : Prim 1
  | seqBuild : Prim 2
  | seqContains : Prim 2
  | add : Prim 2
  | sub : Prim 2
  | mul : Prim 2
  | div : Prim 2
  | mod : Prim 2
  | neg : Prim 1
  | eq : Prim 2
  | ne : Prim 2
  | lt : Prim 2
  | le : Prim 2
  | gt : Prim 2
  | ge : Prim 2
  | boolNot : Prim 1
  | boolAnd : Prim 2
  | boolOr : Prim 2
  | boolImplies : Prim 2
  | boolEq : Prim 2
  | same : Prim 2
  | strEq : Prim 2
  | strConcat : Prim 2
  | strFromInt : Prim 1

/-- The vocabulary's instruction an operator is. -/
def Prim.name {n : Nat} : Prim n → Name
  | .mapSelect => Core.Vocab.mapSelect.name
  | .mapUpdate => Core.Vocab.mapUpdate.name
  | .seqEmpty => Core.Vocab.seqEmpty.name
  | .seqLength => Core.Vocab.seqLength.name
  | .seqBuild => Core.Vocab.seqBuild.name
  | .seqContains => Core.Vocab.seqContains.name
  | .add => Core.Vocab.add.name
  | .sub => Core.Vocab.sub.name
  | .mul => Core.Vocab.mul.name
  | .div => Core.Vocab.div.name
  | .mod => Core.Vocab.mod.name
  | .neg => Core.Vocab.neg.name
  | .eq => Core.Vocab.eq.name
  | .ne => Core.Vocab.ne.name
  | .lt => Core.Vocab.lt.name
  | .le => Core.Vocab.le.name
  | .gt => Core.Vocab.gt.name
  | .ge => Core.Vocab.ge.name
  | .boolNot => Core.Vocab.boolNot.name
  | .boolAnd => Core.Vocab.boolAnd.name
  | .boolOr => Core.Vocab.boolOr.name
  | .boolImplies => Core.Vocab.boolImplies.name
  | .boolEq => Core.Vocab.boolEq.name
  | .same => Core.Vocab.same.name
  | .strEq => Core.Vocab.strEq.name
  | .strConcat => Core.Vocab.strConcat.name
  | .strFromInt => Core.Vocab.strFromInt.name

/-- Every operator, each with its number of operands. -/
def Prim.all : List (Σ n, Prim n) :=
  [⟨_, .mapSelect⟩, ⟨_, .mapUpdate⟩, ⟨_, .seqEmpty⟩, ⟨_, .seqLength⟩, ⟨_, .seqBuild⟩,
   ⟨_, .seqContains⟩, ⟨_, .add⟩, ⟨_, .sub⟩, ⟨_, .mul⟩, ⟨_, .div⟩, ⟨_, .mod⟩, ⟨_, .neg⟩, ⟨_, .eq⟩,
   ⟨_, .ne⟩, ⟨_, .lt⟩, ⟨_, .le⟩, ⟨_, .gt⟩, ⟨_, .ge⟩, ⟨_, .boolNot⟩, ⟨_, .boolAnd⟩, ⟨_, .boolOr⟩,
   ⟨_, .boolImplies⟩, ⟨_, .boolEq⟩, ⟨_, .same⟩, ⟨_, .strEq⟩, ⟨_, .strConcat⟩, ⟨_, .strFromInt⟩]

/-- The operator named `x`, if one is. -/
def Prim.ofName? (x : Name) : Option (Σ n, Prim n) := Prim.all.find? (·.2.name == x)

/-- **An operator's Core expression at its operands**, of the sort `τ`: a scalar operator annotated
at its rule's sorts, a map or sequence operator at the arrow from its operands' sorts to `τ`, no
scheme matched.  `core.div` and `core.mod` keep the vocabulary's total meaning, `0` and
the dividend at a zero divisor, by a conditional around Core's partial `Int.Div` and `Int.Mod`. -/
def Prim.core (τ : LMonoTy) : {n : Nat} → Prim n → Vector Expr n → Expr
  | _, .mapSelect, xs => applyOperands "select" [xs[0], xs[1]] τ
  | _, .mapUpdate, xs => applyOperands "update" [xs[0], xs[1], xs[2]] τ
  | _, .seqEmpty, _ => applySorted "Sequence.empty" [] τ []
  | _, .seqLength, xs => applyOperands "Sequence.length" [xs[0]] τ
  | _, .seqBuild, xs => applyOperands "Sequence.build" [xs[0], xs[1]] τ
  | _, .seqContains, xs => applyOperands "Sequence.contains" [xs[0], xs[1]] τ
  | _, .add, xs => applySorted "Int.Add" [.int, .int] .int [xs[0], xs[1]]
  | _, .sub, xs => applySorted "Int.Sub" [.int, .int] .int [xs[0], xs[1]]
  | _, .mul, xs => applySorted "Int.Mul" [.int, .int] .int [xs[0], xs[1]]
  | _, .div, xs => .ite dynLoc (.eq dynLoc xs[1] (intLit 0)) (intLit 0)
      (applySorted "Int.Div" [.int, .int] .int [xs[0], xs[1]])
  | _, .mod, xs => .ite dynLoc (.eq dynLoc xs[1] (intLit 0)) xs[0]
      (applySorted "Int.Mod" [.int, .int] .int [xs[0], xs[1]])
  | _, .neg, xs => applySorted "Int.Neg" [.int] .int [xs[0]]
  | _, .eq, xs => .eq dynLoc xs[0] xs[1]
  | _, .ne, xs => applySorted "Bool.Not" [.bool] .bool [.eq dynLoc xs[0] xs[1]]
  | _, .lt, xs => applySorted "Int.Lt" [.int, .int] .bool [xs[0], xs[1]]
  | _, .le, xs => applySorted "Int.Le" [.int, .int] .bool [xs[0], xs[1]]
  | _, .gt, xs => applySorted "Int.Gt" [.int, .int] .bool [xs[0], xs[1]]
  | _, .ge, xs => applySorted "Int.Ge" [.int, .int] .bool [xs[0], xs[1]]
  | _, .boolNot, xs => applySorted "Bool.Not" [.bool] .bool [xs[0]]
  | _, .boolAnd, xs => applySorted "Bool.And" [.bool, .bool] .bool [xs[0], xs[1]]
  | _, .boolOr, xs => applySorted "Bool.Or" [.bool, .bool] .bool [xs[0], xs[1]]
  | _, .boolImplies, xs => applySorted "Bool.Implies" [.bool, .bool] .bool [xs[0], xs[1]]
  | _, .boolEq, xs => .eq dynLoc xs[0] xs[1]
  | _, .same, xs => .eq dynLoc xs[0] xs[1]
  | _, .strEq, xs => .eq dynLoc xs[0] xs[1]
  | _, .strConcat, xs => applySorted "Str.Concat" [.string, .string] .string [xs[0], xs[1]]
  | _, .strFromInt, xs => applySorted "Str.FromInt" [.int] .string [xs[0]]

/-- A sequence's read and update at an index, which must be in range. -/
inductive SeqAt where
  | select
  | update

/-- How many operands a sequence's read or update takes: the sequence, the index, and the new
element of an update. -/
def SeqAt.arity : SeqAt → Nat
  | .select => 2
  | .update => 3

/-- The Core operator of a sequence's read or update: Strata's total form, defined at every index,
since the conversion asserts the index in range itself (the operation's guard). -/
def SeqAt.op : SeqAt → String
  | .select => "Sequence.select!"
  | .update => "Sequence.update!"

/-- **What an operation takes at its site**: so many values; a cell, then values; a callee, then
values; a state variable's read, which takes whether it reads the state at the call; an initial
value, which takes its type's default; a cell's making, which takes the cell's local, its
contents' type and a value. -/
inductive Sig where
  | values (n : Nat)
  | cell (n : Nat)
  | callee (n : Nat)
  | read
  | initial
  | made

/-- A callee, as its site resolves it: a function with a definition, applied; or a procedure,
called with the state variables it takes, each with whether it writes it, into the result's local
`out`, the call of a model `marked`. -/
inductive Callee (env : Env Unit) where
  | defined (target : Name) (d : Defined)
  | procedure (target : Name) (vars : Array (Lower.StateVar env × Bool)) (out : String)
      (marked : Bool)

/-- **What the site gives an operation of signature `sig`**, its value operands of type `β`. -/
@[reducible] def Sig.Args (env : Env Unit) : Sig → Type → Type
  | .values n, β => Vector β n
  | .cell n, β => String × Vector β n
  | .callee n, β => Callee env × Vector β n
  | .read, _ => Bool
  | .initial, _ => Expr
  | .made, β => String × TypeExpr env × β

/-- The site's gifts with each value operand mapped by `f`. -/
def Sig.Args.map {β γ : Type} (f : β → γ) : {sig : Sig} → sig.Args env β → sig.Args env γ
  | .values _, xs => Vector.map f xs
  | .cell _, (x, xs) => (x, Vector.map f xs)
  | .callee _, (g, xs) => (g, Vector.map f xs)
  | .read, b => b
  | .initial, e => e
  | .made, (x, τ, v) => (x, τ, f v)

instance {sig : Sig} : Functor (Sig.Args env sig) where
  map f x := Sig.Args.map f x

/-- The site's gifts with each value operand mapped by the effect `f`, in order. -/
def Sig.Args.mapM {m : Type → Type} [Monad m] {β γ : Type} (f : β → m γ) :
    {sig : Sig} → sig.Args env β → m (sig.Args env γ)
  | .values _, xs => Vector.mapM f xs
  | .cell _, (x, xs) => return (x, ← Vector.mapM f xs)
  | .callee _, (g, xs) => return (g, ← Vector.mapM f xs)
  | .read, b => pure b
  | .initial, e => pure e
  | .made, (x, τ, v) => return (x, τ, ← f v)

/-- The value operands among the site's gifts, in order. -/
def Sig.Args.operands {β : Type} : {sig : Sig} → sig.Args env β → List β
  | .values _, xs => xs.toList
  | .cell _, (_, xs) => xs.toList
  | .callee _, (_, xs) => xs.toList
  | .read, _ => []
  | .initial, _ => []
  | .made, (_, _, v) => [v]

/-- **An operation, read once from its name.**  The index is what it takes at its site. -/
inductive Op (env : Env Unit) : Sig → Type where
  /-- The read of a state variable. -/
  | varGet (v : Lower.StateVar env) : Op env .read
  /-- The write of a state variable. -/
  | varSet (v : Lower.StateVar env) : Op env (.values 1)
  /-- A Core operator. -/
  | prim {n : Nat} (p : Prim n) : Op env (.values n)
  /-- The constant map of a key type. -/
  | mapConst : Op env (.values 1)
  /-- A sequence's read or update at an index. -/
  | seqAt (s : SeqAt) : Op env (.values s.arity)
  /-- An assertion of a kind. -/
  | asserts (kind : Core.AssertKind) : Op env (.values 1)
  /-- An assumption under a justification. -/
  | assumes (why : Core.Justification) : Op env (.values 1)
  /-- A choice (`Lower.chooses`). -/
  | chooses : Op env (.values 0)
  /-- The initial value of the datatype `data`, the constructor its rule returns. -/
  | initial (data : Name) : Op env .initial
  /-- `core.callState`: where the state at the call is read, in an `ensures` clause. -/
  | callState : Op env (.values 0)
  /-- `core.atCall`: the value of a region at the call, in an `ensures` clause. -/
  | atCall : Op env (.values 1)
  /-- `base.refNew`: a cell's making, its local. -/
  | cellNew : Op env .made
  /-- `base.refGet`: a cell's read. -/
  | cellGet : Op env (.cell 0)
  /-- `base.refSet`: a cell's write. -/
  | cellSet : Op env (.cell 1)
  /-- `base.callCode`: a call of a code constant on `n` values. -/
  | call (n : Nat) : Op env (.callee n)
  /-- A datatype's constructor `name` on `n` fields. -/
  | ctor (name : Name) (n : Nat) : Op env (.values n)
  /-- The tester of a constructor. -/
  | tester (c : Core.Constructor) : Op env (.values 1)
  /-- The guarded selector of a field. -/
  | selector (f : Core.Field) : Op env (.values 1)

/-- **What the tables make of an operation's name alone** (`classifyName`): an operation; the
base's call of a code constant, or a constructor, whose forms need the operand count too; or no
Core form. -/
inductive ByName (env : Env Unit) where
  | op (o : Σ sig, Op env sig)
  | call
  | ctor
  | other

/-- The operation the name `name`, read as `b`, is applied to `n` operands. -/
def ByName.at {env : Env Unit} (name : Name) (n : Nat) (b : ByName env) :
    Option (Σ sig, Op env sig) :=
  match b with
  | .op o => some o
  | .call => some ⟨_, .call (n - 1)⟩
  | .ctor => some ⟨_, .ctor name n⟩
  | .other => none

/-- **`Tables.classify`'s tests of a name**, in its order, before the operand count, the state
variable the name reads found by `getter` and the one it writes by `setter`. -/
def classifyWith (env : Env Unit) (getter setter : Name → Option (Lower.StateVar env))
    (policy : Core.Policy) (accessors : Core.Accessors) (name : Name) : ByName env :=
  if let some v := getter name then .op ⟨_, .varGet v⟩
  else if let some v := setter name then .op ⟨_, .varSet v⟩
  else if let some ⟨_, p⟩ := Prim.ofName? name then .op ⟨_, .prim p⟩
  else if policy.isMapConst name then .op ⟨_, .mapConst⟩
  else if name == Core.Vocab.seqSelect.name then .op ⟨_, .seqAt .select⟩
  else if name == Core.Vocab.seqUpdate.name then .op ⟨_, .seqAt .update⟩
  else if let some kind := Core.AssertKind.of? name then .op ⟨_, .asserts kind⟩
  else if let some why := Core.Justification.of? name then .op ⟨_, .assumes why⟩
  else if Lower.chooses name then .op ⟨_, .chooses⟩
  else if let some data := accessors.initials[name]? then .op ⟨_, .initial data⟩
  else if name == Core.Vocab.callState.name then .op ⟨_, .callState⟩
  else if name == Core.Vocab.atCall.name then .op ⟨_, .atCall⟩
  else if name == Base.refNew.name then .op ⟨_, .cellNew⟩
  else if name == Base.refGet.name then .op ⟨_, .cellGet⟩
  else if name == Base.refSet.name then .op ⟨_, .cellSet⟩
  else if name == Base.callCode.name then .call
  else if (env.ctorAddr? name).isSome then .ctor
  else if let some c := accessors.testers[name]? then .op ⟨_, .tester c⟩
  else if let some f := accessors.selectors[name]? then .op ⟨_, .selector f⟩
  else .other

/-- **`Tables.classify` of a name**, by the tables' parts, each state variable found by a search
of `vars` (`Tables.classify_eq_classifyName`). -/
def classifyName (env : Env Unit) (policy : Core.Policy) (accessors : Core.Accessors)
    (vars : Array (Lower.StateVar env)) (name : Name) : ByName env :=
  classifyWith env (fun x => vars.find? (·.get == x)) (fun x => vars.find? (·.set == x)) policy
    accessors name

/-- **The values of `f` at some names**, each computed once: a hash map that holds only `f`'s
values, so a lookup is `f` (`NameMemo.get_eq`). -/
structure NameMemo {β : Type} (f : Name → β) where
  map : Std.HashMap Name β
  sound : ∀ x b, map[x]? = some b → b = f x

/-- `f` at each of `keys`. -/
def NameMemo.of {β : Type} (f : Name → β) (keys : Array Name) : NameMemo f where
  map := keys.foldl (fun m x => m.insert x (f x)) {}
  sound := by
    rw [← Array.foldl_toList]
    suffices ∀ (l : List Name) (m : Std.HashMap Name β), (∀ x b, m[x]? = some b → b = f x) →
        ∀ x b, (l.foldl (fun m x => m.insert x (f x)) m)[x]? = some b → b = f x from
      this _ {} (by simp)
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons k l ih =>
      refine fun m hm => ih _ fun x b hx => ?_
      rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      · next h => rw [← Option.some.inj hx, eq_of_beq h]
      · exact hm x b hx

/-- `f` at `x`: the memo's value, if it holds one. -/
@[inline] def NameMemo.get {β : Type} {f : Name → β} (M : NameMemo f) (x : Name) : β :=
  match M.map[x]? with
  | some b => b
  | none => f x

/-- A lookup is `f`. -/
private theorem NameMemo.get_eq {β : Type} {f : Name → β} (M : NameMemo f) (x : Name) :
    M.get x = f x := by
  unfold get
  split
  · next b h => exact M.sound x b h
  · rfl

/-- The names of the instructions `env` declares, its datatypes' constructors among them: every
name an instruction reference has. -/
def declaredInsns (env : Env Unit) : Array Name :=
  env.entries.filterMap fun
    | .insn r => some r.name
    | _ => none

/-- The first of `vars` under each name `key` gives them, in one pass: by name, what
`vars.find?` finds (`firstBy_getElem?`). -/
def firstBy {env : Env Unit} (key : Lower.StateVar env → Name)
    (vars : Array (Lower.StateVar env)) : Std.HashMap Name (Lower.StateVar env) :=
  vars.foldr (fun v m => m.insert (key v) v) {}

/-- The index `firstBy` builds answers a name with the first variable that has it, as `find?` does:
`foldr` inserts the later ones first, so where two variables share a name the first one stays. -/
private theorem firstBy_getElem? {env : Env Unit} (key : Lower.StateVar env → Name)
    (vars : Array (Lower.StateVar env)) (x : Name) :
    (firstBy key vars)[x]? = vars.find? (key · == x) := by
  unfold firstBy
  rw [← Array.foldr_toList, ← Array.find?_toList]
  induction vars.toList with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons, ih]
    cases key v == x <;> rfl

/-- **The index of a target's names**: what `classifyName` makes of each instruction name `env`
declares, each state variable found through a hash map built once, so that it takes a pass over
the state variables, not one per name. -/
def nameIndex (env : Env Unit) (policy : Core.Policy) (accessors : Core.Accessors)
    (vars : Array (Lower.StateVar env)) : NameMemo (classifyName env policy accessors vars) :=
  let getters := firstBy (·.get) vars
  let setters := firstBy (·.set) vars
  let M := NameMemo.of (classifyWith env (getters[·]?) (setters[·]?) policy accessors)
    (declaredInsns env)
  ⟨M.map, fun x b h => by
    simpa [getters, setters, firstBy_getElem?, classifyName] using M.sound x b h⟩

/-- What the classifier reads: the target's policy and accessors, and the state variables; and
what it makes of each instruction's name, computed once, which compiled code reads
(`Tables.classify_eq_classifyIndexed`). -/
structure Tables (env : Env Unit) where
  policy : Core.Policy
  accessors : Core.Accessors
  vars : Array (Lower.StateVar env)
  /-- The index the other parts give, its only value, so that tables with equal parts are equal
  (`Tables.ext`). -/
  index : { M : NameMemo (classifyName env policy accessors vars) //
    M = nameIndex env policy accessors vars } := ⟨_, rfl⟩

/-- **The one dispatch**: what the operation `r`, applied to `n` operands, is, if it has a Core
form; the tests in the order the names they read could overlap: a state variable's read and
write, the vocabulary's operators, a constant map, a sequence's read and update, an assertion,
an assumption, a choice, an initial value, the state at the call, the base's cells and calls, a
constructor, then a tester before a selector. -/
def Tables.classify (T : Tables env) {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) :
    Option (Σ sig, Op env sig) :=
  let name := r.name
  let is {isig' : InsnSig env} (ref : InsnRef env isig') : Bool := name == ref.name
  if let some v := T.vars.find? (·.get == name) then some ⟨_, .varGet v⟩
  else if let some v := T.vars.find? (·.set == name) then some ⟨_, .varSet v⟩
  else if let some ⟨_, p⟩ := Prim.ofName? name then some ⟨_, .prim p⟩
  else if T.policy.isMapConst name then some ⟨_, .mapConst⟩
  else if is (Core.Vocab.seqSelect.ref (e := env)) then some ⟨_, .seqAt .select⟩
  else if is (Core.Vocab.seqUpdate.ref (e := env)) then some ⟨_, .seqAt .update⟩
  else if let some kind := Core.AssertKind.of? name then some ⟨_, .asserts kind⟩
  else if let some why := Core.Justification.of? name then some ⟨_, .assumes why⟩
  else if Lower.chooses name then some ⟨_, .chooses⟩
  else if let some data := T.accessors.initials[name]? then some ⟨_, .initial data⟩
  else if is (Core.Vocab.callState.ref (e := env)) then some ⟨_, .callState⟩
  else if is (Core.Vocab.atCall.ref (e := env)) then some ⟨_, .atCall⟩
  else if is (Base.refNew.ref (e := env)) then some ⟨_, .cellNew⟩
  else if is (Base.refGet.ref (e := env)) then some ⟨_, .cellGet⟩
  else if is (Base.refSet.ref (e := env)) then some ⟨_, .cellSet⟩
  else if is (Base.callCode.ref (e := env)) then some ⟨_, .call (n - 1)⟩
  else if r.ctorAddr?.isSome then some ⟨_, .ctor name n⟩
  else if let some c := T.accessors.testers[name]? then some ⟨_, .tester c⟩
  else if let some f := T.accessors.selectors[name]? then some ⟨_, .selector f⟩
  else none

/-- `classify` reads the operation's name (`classifyName`), then its operand count. -/
theorem Tables.classify_eq_classifyName (T : Tables env) {isig : InsnSig env}
    (r : InsnRef env isig) (n : Nat) :
    T.classify r n = (classifyName env T.policy T.accessors T.vars r.name).at r.name n := by
  unfold Tables.classify classifyName classifyWith
  simp only [InsnRef.ctorAddr?_eq,
    show (Core.Vocab.seqSelect.ref (e := env)).name = Core.Vocab.seqSelect.name from rfl,
    show (Core.Vocab.seqUpdate.ref (e := env)).name = Core.Vocab.seqUpdate.name from rfl,
    show (Core.Vocab.callState.ref (e := env)).name = Core.Vocab.callState.name from rfl,
    show (Core.Vocab.atCall.ref (e := env)).name = Core.Vocab.atCall.name from rfl,
    show (Base.refNew.ref (e := env)).name = Base.refNew.name from rfl,
    show (Base.refGet.ref (e := env)).name = Base.refGet.name from rfl,
    show (Base.refSet.ref (e := env)).name = Base.refSet.name from rfl,
    show (Base.callCode.ref (e := env)).name = Base.callCode.name from rfl]
  -- Both sides now test the same terms in the same order: take each in turn.
  generalize T.vars.find? (·.get == r.name) = a₁
  generalize T.vars.find? (·.set == r.name) = a₂
  generalize Prim.ofName? r.name = a₃
  generalize T.policy.isMapConst r.name = a₄
  generalize (r.name == Core.Vocab.seqSelect.name) = a₅
  generalize (r.name == Core.Vocab.seqUpdate.name) = a₆
  generalize Core.AssertKind.of? r.name = a₇
  generalize Core.Justification.of? r.name = a₈
  generalize Lower.chooses r.name = a₉
  generalize T.accessors.initials[r.name]? = a₁₀
  generalize (r.name == Core.Vocab.callState.name) = a₁₁
  generalize (r.name == Core.Vocab.atCall.name) = a₁₂
  generalize (r.name == Base.refNew.name) = a₁₃
  generalize (r.name == Base.refGet.name) = a₁₄
  generalize (r.name == Base.refSet.name) = a₁₅
  generalize (r.name == Base.callCode.name) = a₁₆
  generalize (env.ctorAddr? r.name).isSome = a₁₇
  generalize T.accessors.testers[r.name]? = a₁₈
  generalize T.accessors.selectors[r.name]? = a₁₉
  cases a₁ <;> try rfl
  cases a₂ <;> try rfl
  cases a₃ <;> try rfl
  cases a₄ <;> try rfl
  cases a₅ <;> try rfl
  cases a₆ <;> try rfl
  cases a₇ <;> try rfl
  cases a₈ <;> try rfl
  cases a₉ <;> try rfl
  cases a₁₀ <;> try rfl
  cases a₁₁ <;> try rfl
  cases a₁₂ <;> try rfl
  cases a₁₃ <;> try rfl
  cases a₁₄ <;> try rfl
  cases a₁₅ <;> try rfl
  cases a₁₆ <;> try rfl
  cases a₁₇ <;> try rfl
  cases a₁₈ <;> try rfl
  cases a₁₉ <;> rfl

/-- `classify` by the tables' index: one lookup of the name.  It takes the instances `classify`
takes, though it reads neither, so that compiled code can call it instead. -/
def Tables.classifyIndexed [base ≼ env] [Core.Vocab.env ≼ env] (T : Tables env)
    {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) : Option (Σ sig, Op env sig) :=
  (T.index.1.get r.name).at r.name n

/-- Compiled code classifies by the tables' index. -/
@[csimp] theorem Tables.classify_eq_classifyIndexed :
    @Tables.classify = @Tables.classifyIndexed := by
  funext env _ _ T isig r n
  rw [classifyIndexed, NameMemo.get_eq, classify_eq_classifyName]

/-- **Tables with equal policies, accessors and state variables are equal**: the index is the
one those give. -/
theorem Tables.ext {env : Env Unit} {T₁ T₂ : Tables env} (hp : T₁.policy = T₂.policy)
    (ha : T₁.accessors = T₂.accessors) (hv : T₁.vars = T₂.vars) : T₁ = T₂ := by
  obtain ⟨p, a, v, M₁, rfl⟩ := T₁
  obtain ⟨p', a', v', M₂, rfl⟩ := T₂
  cases hp; cases ha; cases hv; rfl

/-- Tables are equal exactly when their policies, accessors and state variables are. -/
theorem Tables.ext_iff {env : Env Unit} {T₁ T₂ : Tables env} :
    T₁ = T₂ ↔ T₁.policy = T₂.policy ∧ T₁.accessors = T₂.accessors ∧ T₁.vars = T₂.vars :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨hp, ha, hv⟩ => Tables.ext hp ha hv⟩

/-- The Core form of a sequence's read or update at its operands, of the result sort `τ`: guarded
by the index's range. -/
def SeqAt.emit (τ : LMonoTy) : (s : SeqAt) → Vector Expr s.arity → Definition
  | .select, xs => .guarded { holds := inRange xs[0] xs[1] } (applyOperands SeqAt.select.op xs.toList τ)
  | .update, xs => .guarded { holds := inRange xs[0] xs[1] } (applyOperands SeqAt.update.op xs.toList τ)
where
  inRange (s i : Expr) : Expr := andE (leE (intLit 0) i) (ltE i (applyOperands "Sequence.length" [s] .int))

/-- The Core local of the state variable `v`, at its sort. -/
def stateVar (v : Lower.StateVar env) : TypedVar := { name := stateVarLocal v.name, ty := coreType v.type }

/-- **The Core form of an operation at what its site gives it**, of the result sort `τ`: each
operator annotated at its operands' sorts and `τ`.  Total: no monad, no arity case. -/
def Op.emit (τ : LMonoTy) : {sig : Sig} → Op env sig → sig.Args env Expr → Definition
  | _, .varGet v, old => .value (if old then atCallVar (stateVar v) else var (stateVar v))
  | _, .varSet v, xs => .effect (setCmd (stateVarLocal v.name) (.det xs[0]))
  | _, .prim p, xs => .value (p.core τ xs)
  | _, .mapConst, xs => .value (Convert.mapConst xs[0] τ)
  | _, .seqAt s, xs => s.emit τ xs
  | _, .asserts kind, xs => .stated (.asserts kind) xs[0]
  | _, .assumes why, xs => .stated (.assumes why) xs[0]
  | _, .chooses, _ => .chosen
  | _, .initial _, e => .value e
  | _, .callState, _ => .unit
  | _, .atCall, xs => .value xs[0]
  | _, .cellNew, (x, τ, v) => .init (initCmd x τ (.det v))
  | _, .cellGet, (x, _) => .value (var { name := x, ty := τ })
  | _, .cellSet, (x, xs) => .effect (setCmd x (.det xs[0]))
  | _, .call _, (.defined target d, xs) =>
    .applied (d.domain.map fun (kind, e) => (kind, e.substFvars (d.formals.zip xs.toList)))
      (applyOperands (procedureName target) xs.toList τ)
  | _, .call _, (.procedure target vars out marked, xs) =>
    let state := vars.toList.map fun (v, written) =>
      if written then Imperative.CallArg.inoutArg (ident (stateVarLocal v.name))
      else .inArg (var (stateVar v))
    .written (.call (procedureName target) (some [])
      (xs.toList.map .inArg ++ state ++ [.outArg (ident out)]) md) marked
  | _, .ctor name _, xs => .value (applyOperands (CoreTypes.constructorName name) xs.toList τ)
  | _, .tester c, xs => .value (applyOperands (Convert.tester c) [xs[0]] .bool)
  | _, .selector f, xs =>
    let others := (f.ctor.siblings.toList.filter (· != f.ctor.name)).map fun sibling =>
      applyOperands (CoreTypes.testerName f.ctor.datatype sibling) [xs[0]] .bool
    .guarded { holds := applyOperands (Convert.tester f.ctor) [xs[0]] .bool, others := some others }
      (applyOperands (destructor f) [xs[0]] τ)

/-! ## What an operation needs of the target and of Core -/

/-- Whether Core infers the type of an application of `r` from its operands' types: each type
parameter of `r` occurs in the Core type of an operand, and `r` is not a constant map, whose
Core form leaves its key type to the context.  Else only the type of the local that holds the
value fixes it.  A type applied to a list is one nullary Core type (`representation`), so a
parameter that occurs only under one occurs in no Core type. -/
def typedByOperands {isig : InsnSig env} (policy : Core.Policy) (r : InsnRef env isig) :
    Bool :=
  -- A type's parameters as Core keeps them, and whether it is a list.
  let vars (t : TypeExpr env (Param.kinds isig.typeParams)) : List Nat × Bool :=
    t.fold (fun k kind => ([k], kind == .list))
      (fun _ args => (if args.any (·.2) then [] else args.toList.flatMap (·.1), false))
      (fun elems => (elems.toList.flatMap (·.1), true))
  let occurring := isig.argTypes.toList.flatMap fun a => (vars a.type).1
  !policy.isMapConst r.name && (List.range isig.typeParams.size).all occurring.contains

/-- The operations Convert writes as a total expression whose Dyn rule is a
gap.  A value of one keeps its local, so that the Dyn side's run stops where the value is
defined and Core's run, which evaluates it (`Exec.runFactory`), evaluates it there too, and not
at its use, or never, at a use a run does not evaluate, such as an assumption. -/
def unexecutable : Array Name := #[Core.Vocab.seqContains.name]

/-- The tables of the target's policy and accessors at the state use `uses`. -/
def targetTables (env : Env Unit) [base ≼ env] [Core.Target env] (uses : Lower.StateUse env) :
    Tables env :=
  { policy := Core.Target.policy env, accessors := Core.Accessors.ofPolicy env (Core.Target.policy env)
    vars := uses.vars }

end Convert

end

end Strata.Dyn
