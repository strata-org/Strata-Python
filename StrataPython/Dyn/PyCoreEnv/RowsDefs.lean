/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv
public import StrataDyn.Build
public import Std.Data.HashMap

set_option autoImplicit false

/-!
# The typed operations, one row each

The definitions; `PyCoreEnv/Rows.lean`, which every user imports, adds the compiled lookup by name
(`PyCoreEnv/RowsProps.lean`).  Import that module, not this one: without it, compiled code scans
the operations for a name.

The operations a typed module may apply are a closed set, `Operation`, and each has a row
(`Operation.row`) that says what it is to the rest of the pipeline: what selects it, what it
means against CPython 3.12, and where it may be applied.  Everything else about the operation is
its declaration's (`PyCoreEnv.lean`): its operands' and its result's types, which are the
representations the specialiser moves values in, and its effect; a partial operation's total
form and domain are named by its raising form's row (`Row.raising`).  So adding an operation is its declaration, its
executable rule (`PyCoreEnv/Rules.lean`), its constructor and row here, and what each consumer
gives it by matching on `Operation`; the typed-module check (`PyCoreEnv/Typed.lean`) and the
ledger of `StrataPythonTest/Dyn/pycore_env/README.md` are read off the rows, and the rows' test
checks them against the declarations (`StrataPythonTest/Dyn/PyCoreEnvCheck.lean`).

What selects an operation (`Role`):

* an *injection* of a register or a reference into `py.Value`, and a *downcast* back, where a
  fact of the database enters: the representation is the type of the operand or of the result;
* a *typed form* of a `Py` operation, of a builtin method a resolved call reaches, or of the
  raise of a builtin exception a resolved call constructs: its operands, in its parameters'
  order, are some of the source's, string constants and `None`, the source's others may have to
  be literals, and the specialiser selects it where each operand it takes as a register or a
  reference that a downcast makes has that representation by the database's view, and each it
  bounds has classes among the bound's; a parameter that no downcast makes (a list iterator) is
  what the output already holds;
* anything else, applied by a rule or a helper of its own, or by a model's contract; a row of a
  `Py` operation says a typed body keeps it as it is.

A row also says where its operation may be applied (`Admit`): anywhere, in a contract only, or
in one kind of clause only, for a predicate of one state.  A `Py` operation without a row is
outside the typed vocabulary, most of them because they dispatch on a class, and a typed module
applies it in no body and no clause.  A partial operation is its raising form's row
(`Row.raising`), and which operands name a class is a row's too (`Row.classArgs`).  Where an
operation may be applied is apart from whether a run executes it (`Row.executable`).
-/

namespace StrataPython.Dyn.PyCoreEnv

open Strata.Dyn

public section

/-- An operation of `PyCoreEnv`, with its signature. -/
structure TOp where
  {isig : InsnSig env}
  ref : InsnRef env isig

/-- How a Python value lives in a typed module, by its type (`PyCoreEnv.lean`): as any Python
value, or exactly an `int`, `str` or `bool` in a register, or a reference to exactly a `list`, a
`dict` with `str` keys, a `tuple` or a list iterator. -/
inductive Rep where
  | val | int | str | bool | list | dict | tuple | iter
deriving BEq, DecidableEq, Repr

namespace Rep

/-- Its type in `PyCoreEnv`. -/
def type : Rep → TypeExpr env
  | .val => Py.Value
  | .int => Base.Int
  | .str => Base.String
  | .bool => Base.Bool
  | .list => ListRef
  | .dict => DictRef
  | .tuple => TupleRef
  | .iter => IterRef

/-- The class a typed representation holds exactly, as `pyc.typeIs` names it. -/
def cls? : Rep → Option String
  | .val => none
  | .int => some "int"
  | .str => some "str"
  | .bool => some "bool"
  | .list => some "list"
  | .dict => some "dict"
  | .tuple => some "tuple"
  | .iter => some "list_iterator"

/-- The representations, `val` first. -/
def all : List Rep := [.val, .int, .str, .bool, .list, .dict, .tuple, .iter]

/-- Every representation is in `all`: one added to the type but not to the list fails this proof. -/
private theorem mem_all (r : Rep) : r ∈ all := by cases r <;> simp [all]

/-- The representation whose type is `t`, if one is: none for a type that holds no Python
value (an outcome, a cell, an accumulator, `Unit`). -/
def ofType? (t : TypeExpr.Raw) : Option Rep := all.find? (·.type.toRaw == t)

end Rep

/-- What an operation returns, as a typed form adapts it. -/
inductive Returns where
  /-- A Python value, in the representation `r`. -/
  | value (r : Rep)
  /-- `Unit`: the operation is an action. -/
  | unit
  /-- Anything else: what no representation holds, or nothing, for a terminator. -/
  | other
deriving BEq, DecidableEq, Repr

namespace TOp

/-- The representations of `o`'s parameters for `n` operands, its variadic one's repeated;
`none` for a parameter whose type holds no Python value. -/
def params (o : TOp) (n : Nat) : Array (Option Rep) :=
  let fixed := o.isig.argTypes.map fun a => Rep.ofType? a.type.toRaw
  match o.isig.variadic with
  | some v => fixed ++ Array.replicate (n - fixed.size) (Rep.ofType? v.type.val.toRaw)
  | none => fixed

/-- The representation of `o`'s parameter `i` where an application has that many operands, its
variadic one's past its fixed ones; `none` if it has no such parameter. -/
def param? (o : TOp) (i : Nat) : Option (Option Rep) :=
  (o.params (i + 1))[i]?

/-- What `o` returns. -/
def returns (o : TOp) : Returns :=
  match o.isig.returnType.map (·.toRaw) with
  | none => .other
  | some t => match Rep.ofType? t with
    | some r => .value r
    | none => if t == (Base.Unit : TypeExpr env).toRaw then .unit else .other

end TOp

/-- What a typed form specialises: a `Py` operation, whose signature fixes its operands; the
builtin method `cls.m` that a resolved call reaches by its receipt; or `raise cls(…)`, the builtin
exception class `cls` that a resolved call constructs, by its receipt, to raise it.  A call's
operands are its bound arguments, as many as the call passes. -/
inductive Source where
  | op (o : TOp)
  | method (cls m : String)
  | raised (cls : String)

/-- Whether the source is the `Py` operation `n`. -/
def Source.isOp (n : Name) : Source → Bool
  | .op o => o.ref.name == n
  | _ => false

instance : BEq Source where
  beq
    | .op o, s => s.isOp o.ref.name
    | .method c m, .method c' m' => c == c' && m == m'
    | .raised c, .raised c' => c == c'
    | _, _ => false

/-- The source, as a ledger names it. -/
def Source.text : Source → String
  | .op o => Build.nameText o.ref.name
  | .method cls m => s!"{cls}.{m}"
  | .raised cls => s!"raise {cls}(…)"

instance : Repr Source := ⟨fun s _ => repr s.text⟩

/-- A literal a source operand must be for a form to apply: `None`, or a string. -/
inductive Lit where
  | none
  | str (s : String)
deriving BEq, DecidableEq, Repr

/-- An operand of a typed form: one of the source's, a string constant, or `None`, made by
`py.noneLit` before the typed operation. -/
inductive FormArg where
  | operand (i : Nat)
  | lit (s : String)
  | none
deriving BEq, DecidableEq, Repr

/-- How the source's result follows from the typed operation's. -/
inductive Adapter where
  /-- It is the typed operation's. -/
  | same
  /-- It is its negation: the test's value, named after `stem`, then `pyc.boolNot` of it. -/
  | negated (stem : String)
  /-- It is `None`, after the typed operation, an action whose result is `Unit`. -/
  | none
deriving BEq, DecidableEq, Repr

/-- A typed form of a source operation: the source's pattern, which operands its typed operation
takes, and how the source's result follows.  The pattern of an operand the typed operation takes
is its parameter's type: any value for a `py.Value`, unless the form bounds its classes
(`within`), a value the database gives exactly that class for a register or a reference a
downcast makes, a value the output holds in it for another; one it does not take must be a
literal (`guards`).  A form that projects the source's operands accounts for each: it applies to
a source of exactly as many as it takes, guards or bounds (`Form.arity?`); one that passes all
applies to as many as its operation's parameters take. -/
structure Form where
  src : Source
  /-- The typed operation's operands, in its parameters' order: the source's operands, all of
  them in order if none. -/
  args : Option (Array FormArg) := none
  /-- The source's operands that must be literals for the form to apply. -/
  guards : Array (Nat × Lit) := #[]
  /-- The source's operands it takes as any value that the database must give classes among
  these, and not exactly one class a representation holds: a union, or a value of a class with
  no representation, such as `None`.  A premise its types do not carry, which the operation's
  fragment assumes (`Row.bounded`). -/
  within : Array (Nat × List String) := #[]
  result : Adapter := .same

/-- How many operands a source has where the form applies, if it projects them: one more than
the last it takes, guards or bounds.  A form that takes all applies to as many as its
operation's parameters take. -/
def Form.arity? (f : Form) : Option Nat :=
  f.args.map fun as =>
    let taken := as.filterMap fun | .operand i => some (i + 1) | _ => none
    (taken ++ (f.guards.map Prod.fst ++ f.within.map Prod.fst).map (· + 1)).foldl max 0

/-- The typed operation's operands by the form `f`, of a source with `n`. -/
def Form.taken (f : Form) (n : Nat) : Array FormArg :=
  f.args.getD ((List.range n).toArray.map .operand)

/-- What selects a row's operation. -/
inductive Role where
  /-- The injection of its operand into `py.Value`. -/
  | inject
  /-- The downcast of a `py.Value`, its first operand, into its result's type: where a fact
  enters.  A further operand, a tuple's length, is the reader's to supply. -/
  | downcast
  /-- The typed form of each of `forms`. -/
  | typed (forms : List Form)
  /-- Applied by a rule or a helper of its own, by a model's contract, or kept as it is. -/
  | other

/-- What an operation is, against CPython 3.12: the ledger's kinds. -/
inductive Meaning where
  /-- CPython's operation on its operands, wherever its types admit them, below CPython's
  recursion limits, which the typed environment does not count (`PyCoreEnv`). -/
  | exact (note : String := "")
  /-- CPython's operation under a premise its types do not carry: outside it the specialiser
  must not select the operation. -/
  | approx (premise : String)
  /-- What a model's contract says, or a call of a model. -/
  | model (note : String)
  /-- An obligation of a policy, or a helper's coverage. -/
  | policy (note : String)
deriving BEq

/-- The meaning's kind and note, as the ledger's columns say them. -/
def Meaning.columns : Meaning → String × String
  | .exact n => ("exact", n)
  | .approx p => ("named approximation", p)
  | .model n => ("model call", n)
  | .policy n => ("policy check", n)

/-- Where a region is: what may apply an operation depends on it. -/
inductive Place where
  /-- A function's body, at any depth of its regions. -/
  | body
  /-- A `requires` clause. -/
  | requires
  /-- An `ensures` clause. -/
  | ensures
  /-- The region of a `base.old` in an `ensures` clause, at any depth: the state at the call. -/
  | old
  /-- A frame, or a ghost's initializer or invariant: the specification language of a model,
  where any of `Py`'s operations may be applied. -/
  | spec
deriving DecidableEq, Repr

/-- Where an operation that is not admitted anywhere may be applied. -/
inductive Scope where
  /-- Outside bodies: in a contract's clauses and frames, and in a ghost, which no run of a body
  executes. -/
  | contracts
  /-- In a `requires` clause: a premise about the heap a function starts from. -/
  | requires
  /-- In an `ensures` clause: a predicate of the state a call returns in. -/
  | ensures
deriving DecidableEq, Repr

/-- Whether `s` holds `place`. -/
@[expose] def Scope.holds : Scope → Place → Bool
  | .contracts, p => p != .body
  | .requires, p => p == .requires
  | .ensures, p => p == .ensures

/-- The scope, as a diagnostic says it. -/
def Scope.text : Scope → String
  | .contracts => "outside bodies"
  | .requires => "in a `requires` clause, of the heap a function starts from"
  | .ensures => "in an `ensures` clause, of the state a call returns in"

/-- Where an operation may be applied: anywhere, a body and a contract, or only in a scope. -/
inductive Admit where
  | anywhere
  | only (scope : Scope)
deriving DecidableEq, Repr

/-- Whether `a` admits an application at `place`. -/
def Admit.admits : Admit → Place → Bool
  | .anywhere, _ => true
  | .only s, p => s.holds p

/-- The argument of the exception a raising form raises. -/
inductive Partial.Arg where
  /-- None: `StopIteration()`. -/
  | none
  /-- A message: `ZeroDivisionError("integer modulo by zero")`. -/
  | message (text : String)
  /-- The operand at `index`, as a Python value: `KeyError(key)`. -/
  | operand (index : Nat)
deriving Repr, DecidableEq

/-- What makes an operation, its row's, the raising form of a partial operation: its total form,
and its domain, which tests a prefix of the operands; what the raising form does off the domain:
the change it makes first, an operation on a prefix of the operands, if any, then the exception
it raises, by its builtin class and its argument, with the exception being handled as its
`__context__`.  So the raising form is the total form where the domain holds, and that change
then that exception where it does not.  The rows' test checks that the declarations relate as
this says (`StrataPythonTest/Dyn/PyCoreEnvCheck.lean`). -/
structure Partial where
  total : TOp
  domain : TOp
  onError : Option TOp := none
  raises : String
  arg : Partial.Arg

/-- Which operands of an operation name a class, each by a string constant, and which classes:
the operand `first`, and every later one if `rest`. -/
structure ClassArgs where
  first : Nat
  rest : Bool := false
  classes : Classes

/-- The operands of `args` that `c` says name a class. -/
def ClassArgs.of {β : Type} (c : ClassArgs) (args : Array β) : List β :=
  if c.rest then args.toList.drop c.first else args[c.first]?.toList

/-- One operation a typed module may apply, and where. -/
structure Row where
  op : TOp
  role : Role := .other
  meaning : Meaning
  admit : Admit := .anywhere
  /-- Whether it has an executable rule: contracts do not run, so one only a contract applies
  needs none, but may have one, so that its meaning runs where a body applies it. -/
  executable : Bool := true
  /-- The partial operation it is the raising form of, if it is one. -/
  raising : Option Partial := none
  /-- Its operands that name a class, if any. -/
  classArgs : Option ClassArgs := none

/-- The operation's name. -/
def Row.name (r : Row) : Name := r.op.ref.name

/-- Whether a form of the row bounds an operand's classes (`Form.within`): the operation is then
applied on the classes the database gives, which its types do not carry. -/
def Row.bounded (r : Row) : Bool := match r.role with
  | .typed fs => fs.any (!·.within.isEmpty)
  | _ => false

/-- The operations a typed module may apply: a closed index, so that a consumer gives each one
what it needs by matching, and its match is total by construction.  Named as their
declarations, `callCode` for `base.callCode` and `completionCase` for `py.Completion.case`. -/
inductive Operation where
  | intLit | strLit | boolLit | noneLit | listVal | dictVal | tupleVal | typeIs
  | asInt | asStr | asBool | asList | asTuple | asDict
  | boolNot | intEq | intLt | intLe | intGt | intGe | intAdd
  | intMod | intModTotal | intModDefined | intFormat | intFormatTotal | intFormatDefined
  | strConcat | strEq | strEqual
  | dictHas | dictGet | dictGetTotal | dictGetOr | dictSet | dictNew
  | listNew | listAppend | listLen | listIter
  | listIndexValid | listGet | listGetTotal | listSet | listSetTotal
  | tupleIndexValid | tupleGet | tupleGetTotal | tupleNew
  | iterHasNext | iterNext | iterNextTotal | iterExhaust
  | listComp | dictComp | compFor | compIf | compAppend | compStore | newError | excMatch | pushExcInfo | popExcept | pushPending
  | completionNormal | completionReturn | completionRaise | completionBreak
  | completionContinue | completionCase
  | isInstanceObject | instanceClass | isClass | isFresh | isInitialClass
  | strIsOneOf | listAll | callCode | assert
deriving DecidableEq, Repr

namespace Operation

/-- Every operation, in the ledger's order. -/
def all : Array Operation := #[
  intLit, strLit, boolLit, noneLit, listVal, dictVal, tupleVal, typeIs,
  asInt, asStr, asBool, asList, asTuple, asDict,
  boolNot, intEq, intLt, intLe, intGt, intGe, intAdd,
  intMod, intModTotal, intModDefined, intFormat, intFormatTotal, intFormatDefined,
  strConcat, strEq, strEqual,
  dictHas, dictGet, dictGetTotal, dictGetOr, dictSet, dictNew,
  listNew, listAppend, listLen, listIter,
  listIndexValid, listGet, listGetTotal, listSet, listSetTotal,
  tupleIndexValid, tupleGet, tupleGetTotal, tupleNew,
  iterHasNext, iterNext, iterNextTotal, iterExhaust,
  listComp, dictComp, compFor, compIf, compAppend, compStore, newError, excMatch, pushExcInfo, popExcept, pushPending,
  completionNormal, completionReturn, completionRaise, completionBreak,
  completionContinue, completionCase,
  isInstanceObject, instanceClass, isClass, isFresh, isInitialClass,
  strIsOneOf, listAll, callCode, assert]

/-- Every operation is in `all`, so a consumer that walks the list, as the rows and their index
do, meets each: one added to the type but not to the list fails this proof. -/
private theorem mem_all (o : Operation) : o ∈ all := by cases o <;> simp [all]

end Operation

/-- The form taking only the source's operands `is`, in this order. -/
private def taking (src : Source) (is : List Nat) (result : Adapter := .same) : Form :=
  { src, args := some (is.toArray.map .operand), result }

/-- The forms of `py.is` (`py.isNot`, `negated`) where one operand is `None`: the class test of
the other. -/
private def isNone (src : TOp) (result : Adapter := .same) : List Form :=
  [0, 1].map fun i =>
    { src := .op src, args := some #[.operand (1 - i), .lit "NoneType"], guards := #[(i, .none)],
      result }

/-- The classes whose `==` with a `str` runs no user code: `pyc.strEqual`'s domain. -/
def eqScalars : List String := ["NoneType", "bool", "int", "float", "str"]

/-- The classes `cs`, as the ledger lists them. -/
private def classList (cs : List String) : String := ", ".intercalate (cs.map (s!"`{·}`"))

private def registers : Meaning := .exact "injections of registers, and `None`"
private def sameObject : Meaning := .exact "the same object"
private def enters : Meaning :=
  .exact "a fault off the class (and, for a tuple, off its length): where a fact enters"
private def remainder : Meaning := .exact "signed remainder"
private def digits : Meaning :=
  .approx "the default limit of 4,300 digits"
private def chars : Meaning := .exact "code points, no normalisation"
private def strKeys : Meaning := .approx "the `str`-key slice of a typed dict"
private def index : Meaning :=
  .exact "an index outside C's `Py_ssize_t` raises `IndexError` with CPython's other message; \
    Core models only the exception's class"
private def tupleIndex : Meaning := .exact "as the list's"
private def exhausts : Meaning := .exact "a failed `next` exhausts for good"
private def tag : Meaning := .exact "built and dispatched by tag, not by class"
private def predicates : Meaning := .model "the models' predicates, also in bodies"
private def contractsOnly : Meaning := .model "contracts only"

/-- The operation's row. -/
def Operation.row : Operation → Row
  | .intLit => { op := ⟨Py.intLit.ref⟩, role := .inject, meaning := registers }
  | .strLit => { op := ⟨Py.strLit.ref⟩, role := .inject, meaning := registers }
  | .boolLit => { op := ⟨Py.boolLit.ref⟩, role := .inject, meaning := registers }
  | .noneLit => { op := ⟨Py.noneLit.ref⟩, meaning := registers }
  | .listVal => { op := ⟨listVal.ref⟩, role := .inject, meaning := sameObject }
  | .dictVal => { op := ⟨dictVal.ref⟩, role := .inject, meaning := sameObject }
  | .tupleVal => { op := ⟨tupleVal.ref⟩, role := .inject, meaning := sameObject }
  | .typeIs =>
    { op := ⟨typeIs.ref⟩, role := .typed (isNone ⟨Py.is_.ref⟩ ++ isNone ⟨Py.isNot.ref⟩ (.negated "is")),
      meaning := .exact "a class name designates a builtin class or a model's class object",
      classArgs := some { first := 1, rest := true, classes := typeIsTakes } }
  | .asInt => { op := ⟨asInt.ref⟩, role := .downcast, meaning := enters }
  | .asStr => { op := ⟨asStr.ref⟩, role := .downcast, meaning := enters }
  | .asBool => { op := ⟨asBool.ref⟩, role := .downcast, meaning := enters }
  | .asList => { op := ⟨asList.ref⟩, role := .downcast, meaning := enters }
  | .asTuple => { op := ⟨asTuple.ref⟩, role := .downcast, meaning := enters }
  | .asDict =>
    { op := ⟨asDict.ref⟩, role := .downcast,
      meaning := .approx "every key an exact `str` (the models keep it)" }
  | .boolNot => { op := ⟨boolNot.ref⟩, meaning := .exact }
  | .intEq =>
    { op := ⟨intEq.ref⟩,
      role := .typed [{ src := .op ⟨Py.eq.ref⟩ }, taking (.op ⟨Py.notEq.ref⟩) [0, 1] (.negated "eq")],
      meaning := .exact }
  | .intLt => { op := ⟨intLt.ref⟩, role := .typed [{ src := .op ⟨Py.lt.ref⟩ }], meaning := .exact }
  | .intLe => { op := ⟨intLe.ref⟩, role := .typed [{ src := .op ⟨Py.ltE.ref⟩ }], meaning := .exact }
  | .intGt => { op := ⟨intGt.ref⟩, role := .typed [{ src := .op ⟨Py.gt.ref⟩ }], meaning := .exact }
  | .intGe => { op := ⟨intGe.ref⟩, role := .typed [{ src := .op ⟨Py.gtE.ref⟩ }], meaning := .exact }
  | .intAdd =>
    { op := ⟨intAdd.ref⟩, role := .typed [{ src := .op ⟨Py.add.ref⟩ }, { src := .op ⟨Py.iAdd.ref⟩ }],
      meaning := .exact }
  | .intMod =>
    { op := ⟨intMod.ref⟩, role := .typed [{ src := .op ⟨Py.mod.ref⟩ }], meaning := remainder,
      raising := some {
        total := ⟨intModTotal.ref⟩, domain := ⟨intModDefined.ref⟩,
        raises := "ZeroDivisionError", arg := .message "integer modulo by zero" } }
  | .intModTotal => { op := ⟨intModTotal.ref⟩, meaning := remainder }
  | .intModDefined => { op := ⟨intModDefined.ref⟩, meaning := remainder }
  | .intFormat =>
    { op := ⟨intFormat.ref⟩,
      role := .typed [{ src := .op ⟨Py.fmtValue.ref⟩, args := some #[.operand 0], guards := #[(1, .str "")] }],
      meaning := digits,
      raising := some {
        total := ⟨intFormatTotal.ref⟩, domain := ⟨intFormatDefined.ref⟩,
        raises := "ValueError", arg := .message "Exceeds the limit (4300 digits) for integer \
          string conversion; use sys.set_int_max_str_digits() to increase the limit" } }
  | .intFormatTotal => { op := ⟨intFormatTotal.ref⟩, meaning := digits }
  | .intFormatDefined => { op := ⟨intFormatDefined.ref⟩, meaning := digits }
  | .strConcat =>
    { op := ⟨strConcat.ref⟩, role := .typed [{ src := .op ⟨Py.add.ref⟩ }, { src := .op ⟨Py.iAdd.ref⟩ }],
      meaning := chars }
  | .strEq =>
    { op := ⟨strEq.ref⟩,
      role := .typed [{ src := .op ⟨Py.eq.ref⟩ }, taking (.op ⟨Py.notEq.ref⟩) [0, 1] (.negated "eq")],
      meaning := chars }
  | .strEqual =>
    { op := ⟨strEqual.ref⟩, role := .typed [{ src := .op ⟨Py.eq.ref⟩, within := #[(0, eqScalars)] }],
      meaning := .approx s!"the value one of {classList eqScalars}, as the database gives it: a class bound" }
  | .dictHas =>
    { op := ⟨dictHas.ref⟩,
      role := .typed [taking (.op ⟨Py.in_.ref⟩) [1, 0], taking (.op ⟨Py.notIn.ref⟩) [1, 0] (.negated "in")],
      meaning := strKeys }
  | .dictGet =>
    { op := ⟨dictGet.ref⟩, role := .typed [{ src := .op ⟨Py.getItem.ref⟩ }], meaning := strKeys,
      raising := some {
        total := ⟨dictGetTotal.ref⟩, domain := ⟨dictHas.ref⟩, raises := "KeyError",
        arg := .operand 1 } }
  | .dictGetTotal => { op := ⟨dictGetTotal.ref⟩, meaning := strKeys }
  | .dictGetOr =>
    { op := ⟨dictGetOr.ref⟩,
      role := .typed [{ src := .method "dict" "get" },
        { src := .method "dict" "get", args := some #[.operand 0, .operand 1, .none] }],
      meaning := strKeys }
  | .dictSet => { op := ⟨dictSet.ref⟩, role := .typed [{ src := .op ⟨Py.setItem.ref⟩ }], meaning := strKeys }
  | .dictNew => { op := ⟨dictNew.ref⟩, meaning := .exact }
  | .listNew => { op := ⟨listNew.ref⟩, role := .typed [{ src := .op ⟨Py.mkList.ref⟩ }], meaning := .exact }
  | .listAppend =>
    { op := ⟨listAppend.ref⟩, role := .typed [{ src := .method "list" "append", result := .none }],
      meaning := .exact }
  | .listLen => { op := ⟨listLen.ref⟩, role := .typed [{ src := .method "builtins" "len" }], meaning := .exact }
  | .listIter => { op := ⟨listIter.ref⟩, role := .typed [{ src := .op ⟨Py.getIter.ref⟩ }], meaning := .exact }
  | .listIndexValid => { op := ⟨listIndexValid.ref⟩, meaning := index }
  | .listGet =>
    { op := ⟨listGet.ref⟩, role := .typed [{ src := .op ⟨Py.getItem.ref⟩ }], meaning := index,
      raising := some {
        total := ⟨listGetTotal.ref⟩, domain := ⟨listIndexValid.ref⟩,
        raises := "IndexError", arg := .message "list index out of range" } }
  | .listGetTotal => { op := ⟨listGetTotal.ref⟩, meaning := index }
  | .listSet =>
    { op := ⟨listSet.ref⟩, role := .typed [{ src := .op ⟨Py.setItem.ref⟩ }], meaning := index,
      raising := some {
        total := ⟨listSetTotal.ref⟩, domain := ⟨listIndexValid.ref⟩,
        raises := "IndexError", arg := .message "list assignment index out of range" } }
  | .listSetTotal => { op := ⟨listSetTotal.ref⟩, meaning := index }
  | .tupleIndexValid => { op := ⟨tupleIndexValid.ref⟩, meaning := tupleIndex }
  | .tupleGet =>
    { op := ⟨tupleGet.ref⟩, role := .typed [{ src := .op ⟨Py.getItem.ref⟩ }], meaning := tupleIndex,
      raising := some {
        total := ⟨tupleGetTotal.ref⟩, domain := ⟨tupleIndexValid.ref⟩,
        raises := "IndexError", arg := .message "tuple index out of range" } }
  | .tupleGetTotal => { op := ⟨tupleGetTotal.ref⟩, meaning := tupleIndex }
  | .tupleNew =>
    { op := ⟨tupleNew.ref⟩, role := .typed [{ src := .op ⟨Py.mkTuple.ref⟩ }],
      meaning := .approx "an empty tuple's identity unspecified" }
  | .iterHasNext => { op := ⟨iterHasNext.ref⟩, meaning := exhausts }
  | .iterNext =>
    { op := ⟨iterNext.ref⟩, role := .typed [{ src := .op ⟨Py.next.ref⟩ }], meaning := exhausts,
      raising := some {
        total := ⟨iterNextTotal.ref⟩, domain := ⟨iterHasNext.ref⟩,
        onError := some ⟨iterExhaust.ref⟩, raises := "StopIteration", arg := .none } }
  | .iterNextTotal => { op := ⟨iterNextTotal.ref⟩, meaning := exhausts }
  | .iterExhaust => { op := ⟨iterExhaust.ref⟩, meaning := exhausts }
  | .listComp => { op := ⟨listComp.ref⟩, meaning := .exact }
  | .dictComp => { op := ⟨dictComp.ref⟩, meaning := .exact }
  | .compFor => { op := ⟨compFor.ref⟩, meaning := .exact }
  | .compIf => { op := ⟨Py.compIf.ref⟩, meaning := .exact }
  | .compAppend => { op := ⟨Py.compAppend.ref⟩, meaning := .exact }
  | .compStore => { op := ⟨compStore.ref⟩, meaning := .exact }
  | .newError =>
    { op := ⟨newError.ref⟩,
      role := .typed (newErrorClasses.map fun c => { src := .raised c, args := some #[.lit c, .operand 0] }),
      meaning := .exact s!"for the builtin exception classes {classList newErrorClasses}",
      classArgs := some { first := 0, classes := .among newErrorClasses false } }
  | .excMatch =>
    { op := ⟨excMatch.ref⟩,
      meaning := .approx s!"only for the builtin classes {classList excMatchClasses}; any other is refused",
      classArgs := some { first := 1, classes := .among excMatchClasses false } }
  | .pushExcInfo => { op := ⟨Py.pushExcInfo.ref⟩, meaning := .exact }
  | .popExcept => { op := ⟨Py.popExcept.ref⟩, meaning := .exact }
  | .pushPending => { op := ⟨Py.pushPending.ref⟩, meaning := .exact }
  | .completionNormal => { op := ⟨Py.Completion.completionNormal.ref⟩, meaning := tag }
  | .completionReturn => { op := ⟨Py.Completion.completionReturn.ref⟩, meaning := tag }
  | .completionRaise => { op := ⟨Py.Completion.completionRaise.ref⟩, meaning := tag }
  | .completionBreak => { op := ⟨Py.Completion.completionBreak.ref⟩, meaning := tag }
  | .completionContinue => { op := ⟨Py.Completion.completionContinue.ref⟩, meaning := tag }
  | .completionCase => { op := ⟨Py.Completion.case.ref⟩, meaning := tag }
  | .isInstanceObject => { op := ⟨isInstanceObject.ref⟩, meaning := predicates }
  | .instanceClass => { op := ⟨instanceClass.ref⟩, meaning := predicates }
  | .isClass => { op := ⟨isClass.ref⟩, meaning := predicates }
  | .isFresh => { op := ⟨isFresh.ref⟩, meaning := contractsOnly, admit := .only .ensures, executable := false }
  | .isInitialClass =>
    { op := ⟨isInitialClass.ref⟩, meaning := contractsOnly, admit := .only .requires, executable := false,
      classArgs := some { first := 0, rest := true, classes := .any } }
  | .strIsOneOf =>
    { op := ⟨Py.strIsOneOf.ref⟩, admit := .only .contracts,
      meaning := .exact "exactly a `str` with a literal's characters: stricter than `==`, for a contract" }
  | .listAll =>
    { op := ⟨listAll.ref⟩, admit := .only .contracts,
      meaning := .exact "the contract quantifier over a list's elements (every element, no \
        short-circuit); for a contract" }
  | .callCode =>
    { op := ⟨Base.callCode.ref⟩, meaning := .model "of an extern function: the model's contract and frame" }
  | .assert => { op := ⟨assert.ref⟩, meaning := .policy "a policy's obligation, and a helper's excluded arm" }

/-- The rows, in the ledger's order. -/
def rows : Array Row := Operation.all.map (·.row)

/-- The partial operations, each by its raising form. -/
def partials : Array (TOp × Partial) := rows.filterMap fun r => r.raising.map (r.op, ·)

/-- The operation of the environment name `n`, if a typed module may apply it: a scan, which the
kernel reduces, since a `Name`'s hash does not, in a module that imports the bodies of the rows
and of the operations' names (`StrataPythonTest/Dyn/PyCoreEnvKernelTest.lean`).  Compiled code
reads the hash map instead (`ofName?_eq_byName`, `PyCoreEnv/RowsProps.lean`). -/
def Operation.ofName? (n : Name) : Option Operation := Operation.all.find? (·.row.name == n)

/-- The operations by their environment names, built once. -/
private def byName : Std.HashMap Name Operation :=
  .ofList (Operation.all.toList.map fun o => (o.row.name, o))

/-- The operation of the environment name `n`, by the hash map. -/
def Operation.ofNameByName (n : Name) : Option Operation := byName[n]?

namespace Rows

/-- The downcast of a `py.Value` into `r`, if a row of `table` has one. -/
def downcast? (r : Rep) (table : Array Row := rows) : Option TOp :=
  (table.find? fun row => row.role matches .downcast && row.op.returns == .value r).map (·.op)

/-- Whether a fact of the database makes a value of `r`: a downcast into it exists.  A
parameter of another representation is what the output already holds. -/
def byFact (r : Rep) (table : Array Row := rows) : Bool := (downcast? r table).isSome

/-- The ledger: a table line per run of rows of one meaning, in the rows' order. -/
def ledger : String :=
  let line (run : List Row) : String :=
    let (kind, note) := (run.head?.map (·.meaning.columns)).getD ("", "")
    s!"| {", ".intercalate (run.map (s!"`{Build.nameText ·.name}`"))} | {kind} | {note} |"
  "\n".intercalate <| ["| Operation | Kind | Premise or note |", "|---|---|---|"] ++
    (rows.toList.splitBy (·.meaning == ·.meaning)).map line

end Rows

end

end StrataPython.Dyn.PyCoreEnv
