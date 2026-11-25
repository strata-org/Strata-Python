/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.Rows

set_option autoImplicit false

/-!
# What the rows must say

Whatever selects, casts or lowers a typed operation reads it off the rows (`PyCoreEnv/Rows.lean`),
a partial operation's included (`Row.raising`), and relies on them agreeing with the
declarations and with each other.  `Rows.problems` names every way they do not, each a
`Rows.Problem`, and `StrataPythonTest/Dyn/PyCoreEnvTest.lean` checks that it names none.  The
rows are a constant of the product, so this is their test's support: no consumer reads its
answers.

* every operation `PyCoreEnv` declares has a row, and no operation has two; each class a
  register or a reference holds is one `pyc.typeIs` names; the operands a row says name a class
  are strings;
* the row of a partial operation's raising form relates three declarations as a partial
  operation's forms do, and raises a class an `except` of a typed module can match
  (`Partial.check`);
* a typed form's operation with an error successor is a partial operation's raising form, no
  typed form applies a total form, and a row whose form bounds an operand's classes means a
  named approximation, since the bound is a premise (`Rows.declProblemsOf`);
* each typed form (`Rows.formProblemsOf`):
  * applies to some count of its source's operands, and accounts for each of them there, by
    taking it or by a literal it must be;
  * guards no operand no such source has, and takes its operation's parameters, with string
    constants only as strings and `None` only as a value;
  * bounds the classes only of an operand it takes as any value;
  * has a result that, adapted, is its source's;
* two forms of one source fit no one operand list unless they apply one operation to the same
  values there, an operand guarded to a literal taken as that literal;
* an injection takes one register or reference to `py.Value`, and a downcast a `py.Value`, and
  integers a reader supplies, to one, each a plain operation that changes no state; and each
  representation has at most one of each.
-/

namespace StrataPython.Dyn.PyCoreEnv

open Strata.Dyn

public section

/-- How many operands a source has where a form may apply: exactly `n`, or at least `n`. -/
inductive Rows.Arity where
  | exactly (n : Nat)
  | atLeast (n : Nat)
deriving BEq, Repr

namespace Rows.Arity

/-- The counts both allow, if any. -/
def meet : Arity → Arity → Option Arity
  | .exactly a, .exactly b => if a == b then some (.exactly a) else none
  | .exactly a, .atLeast b | .atLeast b, .exactly a => if a ≥ b then some (.exactly a) else none
  | .atLeast a, .atLeast b => some (.atLeast (max a b))

/-- The least count it allows. -/
def least : Arity → Nat
  | .exactly n | .atLeast n => n

/-- The counts, as a diagnostic says them. -/
def text : Arity → String
  | .exactly n => s!"{n}"
  | .atLeast n => s!"at least {n}"

end Rows.Arity

/-- What is wrong with a typed form. -/
inductive Rows.FormProblem where
  /-- It applies to `form` operands, which its source, of `source`, never has. -/
  | arity (source form : Arity)
  /-- Its operands are not its operation's parameters. -/
  | notParams
  /-- It takes an operand twice. -/
  | takenTwice
  /-- It drops the operand `index` without a literal it must be. -/
  | dropped (index : Nat)
  /-- It guards the operand `index`, which no source it applies to has. -/
  | guardRange (index : Nat)
  /-- It passes a string constant where its parameter is `param`, no string. -/
  | constant (param : Option Rep)
  /-- It passes `None` where its parameter is `param`, no Python value. -/
  | noneConstant (param : Option Rep)
  /-- It bounds the classes of the operand `index`, which it does not take as any value. -/
  | boundNotAny (index : Nat)
  /-- Its operation's result is no Python value. -/
  | notValue
  /-- It makes `None` of an operation whose result is a value. -/
  | noneOfValue
  /-- It negates what is not a `bool`. -/
  | negatesNonBool
  /-- Its source returns `Unit`, and its result, adapted, does not. -/
  | notUnit
deriving BEq, Repr

/-- A way the rows do not agree with the declarations or with each other. -/
inductive Rows.Problem where
  /-- `PyCoreEnv` declares the operation `op`, which has no row. -/
  | noRow (op : Name)
  /-- The operation `op` has `count` rows. -/
  | rows (op : Name) (count : Nat)
  /-- A form of a partial operation, `op`, has type parameters, a variadic operand or
  regions. -/
  | notPlain (op : Name)
  /-- The three forms of the partial operation raising in `raising` take different
  operands. -/
  | operandsDiffer (raising : Name)
  /-- The total form `total` returns other than its raising form `raising`. -/
  | resultDiffers (total raising : Name)
  /-- The domain `domain` is no test: it does not return a `Bool`, or it changes the state. -/
  | domainNotTest (domain : Name)
  /-- The total form `total` or the domain `domain` has successors. -/
  | formSuccessors (total domain : Name)
  /-- The raising form `raising` has other successors than one `err` receiving a
  `py.Value`. -/
  | raisingSuccessors (raising : Name)
  /-- The raising form `raising` has another effect than its total form's, at least
  `reads`. -/
  | raisingEffect (raising : Name)
  /-- The change `change` before the exception of `raising` is no change on a prefix of its
  operands. -/
  | changeShape (change raising : Name)
  /-- The exception's argument of `raising` is an operand that is no `String`. -/
  | argNotString (raising : Name)
  /-- `raising` raises `cls`, which no `except` of a typed module matches (`excMatchClasses`). -/
  | unmatchedRaise (raising : Name) (cls : String)
  /-- The partial operation of `raising` names the form `form`, which has no row. -/
  | formWithoutRow (raising form : Name)
  /-- A typed form applies `op`, which has successors and is no raising form: a reader would
  take it as total, erasing its source's error edge. -/
  | unlistedRaising (op : Name)
  /-- A typed form applies `op`, a total form: a reader would apply it with no dead edge. -/
  | totalTyped (op : Name)
  /-- A form of `op`'s row bounds an operand's classes, a premise its types do not carry, but its
  meaning is no named approximation, which the ledger lists as one. -/
  | boundNotApprox (op : Name)
  /-- The representation `rep` holds the class `cls`, which `pyc.typeIs` does not name. -/
  | unnamedClass (rep : Rep) (cls : String)
  /-- The row of `op` says operands name a class that are none of its string operands. -/
  | classArgs (op : Name)
  /-- The form of `src` applying `op` is wrong as `why` says. -/
  | form (op : Name) (src : Source) (why : FormProblem)
  /-- One operand list of `src` fits a form applying `op` and one applying `op'`, which do
  not apply one operation to the same values there. -/
  | overlap (op op' : Name) (src : Source)
  /-- `op` is an injection, but not a plain operation of one register or reference into
  `py.Value` that changes no state. -/
  | injectShape (op : Name)
  /-- `op` is a downcast, but not a plain operation of a `py.Value`, and integers, into a
  register or reference that changes no state. -/
  | downcastShape (op : Name)
  /-- `rep` has two injections. -/
  | twoInjections (rep : Rep)
  /-- `rep` has two downcasts. -/
  | twoDowncasts (rep : Rep)
deriving BEq, Repr

/-- The form problem, as a diagnostic says it. -/
def Rows.FormProblem.text : Rows.FormProblem → String
  | .arity s f => s!"it applies to {f.text} operands, where its source has {s.text}"
  | .notParams => "its operands are not its parameters"
  | .takenTwice => "an operand taken twice"
  | .dropped i => s!"drops operand {i} without a literal it must be"
  | .guardRange i => s!"guards operand {i}, which no source it applies to has"
  | .constant r => s!"a string constant where its parameter is {param r}"
  | .noneConstant r => s!"None where its parameter is {param r}"
  | .boundNotAny i => s!"bounds the classes of operand {i}, which it does not take as any value"
  | .notValue => "its operation's result is no Python value"
  | .noneOfValue => "makes `None` of an operation whose result is a value"
  | .negatesNonBool => "negates what is not a bool"
  | .notUnit => "its source returns Unit, and its result, adapted, does not"
where param (r : Option Rep) : String := (r.map (reprStr ·)).getD "no Python value"

/-- The problem, as a diagnostic says it. -/
def Rows.Problem.text : Rows.Problem → String
  | .noRow n => s!"{t n}: has no row"
  | .rows n k => s!"{t n}: has {k} rows"
  | .notPlain n => s!"{t n}: has type parameters, a variadic or regions"
  | .operandsDiffer n => s!"{t n}: the three forms take different operands"
  | .resultDiffers n r => s!"{t n}: returns other than {t r}"
  | .domainNotTest n => s!"{t n}: is no test, a Bool that changes no state"
  | .formSuccessors n d => s!"{t n}, {t d}: have successors"
  | .raisingSuccessors n => s!"{t n}: its successors are not one err receiving a py.Value"
  | .raisingEffect n => s!"{t n}: its effect is not its total form's, at least reads"
  | .changeShape n r => s!"{t n}: is not a change on a prefix of {t r}'s operands"
  | .argNotString n => s!"{t n}: its exception's argument is no String operand"
  | .unmatchedRaise n c => s!"{t n}: raises {c}, which no except of a typed module matches"
  | .formWithoutRow n f => s!"{t n}: its partial operation names {t f}, which has no row"
  | .unlistedRaising n => s!"{t n}: a typed form's operation with successors, and no raising form"
  | .totalTyped n => s!"{t n}: a total form, which a typed form applies"
  | .boundNotApprox n => s!"{t n}: bounds an operand's classes, but means no named approximation"
  | .unnamedClass r c => s!"{reprStr r}: holds the class {c}, which pyc.typeIs does not name"
  | .classArgs n => s!"{t n}: the operands its row says name a class are not its strings"
  | .form n src why => s!"{t n} of {src.text}: {why.text}"
  | .overlap n n' src => s!"{t n} and {t n'} of {src.text}: one operand list fits both"
  | .injectShape n => s!"{t n}: an injection, but not a plain one of a register or reference into py.Value"
  | .downcastShape n => s!"{t n}: a downcast, but not a plain one of a py.Value into a register or reference"
  | .twoInjections r => s!"two injections of {reprStr r}"
  | .twoDowncasts r => s!"two downcasts into {reprStr r}"
where t := Build.nameText

open Rows (Problem)

/-- Whether `o` has no type parameters, variadic operands, regions or successors, and changes no
state. -/
private def TOp.plainTest (o : TOp) : Bool :=
  let s := o.isig
  s.typeParams.isEmpty && s.variadic.isNone && s.regions.isEmpty && s.succs.isEmpty &&
    (s.effect == .pure || s.effect == .reads)

/-- Whether `p` makes `raising` the raising form of a partial operation: three instructions
without type parameters, variadic operands or regions; the raising and the total form on the
same operands, the domain on a prefix of them; the total form and the domain without
successors, the domain returning `Bool`, `pure` or `reads`; the raising form with the total
form's result and one successor `err` that receives a `py.Value`; the total form `pure`,
`reads` or `writes`, the raising form `reads`, or `writes` if the total form is, since its
exception reads the exception being handled; a change before the exception, if any, on a prefix
of the operands, without a result or successors; an exception's argument that is an operand
names one of type `String`; and the class raised is one an `except` of a typed module matches.
Operands correspond by position: a domain applies to a prefix of the raising form's operands,
whatever their names. -/
def Partial.check (raising : TOp) (p : Partial) : Except Problem Unit := do
  let plain (o : TOp) : Except Problem Unit := do
    let s := o.isig
    unless s.typeParams.isEmpty && s.variadic.isNone && s.regions.isEmpty do
      throw (.notPlain o.ref.name)
  let args (o : TOp) := o.isig.argTypes.map (·.type.toRaw)
  let ret (o : TOp) := o.isig.returnType.map (·.toRaw)
  let raw (t : TypeExpr env) := t.toRaw
  let (r, total, domain) := (raising.ref.name, p.total.ref.name, p.domain.ref.name)
  plain raising; plain p.total; plain p.domain
  unless args p.total == args raising &&
      args p.domain == (args raising).extract 0 (args p.domain).size do
    throw (.operandsDiffer r)
  unless ret p.total == ret raising do throw (.resultDiffers total r)
  unless p.total.isig.succs.isEmpty && p.domain.isig.succs.isEmpty do
    throw (.formSuccessors total domain)
  unless ret p.domain == some (raw Base.Bool) && p.domain.plainTest do throw (.domainNotTest domain)
  unless raising.isig.succs.map (fun s => (s.name, s.type.map (·.toRaw))) ==
      #[("err", #[raw Py.Value])] do
    throw (.raisingSuccessors r)
  let expected : Option Effect := match p.total.isig.effect with
    | .pure | .reads => some .reads
    | .writes => some .writes
    | .calls => none
  unless expected == some raising.isig.effect do throw (.raisingEffect r)
  if let some e := p.onError then
    plain e
    unless args e == (args raising).extract 0 (args e).size &&
        ret e == some (raw Base.Unit) && e.isig.succs.isEmpty do
      throw (.changeShape e.ref.name r)
  if let .operand i := p.arg then
    unless (args raising)[i]? == some (raw Base.String) do throw (.argNotString r)
  unless excMatchClasses.contains p.raises do throw (.unmatchedRaise r p.raises)

namespace Rows

/-- What is wrong with `table` against `PyCoreEnv`'s declarations: an operation `PyCoreEnv`
declares, any of its names but a type, without a row; an operation with two rows; a row of a
raising form whose partial operation is wrong (`Partial.check`) or names a form without a row; a
typed form's operation with an
error successor that is no raising form; a total form that a typed form applies; a class a
register or a reference holds that is not one of `classes`, those `pyc.typeIs` names; a row
whose class operands are not strings; and a bounded row (`Row.bounded`) whose meaning is no named
approximation. -/
def declProblemsOf (table : Array Row) (classes : List String := typeIsClasses) :
    Array Problem :=
  let names := table.map (·.name)
  let ps := table.filterMap fun r => r.raising.map (r.op, ·)
  let totals := ps.map (·.2.total.ref.name)
  let typed := table.filter (·.role matches .typed _)
  -- The operand `first` is a string, and if `rest`, so is every later one, the variadic's
  -- included.
  let classOperands (r : Row) : Bool := match r.classArgs with
    | none => true
    | some c =>
      let str (i : Nat) := r.op.param? i == some (some .str)
      str c.first && (!c.rest ||
        ((List.range' c.first (r.op.isig.argTypes.size - c.first)).all str &&
          r.op.isig.variadic.all fun _ => str (max c.first r.op.isig.argTypes.size)))
  let forms (p : Partial) : List TOp := [p.total, p.domain] ++ p.onError.toList
  (PyCoreEnv.names.toArray.filter fun n =>
      !(Py.nameSet.contains n || (env.typeOf? n).isSome || names.contains n)).map .noRow
    ++ names.zipIdx.filterMap (fun (n, i) =>
      let k := (names.filter (· == n)).size
      if k > 1 && !(names.extract 0 i).contains n then some (.rows n k) else none)
    ++ ps.filterMap (fun (o, p) => match p.check o with | .error e => some e | .ok () => none)
    ++ ps.flatMap (fun (o, p) => ((forms p).filter (!names.contains ·.ref.name)).toArray.map
      (.formWithoutRow o.ref.name ·.ref.name))
    ++ typed.filterMap (fun r =>
      if r.op.isig.succs.isEmpty || r.raising.isSome then none else some (.unlistedRaising r.name))
    ++ typed.filterMap (fun r => if totals.contains r.name then some (.totalTyped r.name) else none)
    ++ Rep.all.toArray.filterMap (fun r =>
      r.cls?.bind fun c => if classes.contains c then none else some (.unnamedClass r c))
    ++ (table.filter (!classOperands ·)).map (.classArgs ·.name)
    ++ (table.filter fun r => r.bounded && !(r.meaning matches .approx _)).map (.boundNotApprox ·.name)

/-- What a form asks of one of the source's operands, for telling forms apart: any value, a
value of a representation, a literal, or a value of classes among some, not exactly one a
representation holds (`Form.within`). -/
private inductive Asks where
  | any
  | rep (r : Rep)
  | lit (l : Lit)
  | within (classes : List String)

/-- Whether one operand can meet both: a literal `None` is no register or reference, but of
`NoneType`; a string literal is a `str`, which a bound admitting `str` admits too, since a
literal guard reads the instruction and a bound the database, whose view may be coarser.  A
bounded operand meets no operand a form takes in a representation: the selection by a bound
excludes a view of exactly one class a representation holds. -/
private def Asks.meets : Asks → Asks → Bool
  | .any, _ | _, .any => true
  | .rep r, .rep r' => r == r'
  | .lit l, .lit l' => l == l'
  | .lit .none, .rep _ | .rep _, .lit .none => false
  | .lit (.str _), .rep r | .rep r, .lit (.str _) => r == .str
  | .within _, .rep _ | .rep _, .within _ => false
  | .within cs, .lit (.str _) | .lit (.str _), .within cs => cs.contains "str"
  | .within cs, .lit .none | .lit .none, .within cs => cs.contains "NoneType"
  | .within cs, .within cs' => cs.any cs'.contains

/-- What the form `(o, f)` asks of each operand of a source of `n`, by `table`'s downcasts. -/
private def asks (table : Array Row) (o : TOp) (f : Form) (n : Nat) : Array Asks :=
  let ks := f.taken n
  let ps := o.params ks.size
  (List.range n).toArray.map fun i =>
    match f.guards.find? (·.1 == i), f.within.find? (·.1 == i) with
    | some (_, l), _ => .lit l
    | none, some (_, cs) => .within cs
    | none, none => match (ks.findIdx? (· == .operand i)).bind (ps[·]?) with
      -- What no downcast makes, a reader takes as it is.
      | some (some r) => if byFact r table then .rep r else .any
      | _ => .any

/-- How many operands the source of `f` has: as its signature fixes them, at least its fixed
ones for a variadic `Py` operation, any number for a call. -/
private def sourceArity (f : Form) : Arity := match f.src with
  | .op s => if s.isig.variadic.isSome then .atLeast s.isig.argTypes.size else .exactly s.isig.argTypes.size
  | _ => .atLeast 0

/-- How many operands the form `(o, f)` takes of its source, its guards aside: as many as it
projects, or, where it passes all, as its operation's parameters take. -/
private def takesArity (o : TOp) (f : Form) : Arity := match f.arity? with
  | some k => .exactly k
  | none => if o.isig.variadic.isSome then .atLeast o.isig.argTypes.size else .exactly o.isig.argTypes.size

/-- How many operands a source has where the form `(o, f)` may apply, its guards aside, if it
may apply at all. -/
private def arityOf (o : TOp) (f : Form) : Option Arity := (sourceArity f).meet (takesArity o f)

/-- How many operands a source has where the form `(o, f)` applies: `arityOf`, and as many as
its guards and bounds name. -/
private def applies (o : TOp) (f : Form) : Option Arity :=
  (arityOf o f).bind (·.meet (.atLeast
    ((f.guards.map Prod.fst ++ f.within.map Prod.fst).map (· + 1) |>.foldl max 0)))

/-- Whether two forms of one operation apply it to the same values wherever both fit: at each
parameter the same operand or constant, an operand either form guards to a literal taken as that
literal, since where both fit it is one (`x is None` and `None is x`, on `None is None`;
`get(d, k, v)` and `get(d, k, None)` with `v` guarded to be `None`). -/
private def agree (f f' : Form) (n : Nat) : Bool :=
  let (ks, ks') := (f.taken n, f'.taken n)
  let value : FormArg → FormArg
    | .operand i => match (((f.guards ++ f'.guards).find? (·.1 == i)).map (·.2) : Option Lit) with
      | some .none => .none
      | some (.str s) => .lit s
      | none => .operand i
    | a => a
  f.result == f'.result && ks.size == ks'.size && (ks.zip ks').all fun (a, b) => value a == value b

/-- What is wrong with the form `f` applying `o`: it applies to no count of its source's operands
(`arityOf`), or does not account for them where it applies (one it neither takes nor guards, one
taken twice, one guarded that no source it applies to has), its operands are not its
operation's parameters, its adapter does not fit its operation's result, it passes a string
constant where a parameter is not a string or `None` where it is not a value, or it bounds the
classes of an operand it does not take as any value. -/
private def formProblems (o : TOp) (f : Form) : Array FormProblem :=
  let n := ((applies o f).map (·.least)).getD o.isig.argTypes.size
  let ks := f.taken n
  let ps := o.params ks.size
  let taken := ks.filterMap fun | .operand i => some i | _ => none
  -- A `Py` operation whose result is `Unit` (a store) has the typed one's; any other source's
  -- result is a Python value.
  let srcUnit : Bool := match f.src with
    | .op s => s.returns == .unit
    | _ => false
  let arity : Option FormProblem :=
    if (arityOf o f).isSome then none else some (.arity (sourceArity f) (takesArity o f))
  let result : Option FormProblem :=
    if srcUnit then (if f.result == .same && o.returns == .unit then none else some .notUnit)
    else match f.result, o.returns with
      | .none, .unit | .negated _, .value .bool | .same, .value _ => none
      | .same, _ => some .notValue
      | .none, _ => some .noneOfValue
      | .negated _, _ => some .negatesNonBool
  arity.toArray
    ++ (if ks.size == ps.size then #[] else #[.notParams])
    ++ (if taken.toList.Nodup then #[] else #[.takenTwice])
    -- Where it applies to no count, no operand is dropped.
    ++ (if (applies o f).isNone then #[] else
      ((List.range n).toArray.filter fun i => !(taken.contains i || f.guards.any (·.1 == i))).map .dropped)
    ++ (match arityOf o f with
      | some a => (f.guards.filter fun (i, _) => (a.meet (.atLeast (i + 1))).isNone).map (.guardRange ·.1)
      | none => #[])
    ++ ((ks.zip ps).filterMap fun (k, r) => match k with
      | .lit _ => if r != some .str then some (.constant r) else none
      | .none => if r != some .val then some (.noneConstant r) else none
      | .operand _ => none)
    ++ (f.within.filterMap fun (i, _) =>
      if (ks.zip ps).contains (.operand i, some .val) && !f.guards.any (·.1 == i) then none
      else some (.boundNotAny i))
    ++ result.toArray

/-- The representation `o` injects, if it is an injection's shape: a plain operation, changing
no state, of one register or reference to `py.Value`. -/
private def injected (o : TOp) : Option Rep := match o.params 1, o.returns with
  | #[some r], .value Rep.val => if o.plainTest && r != .val then some r else none
  | _, _ => none

/-- The representation `o` downcasts into, if it is a downcast's shape: a plain operation,
changing no state, of a `py.Value` and integers a reader supplies (a tuple's length) to a register
or reference. -/
private def downcastTo (o : TOp) : Option Rep :=
  let ps := o.params o.isig.argTypes.size
  match ps[0]?, o.returns with
  | some (some Rep.val), .value r =>
    if o.plainTest && r != .val && (ps.extract 1).all (· == some .int) then some r else none
  | _, _ => none

/-- What is wrong with the forms and the coercions of `table`: each form's problems
(`formProblems`); two forms of one source that one source's operands can both fit, unless they
apply one operation to the same values there (`agree`); an injection or a downcast not of its
shape (`injected`, `downcastTo`); a representation with two injections or two downcasts. -/
def formProblemsOf (table : Array Row) : Array Problem :=
  let all := table.flatMap fun row => match row.role with
    | .typed fs => fs.toArray.map (row.op, ·)
    | _ => #[]
  let overlaps := all.zipIdx.flatMap fun ((o, f), i) =>
    (all.extract (i + 1) all.size).filterMap fun (o', f') => do
      guard (f.src == f'.src)
      -- One source's operands are as many as both forms apply to, if any count is.
      let n ← ((applies o f).bind fun a => (applies o' f').bind a.meet).map (·.least)
      let both := (asks table o f n).zip (asks table o' f' n)
      guard (both.all (fun (a, b) => a.meets b) && !(o.ref.name == o'.ref.name && agree f f' n))
      return .overlap o.ref.name o'.ref.name f.src
  let shapes := table.filterMap fun row => match row.role with
    | .inject => if (injected row.op).isNone then some (.injectShape row.name) else none
    | .downcast => if (downcastTo row.op).isNone then some (.downcastShape row.name) else none
    | _ => none
  let count (role : Role → Bool) (rep : TOp → Option Rep) (r : Rep) : Nat :=
    (table.filter fun row => role row.role && rep row.op == some r).size
  all.flatMap (fun (o, f) => (formProblems o f).map (.form o.ref.name f.src))
    ++ overlaps ++ shapes
    ++ Rep.all.toArray.flatMap fun r =>
      (if count (· matches .inject) injected r > 1 then #[.twoInjections r] else #[]) ++
        (if count (· matches .downcast) downcastTo r > 1 then #[.twoDowncasts r] else #[])

/-- Everything wrong with the rows. -/
def problems : Array Problem := declProblemsOf rows ++ formProblemsOf rows

end Rows

end

end StrataPython.Dyn.PyCoreEnv
