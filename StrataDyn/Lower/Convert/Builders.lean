/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Types
public import StrataDyn.Util.Seen
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Core expressions and commands, as the conversion writes them

Every Core expression and command the conversion emits is built here.  Core's checker annotates
every operator at the instance of its type its operands and its position fix, and every free
variable at its sort; the conversion writes those annotations itself, so that the program it
returns is the one the checker would return, and the checker is only a gate.

An annotated expression has its type by Strata's checker of annotated expressions
(`LExpr.typeCheck`, which agrees with the annotated typing `LExpr.HasTypeA`).  An operator is
annotated where it is applied, at the arrow from the sorts it takes to the sort it gives: an
operator of fixed sorts at those (`applySorted`), any other at its operands' sorts and the site's
(`applyOperands`).  No scheme is consulted: the Dyn sorts fix every instance, and Core's checker,
which instantiates the schemes, is the gate.  A variable is annotated at the sort the emitter's
scope gives it (`TypedVar`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-! ## The fold -/


/-- A Core expression. -/
abbrev Expr := Core.Expression.Expr

/-- An expression's hash, structural and metadata aside (`LExpr.hashExpr`): equal expressions hash
alike. -/
instance : Hashable Expr := ⟨Lambda.LExpr.hashExpr⟩

/-- A Core command. -/
abbrev Cmd := Core.Command

def md : Imperative.MetaData Core.Expression := #[]

/-- The source location of every expression Convert writes: nothing in a Dyn module carries
one through to here yet. -/
abbrev dynLoc : _root_.ExprSourceLoc := _root_.ExprSourceLoc.synthesized "dyn"

def ident (s : String) : Core.CoreIdent := ⟨s, ()⟩


/-- An application of `f` to `args`, left to right. -/
def mkApp (f : Expr) (args : List Expr) : Expr := args.foldl (.app dynLoc · ·) f

/-! ## Applications -/

/-- The type of a function of the inputs `ins` and the output `out`. -/
def arrows (ins : List LMonoTy) (out : LMonoTy) : LMonoTy := ins.foldr LMonoTy.arrow out

/-- **The type of an expression, read off its annotations**: an operator's or variable's
annotation, a constant's type, an application's codomain, a conditional's branch.  It is the type
`LExpr.typeCheck` gives wherever it gives one, but checks nothing, so it reads an application
spine and not the arguments' trees again, as each application the builders make would. -/
def typeOf? (ctx : List LMonoTy) : Expr → Option LMonoTy
  | .const _ c => some c.ty
  | .op _ _ ty | .fvar _ _ ty => ty
  | .bvar _ i => ctx[i]?
  | .abs _ _ (some aty) body => (typeOf? (aty :: ctx) body).map (LMonoTy.arrow aty)
  | .abs _ _ none _ => none
  | .quant .. | .eq .. => some .bool
  | .app _ fn _ => (typeOf? ctx fn).bind fun t => t.isArrow.map (·.2)
  | .ite _ _ t _ => typeOf? ctx t

/-- **The function `name` applied to `args` at the sorts it takes and gives**: annotated at the
arrow from `ins` to `out`. -/
def applySorted (name : String) (ins : List LMonoTy) (out : LMonoTy) (args : List Expr) : Expr :=
  mkApp (.op dynLoc (ident name) (some (arrows ins out))) args

/-- **The function `name` applied to `args` at the result sort `τ`**, annotated at the arrow from
the sorts the arguments' annotations give to `τ`. -/
def applyOperands (name : String) (args : List Expr) (τ : LMonoTy) : Expr :=
  mkApp (.op dynLoc (ident name) ((args.mapM (typeOf? [])).map (arrows · τ))) args

/-- **A trigger group of the one trigger `e`**, at Core's sort of trigger groups. -/
def triggerGroup (e : Expr) : Expr :=
  applyOperands "TriggerGroup.addTrigger"
    [e, applySorted "TriggerGroup.empty" [] (.tcons "TriggerGroup" []) []] (.tcons "TriggerGroup" [])

/-- **The triggers of the groups `gs`**, in order, at Core's sort of triggers. -/
def triggersOf (gs : List Expr) : Expr :=
  gs.foldr (init := applySorted "Triggers.empty" [] (.tcons "Triggers" []) []) fun g rest =>
    applySorted "Triggers.addGroup" [.tcons "TriggerGroup" [], .tcons "Triggers" []]
      (.tcons "Triggers" []) [g, rest]

/-- **A variable the emitter reads, at its Core sort**, as the emitter's scope gives it. -/
structure TypedVar where
  /-- Its Core name. -/
  name : String
  /-- Its Core sort. -/
  ty : LMonoTy
  deriving DecidableEq, Repr, Inhabited

/-- A variable, annotated at its sort. -/
def var (v : TypedVar) : Expr := .fvar dynLoc (ident v.name) (some v.ty)

/-- The value of a variable at the call, `old v`, at its sort. -/
def atCallVar (v : TypedVar) : Expr := .fvar dynLoc (Core.CoreIdent.mkOld v.name) (some v.ty)

/-- `e` with the variable `v` bound by the innermost binder. -/
def closeVar (v : TypedVar) (e : Expr) : Expr := LExpr.varClose 0 (ident v.name, some v.ty) e


def intLit (n : Int) : Expr := .intConst dynLoc n

def boolLit (b : Bool) : Expr := .boolConst dynLoc b

def coreTy (t : TypeExpr env) : Core.Expression.Ty := .forAll [] (coreType t)

def initCmd (x : String) (t : TypeExpr env) (e : Imperative.ExprOrNondet Core.Expression) :
    Cmd :=
  .cmd (.init (ident x) (coreTy t) e md)

def setCmd (x : String) (e : Imperative.ExprOrNondet Core.Expression) : Cmd :=
  .cmd (.set (ident x) e md)

def assertCmd (label : String) (c : Expr) : Cmd := .cmd (.assert label c md)

def assumeCmd (label : String) (c : Expr) : Cmd := .cmd (.assume label c md)

/-- The command of the role `r` labelled `label`, of the condition `c`. -/
def CmdRole.cmd : CmdRole → String → Expr → Cmd
  | .asserts _, label, c => assertCmd label c
  | .assumes _, label, c | .marks, label, c => assumeCmd label c

/-- A command with the metadata `md`. -/
def withMetaData (md : Imperative.MetaData Core.Expression) : Cmd → Cmd
  | .cmd (.init x t e _) => .cmd (.init x t e md)
  | .cmd (.set x e _) => .cmd (.set x e md)
  | .cmd (.assert l e _) => .cmd (.assert l e md)
  | .cmd (.assume l e _) => .cmd (.assume l e md)
  | .cmd (.cover l e _) => .cmd (.cover l e md)
  | .call f tyArgs args _ => .call f tyArgs args md

/-- A transfer with the metadata `md`. -/
def transferWithMetaData (md : Imperative.MetaData Core.Expression) :
    Imperative.TransferCmd String Core.Expression →
      Imperative.TransferCmd String Core.Expression
  | .condGoto p t f _ => .condGoto p t f md
  | .nondetGoto t f _ => .nondetGoto t f md
  | .finish _ => .finish md

/-- The constant map of the value `d`, at the map sort `τ`, which fixes its key sort. -/
def mapConst (d : Expr) (τ : LMonoTy) : Expr := applyOperands "mapConst" [d] τ

def andE (a b : Expr) : Expr := applySorted "Bool.And" [.bool, .bool] .bool [a, b]

def leE (a b : Expr) : Expr := applySorted "Int.Le" [.int, .int] .bool [a, b]

def ltE (a b : Expr) : Expr := applySorted "Int.Lt" [.int, .int] .bool [a, b]

def notE (a : Expr) : Expr := applySorted "Bool.Not" [.bool] .bool [a]

/-- `!a`, of a literal the other literal, of a negation what it negates. -/
def neg (a : Expr) : Expr :=
  if a == boolLit true then boolLit false else if a == boolLit false then boolLit true else
  match a with
  | .app _ (.op _ f _) b => if f.name == "Bool.Not" then b else notE a
  | _ => notE a

def orE (a b : Expr) : Expr := applySorted "Bool.Or" [.bool, .bool] .bool [a, b]


/-- `a && b`, less an operand that is a literal or the other one. -/
def conj (a b : Expr) : Expr :=
  if a == boolLit true || a == b then b else if b == boolLit true then a
  else if a == boolLit false || b == boolLit false then boolLit false else andE a b

/-- `a || b`, less an operand that is a literal or the other one. -/
def disj (a b : Expr) : Expr :=
  if a == boolLit false || a == b then b else if b == boolLit false then a
  else if a == boolLit true || b == boolLit true then boolLit true else orE a b

/-- `a ==> b`, less a premise that is a literal or the conclusion, or a conclusion `true`. -/
def implies (a b : Expr) : Expr :=
  if a == boolLit true then b
  else if a == boolLit false || a == b || b == boolLit true then boolLit true
  else applySorted "Bool.Implies" [.bool, .bool] .bool [a, b]

/-- The condition that is `a` where `c` holds and `b` where it does not:
`if c then a else b`, or `c` joined to the other arm when an arm is a literal. -/
def choice (c a b : Expr) : Expr :=
  if a == b then a
  else if a == boolLit true then disj c b
  else if a == boolLit false then conj (notE c) b
  else if b == boolLit true then disj (notE c) a
  else if b == boolLit false then conj c a
  else .ite dynLoc c a b

/-- The Core tester of `c`. -/
def tester (c : Core.Constructor) : String := CoreTypes.testerName c.datatype c.name

/-- The Core destructor of the field `f`, Core's unsafe one, which has no precondition: Core
names it by the datatype and the field, and a suffix.  Every guard of a selector is the
conversion's to state: an assertion where a command reads it, or what an expression needs or
the path decides, so Core has none to check of its own. -/
def destructor (f : Core.Field) : String :=
  CoreTypes.typeName f.ctor.datatype ++ destructorSeparator ++
    CoreTypes.fieldName f.ctor.name (f.ctor.fields[f.index]?.getD "") ++
    Lambda.unsafeDestructorSuffix

end Convert

end

end Strata.Dyn
