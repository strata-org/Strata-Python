/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.PythonDialect

/-! # A total walk over the Python AST

`nodes` lists every statement and expression of a module, each before the nodes inside it, by a
total walk that enters every field that holds a statement or an expression.
`StrataPythonTestExtra/AdmissionWalkTest.lean` checks it against CPython's `ast.walk`. The walk is
generic in the AST's annotation type, so that other readers of the AST can share it.
-/

namespace StrataPython.AstWalk

open StrataDDM (Ann)

public section

variable {α : Type}

/-- A statement or an expression of a module. -/
inductive Node (α : Type) where
  | stmt (s : stmt α)
  | expr (e : expr α)
  deriving Inhabited

/-- An annotated value is smaller than its annotation wrapper. -/
private theorem ann_sizeOf_val {β γ : Type} [SizeOf β] [SizeOf γ] (a : Ann β γ) :
    sizeOf a.val < sizeOf a := by
  cases a; simp; omega

/-- An element of an annotated array is smaller than the array. -/
theorem ann_mem_sizeOf {β γ : Type} [SizeOf β] [SizeOf γ] {x : β} {a : Ann (Array β) γ}
    (h : x ∈ a.val) : sizeOf x < sizeOf a :=
  Nat.lt_trans (Array.sizeOf_lt_of_mem h) (ann_sizeOf_val a)

/-- The value of an annotated option is smaller than the option. -/
theorem ann_some_sizeOf {β γ : Type} [SizeOf β] [SizeOf γ] {x : β} {a : Ann (Option β) γ}
    (h : a.val = some x) : sizeOf x < sizeOf a := by
  have hlt := ann_sizeOf_val a
  rw [h] at hlt
  simp at hlt
  omega

/-- Proves that a walk's recursive call is on a smaller node. -/
scoped macro "walk_decreasing" : tactic => `(tactic| (simp_wf <;> first
  | omega
  | (have := ann_mem_sizeOf ‹_ ∈ _›; omega)
  | (have := ann_some_sizeOf ‹_ = some _›; omega)))

mutual

def walkStmts (acc : Array (Node α)) (ss : Ann (Array (stmt α)) α) :
    Array (Node α) :=
  ss.val.attach.foldl (fun acc ⟨s, _⟩ => walkStmt acc s) acc
termination_by sizeOf ss
decreasing_by walk_decreasing

def walkExprs (acc : Array (Node α)) (es : Ann (Array (expr α)) α) :
    Array (Node α) :=
  es.val.attach.foldl (fun acc ⟨e, _⟩ => walkExpr acc e) acc
termination_by sizeOf es
decreasing_by walk_decreasing

def walkOptExpr (acc : Array (Node α)) (o : Ann (Option (expr α)) α) :
    Array (Node α) :=
  match _h : o.val with
  | some e => walkExpr acc e
  | none => acc
termination_by sizeOf o
decreasing_by walk_decreasing

def walkStmt (acc : Array (Node α)) (s : stmt α) : Array (Node α) :=
  let acc := acc.push (.stmt s)
  match s with
  | .FunctionDef _ _ args body decos ret _ tps
  | .AsyncFunctionDef _ _ args body decos ret _ tps =>
    walkStmts (walkOptExpr (walkArguments (walkTypeParams (walkExprs acc decos) tps) args) ret)
      body
  | .ClassDef _ _ bases kws body decos tps =>
    walkStmts (walkKeywords (walkExprs (walkTypeParams (walkExprs acc decos) tps) bases) kws) body
  | .Return _ v => walkOptExpr acc v
  | .Delete _ ts => walkExprs acc ts
  | .Assign _ ts v _ => walkExpr (walkExprs acc ts) v
  | .TypeAlias _ n tps v => walkExpr (walkTypeParams (walkExpr acc n) tps) v
  | .AugAssign _ t _ v => walkExpr (walkExpr acc t) v
  | .AnnAssign _ t a v _ => walkOptExpr (walkExpr (walkExpr acc t) a) v
  | .For _ t it body orelse _ | .AsyncFor _ t it body orelse _ =>
    walkStmts (walkStmts (walkExpr (walkExpr acc t) it) body) orelse
  | .While _ c body orelse | .If _ c body orelse =>
    walkStmts (walkStmts (walkExpr acc c) body) orelse
  | .With _ items body _ | .AsyncWith _ items body _ => walkStmts (walkWithitems acc items) body
  | .Match _ subject cases => walkMatchCases (walkExpr acc subject) cases
  | .Raise _ exc cause => walkOptExpr (walkOptExpr acc exc) cause
  | .Try _ body handlers orelse final | .TryStar _ body handlers orelse final =>
    walkStmts (walkStmts (walkHandlers (walkStmts acc body) handlers) orelse) final
  | .Assert _ c msg => walkOptExpr (walkExpr acc c) msg
  | .Expr _ e => walkExpr acc e
  | .Import .. | .ImportFrom .. | .Global .. | .Nonlocal .. | .Pass _ | .Break _
  | .Continue _ => acc
termination_by sizeOf s
decreasing_by all_goals walk_decreasing

def walkExpr (acc : Array (Node α)) (e : expr α) : Array (Node α) :=
  let acc := acc.push (.expr e)
  match e with
  | .BoolOp _ _ vs => walkExprs acc vs
  | .NamedExpr _ t v => walkExpr (walkExpr acc t) v
  | .BinOp _ l _ r => walkExpr (walkExpr acc l) r
  | .UnaryOp _ _ v => walkExpr acc v
  | .Lambda _ args body => walkExpr (walkArguments acc args) body
  | .IfExp _ c t f => walkExpr (walkExpr (walkExpr acc c) t) f
  | .Dict _ ks vs => walkExprs (walkOptExprs acc ks) vs
  | .Set _ es | .JoinedStr _ es | .TemplateStr _ es => walkExprs acc es
  | .ListComp _ elt gens | .SetComp _ elt gens | .GeneratorExp _ elt gens =>
    walkComprehensions (walkExpr acc elt) gens
  | .DictComp _ k v gens => walkComprehensions (walkExpr (walkExpr acc k) v) gens
  | .Await _ v | .YieldFrom _ v => walkExpr acc v
  | .Yield _ v => walkOptExpr acc v
  | .Compare _ l _ rs => walkExprs (walkExpr acc l) rs
  | .Call _ f args kws => walkKeywords (walkExprs (walkExpr acc f) args) kws
  | .FormattedValue _ v _ spec | .Interpolation _ v _ _ spec => walkOptExpr (walkExpr acc v) spec
  | .Attribute _ v _ _ | .Starred _ v _ => walkExpr acc v
  | .Subscript _ v i _ => walkExpr (walkExpr acc v) i
  | .List _ es _ | .Tuple _ es _ => walkExprs acc es
  | .Slice _ lo hi step => walkOptExpr (walkOptExpr (walkOptExpr acc lo) hi) step
  | .Constant .. | .Name .. => acc
termination_by sizeOf e
decreasing_by all_goals walk_decreasing

def walkOptExprs (acc : Array (Node α)) (os : Ann (Array (opt_expr α)) α) :
    Array (Node α) :=
  os.val.attach.foldl (fun acc ⟨o, _⟩ =>
    match o with
    | .some_expr _ e => walkExpr acc e
    | .missing_expr _ => acc) acc
termination_by sizeOf os
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

def walkKeywords (acc : Array (Node α)) (ks : Ann (Array (keyword α)) α) :
    Array (Node α) :=
  ks.val.attach.foldl (fun acc ⟨k, _⟩ =>
    match k with
    | .mk_keyword _ _ v => walkExpr acc v) acc
termination_by sizeOf ks
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

def walkArg (acc : Array (Node α)) (a : arg α) : Array (Node α) :=
  match a with
  | .mk_arg _ _ ann _ => walkOptExpr acc ann
termination_by sizeOf a
decreasing_by walk_decreasing

def walkArgs (acc : Array (Node α)) (as : Ann (Array (arg α)) α) : Array (Node α) :=
  as.val.attach.foldl (fun acc ⟨a, _⟩ => walkArg acc a) acc
termination_by sizeOf as
decreasing_by walk_decreasing

def walkOptArg (acc : Array (Node α)) (o : Ann (Option (arg α)) α) :
    Array (Node α) :=
  match _h : o.val with
  | some a => walkArg acc a
  | none => acc
termination_by sizeOf o
decreasing_by walk_decreasing

def walkArguments (acc : Array (Node α)) (a : arguments α) : Array (Node α) :=
  match a with
  | .mk_arguments _ posonly args vararg kwonly kwDefaults kwarg defaults =>
    walkExprs (walkOptArg (walkOptExprs (walkArgs (walkOptArg (walkArgs (walkArgs acc posonly)
      args) vararg) kwonly) kwDefaults) kwarg) defaults
termination_by sizeOf a
decreasing_by all_goals walk_decreasing

def walkComprehensions (acc : Array (Node α))
    (cs : Ann (Array (comprehension α)) α) : Array (Node α) :=
  cs.val.attach.foldl (fun acc ⟨c, _⟩ =>
    match c with
    | .mk_comprehension _ t it ifs _ => walkExprs (walkExpr (walkExpr acc t) it) ifs) acc
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

def walkHandlers (acc : Array (Node α)) (hs : Ann (Array (excepthandler α)) α) :
    Array (Node α) :=
  hs.val.attach.foldl (fun acc ⟨h, _⟩ =>
    match h with
    | .ExceptHandler _ ty _ body => walkStmts (walkOptExpr acc ty) body) acc
termination_by sizeOf hs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

def walkWithitems (acc : Array (Node α)) (ws : Ann (Array (withitem α)) α) :
    Array (Node α) :=
  ws.val.attach.foldl (fun acc ⟨w, _⟩ =>
    match w with
    | .mk_withitem _ ctx var => walkOptExpr (walkExpr acc ctx) var) acc

def walkMatchCases (acc : Array (Node α)) (cs : Ann (Array (match_case α)) α) :
    Array (Node α) :=
  cs.val.attach.foldl (fun acc ⟨c, _⟩ =>
    match c with
    | .mk_match_case _ p guard body => walkStmts (walkOptExpr (walkPattern acc p) guard) body) acc
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

def walkPatterns (acc : Array (Node α)) (ps : Ann (Array (pattern α)) α) :
    Array (Node α) :=
  ps.val.attach.foldl (fun acc ⟨p, _⟩ => walkPattern acc p) acc
termination_by sizeOf ps
decreasing_by walk_decreasing

def walkPattern (acc : Array (Node α)) (p : pattern α) : Array (Node α) :=
  match p with
  | .MatchValue _ v => walkExpr acc v
  | .MatchSingleton .. | .MatchStar .. => acc
  | .MatchSequence _ ps | .MatchOr _ ps => walkPatterns acc ps
  | .MatchMapping _ ks ps _ => walkPatterns (walkExprs acc ks) ps
  | .MatchClass _ cls ps _ kps => walkPatterns (walkPatterns (walkExpr acc cls) ps) kps
  | .MatchAs _ inner _ =>
    match _h : inner.val with
    | some q => walkPattern acc q
    | none => acc
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

def walkTypeParams (acc : Array (Node α)) (tps : Ann (Array (type_param α)) α) :
    Array (Node α) :=
  tps.val.attach.foldl (fun acc ⟨tp, _⟩ =>
    match tp with
    | .TypeVar _ _ bound dflt => walkOptExpr (walkOptExpr acc bound) dflt
    | .ParamSpec _ _ dflt | .TypeVarTuple _ _ dflt => walkOptExpr acc dflt) acc

end

/-- Every statement and expression of `stmts`, each before the nodes inside it. -/
def nodes (stmts : Array (stmt α)) : Array (Node α) :=
  stmts.foldl walkStmt #[]


end

end StrataPython.AstWalk
