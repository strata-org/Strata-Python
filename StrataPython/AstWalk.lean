/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.PythonDialect

/-! # A total walk over the Python AST

`nodes` lists every statement and expression of a module, each before the nodes inside it, by a
total walk that enters every field that holds a statement or an expression.
`identifiers` lists every identifier of a module, at every position that holds one.
`StrataPythonTestExtra/AdmissionWalkTest.lean` checks both against CPython's AST. They are generic
in the AST's annotation type, so that other readers of the AST can share them.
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

/-! ## Identifiers -/

/-- The names that pattern `p` captures, at any depth, each with the annotation of its pattern. -/
def patternCaptures (p : pattern α) : Array (String × α) :=
  match p with
  | .MatchValue .. | .MatchSingleton .. => #[]
  | .MatchSequence _ ps | .MatchOr _ ps =>
    ps.val.attach.flatMap fun ⟨q, _⟩ => patternCaptures q
  | .MatchMapping r _ ps rest =>
    ps.val.attach.flatMap (fun ⟨q, _⟩ => patternCaptures q) ++
      (rest.val.map fun n => (n.val, r)).toArray
  | .MatchClass _ _ ps _ kps =>
    ps.val.attach.flatMap (fun ⟨q, _⟩ => patternCaptures q) ++
      kps.val.attach.flatMap (fun ⟨q, _⟩ => patternCaptures q)
  | .MatchStar r n => (n.val.map fun n => (n.val, r)).toArray
  | .MatchAs r inner n =>
    (match _h : inner.val with
      | some q => patternCaptures q
      | none => #[]) ++ (n.val.map fun n => (n.val, r)).toArray
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The attributes that the class patterns in `p` read from the subject: the names of their
keyword patterns, as `x` in `case P(x=1)`, each with its class pattern's annotation. -/
def classPatternAttrs (p : pattern α) : Array (String × α) :=
  match p with
  | .MatchValue .. | .MatchSingleton .. | .MatchStar .. => #[]
  | .MatchSequence _ ps | .MatchOr _ ps =>
    ps.val.attach.flatMap fun ⟨q, _⟩ => classPatternAttrs q
  | .MatchMapping _ _ ps _ => ps.val.attach.flatMap fun ⟨q, _⟩ => classPatternAttrs q
  | .MatchClass r _ ps names kps =>
    names.val.map (fun n => (n.val, r)) ++
      ps.val.attach.flatMap (fun ⟨q, _⟩ => classPatternAttrs q) ++
      kps.val.attach.flatMap (fun ⟨q, _⟩ => classPatternAttrs q)
  | .MatchAs _ inner _ =>
    match _h : inner.val with
    | some q => classPatternAttrs q
    | none => #[]
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The identifiers that pattern `p` holds, at any depth: its captures and its class patterns'
keyword names. -/
def patternIdentifiers (p : pattern α) : Array (String × α) :=
  patternCaptures p ++ classPatternAttrs p

/-- The names of the parameters of `args`, of every kind, each with its parameter's annotation. -/
def argumentsIdentifiers (args : arguments α) : Array (String × α) :=
  let one : arg α → String × α
    | .mk_arg a n _ _ => (n.val, a)
  match args with
  | .mk_arguments _ posonly plain vararg kwonly _ kwarg _ =>
    posonly.val.map one ++ plain.val.map one ++ (vararg.val.map one).toArray ++
      kwonly.val.map one ++ (kwarg.val.map one).toArray

/-- The names of the keyword arguments `kws` (none for `**x`), each with its keyword's annotation. -/
def keywordsIdentifiers (kws : Ann (Array (keyword α)) α) : Array (String × α) :=
  kws.val.filterMap fun
    | .mk_keyword a n _ => n.val.map (·.val, a)

/-- The names of the type parameters `tps`, each with its parameter's annotation. -/
def typeParamsIdentifiers (tps : Ann (Array (type_param α)) α) : Array (String × α) :=
  tps.val.map fun
    | .TypeVar a n .. | .ParamSpec a n _ | .TypeVarTuple a n _ => (n.val, a)

/-- The names that the aliases `as` of an import hold: the imported name and the `as` name,
each with its alias's annotation. -/
def aliasesIdentifiers (as : Ann (Array (alias α)) α) : Array (String × α) :=
  as.val.flatMap fun
    | .mk_alias a n asName => #[(n.val, a)] ++ (asName.val.map (·.val, a)).toArray

/-- The identifiers in a node's own fields, not in the statements and expressions inside it: a
`Name`'s identifier, an `Attribute`'s attribute name, a def's or class's name, and the names in its
parameters, keywords, type parameters, import aliases and module, `global` and `nonlocal` lists,
exception handlers and match patterns. Each comes with the annotation of the parameter, keyword,
type parameter, alias, handler or pattern that holds it, else of the node. -/
def nodeIdentifiers : Node α → Array (String × α)
  | .expr (.Name a n _) | .expr (.Attribute a _ n _) => #[(n.val, a)]
  | .expr (.Call _ _ _ kws) => keywordsIdentifiers kws
  | .expr (.Lambda _ args _) => argumentsIdentifiers args
  | .stmt (.FunctionDef a n args _ _ _ _ tps) | .stmt (.AsyncFunctionDef a n args _ _ _ _ tps) =>
    #[(n.val, a)] ++ argumentsIdentifiers args ++ typeParamsIdentifiers tps
  | .stmt (.ClassDef a n _ kws _ _ tps) =>
    #[(n.val, a)] ++ keywordsIdentifiers kws ++ typeParamsIdentifiers tps
  | .stmt (.TypeAlias _ _ tps _) => typeParamsIdentifiers tps
  | .stmt (.Import _ as) => aliasesIdentifiers as
  | .stmt (.ImportFrom a m as _) => (m.val.map (·.val, a)).toArray ++ aliasesIdentifiers as
  | .stmt (.Global a xs) | .stmt (.Nonlocal a xs) => xs.val.map (·.val, a)
  | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) =>
    hs.val.filterMap fun
      | .ExceptHandler a _ n _ => n.val.map (·.val, a)
  | .stmt (.Match _ _ cases) => cases.val.flatMap fun
    | .mk_match_case _ p _ _ => patternIdentifiers p
  | _ => #[]

/-- Every identifier of `stmts`, at every position that holds one, each with the annotation of
its holder (`nodeIdentifiers`), in the walk's order. Dotted names occur only in imports; each gives
one entry per segment: `import a.b` gives `a` and `b`. -/
def identifiers (stmts : Array (stmt α)) : Array (String × α) :=
  (nodes stmts).flatMap fun n =>
    (nodeIdentifiers n).flatMap fun (x, a) => (x.splitOn ".").toArray.map (·, a)


end

end StrataPython.AstWalk
