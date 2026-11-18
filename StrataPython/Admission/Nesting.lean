/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.AstWalk
public import StrataPython.Admission.Basic

/-! # The nesting check: the AST's positions nest as its tree does

The rules tell nodes apart and nest them by their source positions: a scope pass puts a name in
the scope whose range holds it, and a rule asks whether a read lies in a loop, in an annotation or
in a handler's body. A tree that a rewrite made may place a node, by its range, somewhere else
than the tree does. `nestingProblem?` rejects such a tree. Its regions are the module, every
statement and expression, every block of statements and every `except` clause. It compares two
views of each region and each parameter:
- by the tree: the innermost region that holds it;
- by position: the innermost region whose range holds it.

It rejects the tree when:
- the two views differ, or two ranges overlap without one holding the other;
- a region has the range of the region around it, other than an expression statement's
  expression, a block's only statement and a tuple's only starred element;
- the regions of a block, of a compound statement other than `match` (which the pass rejects) or
  of an `except` clause don't lie in the tree's order;
- a statement, expression, parameter, f-string part or import alias has zero width, other than
  the call rewrite's `from … import` statement, its aliases and empty `{}` displays (below);
- a node starts at or after the end of the region that holds it in the tree, since the scope
  passes close a region at the first node that starts at its end.

So two statements, neither inside the other and neither a zero-width `from … import` statement,
lie in the tree's order; and, other than an f-string's string parts, two statements or two
expressions have the same range only as a tuple and its only starred element.

The parser's trees pass, with two exceptions:
- A `def` or `class` statement's decorators come before it, so they lie in the region around it,
  and a block of statements starts at the first decorator of its first statement (`blockRange?`).
- The string parts of an f-string may overlap its other parts (CPython's `f"{x=}"`), so they
  aren't regions; a zero-width one is rejected.

The call rewrite of the verify command adds nodes at zero width, each at a byte where no other
node starts: a `from … import …` statement as the module's first statement (after its docstring
and its `from __future__` imports), its aliases, and empty `{}` displays. A zero-width
`from … import` statement or empty `{}` display isn't a region either, and must start at a byte
where no other node starts. A zero-width `from … import` statement must be a statement of the
module itself that comes, in the tree, before every statement that reads one of its names, and
each of its aliases must start before every read of its name, at a byte where no region ends. Such
an alias is held only to the narrow regions: it must lie in exactly the blocks, `except` clauses,
compound statements, comprehensions, comprehensions' first iterables and `lambda` bodies that hold
it in the tree. Any other import alias lies in its own import statement.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments comprehension excepthandler withitem match_case
  pattern type_param opt_expr keyword arg)
open StrataPython.AstWalk

public section

/-- What a region, a parameter or an import alias of the nesting check is, for its messages. -/
inductive NestLabel where
  | name (x : String)
  | alias (m : String)
  | param (p : String)
  | defStmt (f : String)
  | classStmt (k : String)
  | node (phrase : String)
  | defBody (f : String)
  | classBody (k : String)
  | lambdaBody
  | firstIterable
  | block
  | handler
  | module

/-- The label as a phrase of a message. -/
def NestLabel.text : NestLabel → String
  | .name x => s!"the name {x}"
  | .alias m => s!"the import alias {m}"
  | .param p => s!"the parameter {p}"
  | .defStmt f => s!"the def statement {f}"
  | .classStmt k => s!"the class statement {k}"
  | .node phrase => phrase
  | .defBody f => s!"the body of {f}"
  | .classBody k => s!"the body of the class {k}"
  | .lambdaBody => "the body of a lambda"
  | .firstIterable => "the first iterable of a comprehension"
  | .block => "a block of statements"
  | .handler => "an except clause"
  | .module => "the module"

/-- What a region is for the rule on equal ranges: an expression statement, a block and a tuple
may have a region with their own range inside them (their expression, their only statement and
their only starred element). -/
inductive NestRole where
  | exprStmt
  | block
  | tuple
  | starred
  | other
  deriving BEq

/-- A region of the tree: its range, the region that holds it in the tree, its depth there, the
innermost narrow region that is it or holds it, whether it is narrow, whether the regions inside
it lie in their order, its role and its label. -/
structure NestRegion where
  range : SourceRange
  parent : Nat
  depth : Nat
  narrowest : Nat
  narrow : Bool
  /-- Whether the regions inside it, in the tree's order, lie in that order. -/
  ordered : Bool := false
  role : NestRole
  label : NestLabel

/-- A parameter or an import alias: its range, the region that holds it in the tree, whether it
is an alias, and its label. -/
structure NestKeyed where
  range : SourceRange
  region : Nat
  isAlias : Bool
  label : NestLabel

/-- What one walk of a module's tree records for the nesting check. Region 0 is the module. -/
structure NestWalk where
  regions : Array NestRegion :=
    #[{ range := SourceRange.none, parent := 0, depth := 0, narrowest := 0, narrow := true,
        ordered := true, role := .other, label := .module }]
  keyed : Array NestKeyed := #[]
  /-- Each statement's and expression's start, with the region that holds it in the tree. -/
  starts : Array (Nat × Nat) := #[]
  /-- The starts of the zero-width `from … import` statements and empty `{}` displays. -/
  zeroWidth : Array Nat := #[]
  /-- The first zero-width `from … import` statement that isn't a statement of the module itself. -/
  nestedImport : Option SourceRange := none
  /-- The first zero-width string part of an f-string or a t-string. -/
  zeroPart : Option SourceRange := none
  /-- The stop of the last region opened in each region whose regions lie in their order. -/
  lastStop : Std.HashMap Nat Nat := {}
  /-- The first region that starts before the end of the region before it there. -/
  outOfOrder : Option (SourceRange × String) := none

/-- `w` with a new region at `range`, held by region `parent`, and the new region's number. In a
region whose regions lie in their order, it must start at or after the end of the one before it. -/
def NestWalk.openRegion (w : NestWalk) (parent : Nat) (range : SourceRange) (label : NestLabel)
    (narrow : Bool := false) (ordered : Bool := false) (role : NestRole := .other) :
    NestWalk × Nat :=
  let p := w.regions[parent]?
  let depth := (p.map (·.depth)).getD 0 + 1
  let i := w.regions.size
  let narrowest := if narrow then i else (p.map (·.narrowest)).getD 0
  let w := if (p.map (·.ordered)).getD false then
      let early := (w.lastStop.get? parent).any (range.start.byteIdx < ·)
      let around := ((p.map NestRegion.label).getD NestLabel.module).text
      { w with
        lastStop := w.lastStop.insert parent range.stop.byteIdx
        outOfOrder := if early && w.outOfOrder.isNone then
            some (range, s!"{label.text} starts before the end of the part before it in {around}")
          else w.outOfOrder }
    else w
  let region : NestRegion := { range, parent, depth, narrowest, narrow, ordered, role, label }
  ({ w with regions := w.regions.push region }, i)

/-- `w` with the parameter or the alias at `range` in region `r`. -/
def NestWalk.key (w : NestWalk) (r : Nat) (range : SourceRange) (label : NestLabel)
    (isAlias : Bool := false) : NestWalk :=
  { w with keyed := w.keyed.push { range, region := r, isAlias, label } }

/-- `w` with a statement or an expression that starts at `range`'s start, in region `r`. -/
def NestWalk.node (w : NestWalk) (r : Nat) (range : SourceRange) : NestWalk :=
  { w with starts := w.starts.push (range.start.byteIdx, r) }

/-- Whether `r` has no width. -/
def isZeroWidth (r : SourceRange) : Bool := r.start.byteIdx == r.stop.byteIdx

/-- `walk` on a block of statements whose range is `range?`, as a narrow region of its own in
region `r`, labelled `label`; nothing for an empty block. -/
def nestBlockWith (walk : NestWalk → Nat → NestWalk) (w : NestWalk) (r : Nat)
    (range? : Option SourceRange) (label : NestLabel := .block) : NestWalk :=
  match range? with
  | some range =>
    let o := w.openRegion r range label (narrow := true) (ordered := true) (role := .block)
    walk o.1 o.2
  | none => w

/-- A statement other than a `def` or a `class`, as a phrase of a message. -/
def nestStmtPhrase : stmt SourceRange → String
  | .Return .. => "a return statement"
  | .Delete .. => "a del statement"
  | .Assign .. => "an assignment"
  | .TypeAlias .. => "a type statement"
  | .AugAssign .. => "an augmented assignment"
  | .AnnAssign .. => "an annotated assignment"
  | .For .. | .AsyncFor .. => "a for statement"
  | .While .. => "a while statement"
  | .If .. => "an if statement"
  | .With .. | .AsyncWith .. => "a with statement"
  | .Match .. => "a match statement"
  | .Raise .. => "a raise statement"
  | .Try .. | .TryStar .. => "a try statement"
  | .Assert .. => "an assert statement"
  | .Import .. | .ImportFrom .. => "an import statement"
  | .Global .. => "a global statement"
  | .Nonlocal .. => "a nonlocal statement"
  | .Expr .. => "an expression statement"
  | .Pass .. => "a pass statement"
  | .Break .. => "a break statement"
  | .Continue .. => "a continue statement"
  | .FunctionDef .. | .AsyncFunctionDef .. => "a def statement"
  | .ClassDef .. => "a class statement"

/-- An expression other than a name, as a phrase of a message. -/
def nestExprPhrase : expr SourceRange → String
  | .BoolOp .. => "a boolean operation"
  | .NamedExpr .. => "an assignment expression"
  | .BinOp .. => "a binary operation"
  | .UnaryOp .. => "a unary operation"
  | .Lambda .. => "a lambda"
  | .IfExp .. => "a conditional expression"
  | .Dict .. => "a dict display"
  | .Set .. => "a set display"
  | .ListComp .. | .SetComp .. | .DictComp .. | .GeneratorExp .. => "a comprehension"
  | .Await .. => "an await expression"
  | .Yield .. | .YieldFrom .. => "a yield expression"
  | .Compare .. => "a comparison"
  | .Call .. => "a call"
  | .FormattedValue .. | .Interpolation .. => "a replacement field"
  | .JoinedStr .. | .TemplateStr .. => "an f-string"
  | .Constant .. => "a constant"
  | .Attribute .. => "an attribute"
  | .Subscript .. => "a subscript"
  | .Starred .. => "a starred expression"
  | .Name _ x _ => s!"the name {x.val}"
  | .List .. => "a list display"
  | .Tuple .. => "a tuple display"
  | .Slice .. => "a slice"

/-- Whether `e` is a string, as a part of an f-string or a t-string is. -/
def isStringPart : expr SourceRange → Bool
  | .Constant _ (.ConString ..) _ => true
  | _ => false

mutual

/-- The statements `ss`, in region `r`. -/
def nestStmts (w : NestWalk) (r : Nat) (ss : Ann (Array (stmt SourceRange)) SourceRange) :
    NestWalk :=
  ss.val.attach.foldl (fun w ⟨s, _⟩ => nestStmt w r s) w
termination_by sizeOf ss
decreasing_by walk_decreasing

/-- The expressions `es`, in region `r`. -/
def nestExprs (w : NestWalk) (r : Nat) (es : Ann (Array (expr SourceRange)) SourceRange) :
    NestWalk :=
  es.val.attach.foldl (fun w ⟨e, _⟩ => nestExpr w r e) w
termination_by sizeOf es
decreasing_by walk_decreasing

/-- The expression of `o`, if any, in region `r`. -/
def nestOptExpr (w : NestWalk) (r : Nat) (o : Ann (Option (expr SourceRange)) SourceRange) :
    NestWalk :=
  match _h : o.val with
  | some e => nestExpr w r e
  | none => w
termination_by sizeOf o
decreasing_by walk_decreasing

/-- The statement `s`, in region `r`: a region of its own, except a zero-width `from … import`
statement; a `def`'s or a `class`'s decorators lie in `r`. -/
def nestStmt (w : NestWalk) (r : Nat) (s : stmt SourceRange) : NestWalk :=
  let w := w.node r s.ann
  let label := match s with
    | .FunctionDef _ f .. | .AsyncFunctionDef _ f .. => NestLabel.defStmt f.val
    | .ClassDef _ k .. => .classStmt k.val
    | s => .node (nestStmtPhrase s)
  let compound := match s with
    | .For .. | .AsyncFor .. | .While .. | .If .. | .With .. | .AsyncWith .. | .Match ..
    | .Try .. | .TryStar .. => true
    | _ => false
  let role := match s with
    | .Expr .. => NestRole.exprStmt
    | _ => .other
  -- The decorators lie before the statement, in `r`.
  let w := match s with
    | .FunctionDef _ _ _ _ decos .. | .AsyncFunctionDef _ _ _ _ decos ..
    | .ClassDef _ _ _ _ _ decos _ => nestExprs w r decos
    | _ => w
  -- A zero-width `from … import` statement isn't a region: its aliases lie in `r`.
  let zeroImport := s matches .ImportFrom .. && isZeroWidth s.ann
  let o := if zeroImport then
      let nested := if r == 0 then w.nestedImport else w.nestedImport.orElse fun _ => some s.ann
      ({ w with zeroWidth := w.zeroWidth.push s.ann.start.byteIdx, nestedImport := nested }, r)
    else w.openRegion r s.ann label (narrow := compound)
      (ordered := compound && !s matches .Match ..) (role := role)
  let w := o.1
  let c := o.2
  match s with
  | .FunctionDef _ f args body _ ret _ tps | .AsyncFunctionDef _ f args body _ ret _ tps =>
    let w := nestArguments (nestTypeParams w c tps) c args
    nestBlockWith (fun w b => nestStmts w b body) (nestOptExpr w c ret) c (blockRange? body.val)
      (.defBody f.val)
  | .ClassDef _ k bases kws body _ tps =>
    let w := nestKeywords (nestExprs (nestTypeParams w c tps) c bases) c kws
    nestBlockWith (fun w b => nestStmts w b body) w c (blockRange? body.val) (.classBody k.val)
  | .Return _ v => nestOptExpr w c v
  | .Delete _ ts => nestExprs w c ts
  | .Assign _ ts v _ => nestExpr (nestExprs w c ts) c v
  | .TypeAlias _ n tps v => nestExpr (nestTypeParams (nestExpr w c n) c tps) c v
  | .AugAssign _ t _ v => nestExpr (nestExpr w c t) c v
  | .AnnAssign _ t a v _ => nestOptExpr (nestExpr (nestExpr w c t) c a) c v
  | .For _ t it body orelse _ | .AsyncFor _ t it body orelse _ =>
    let w := nestBlockWith (fun w b => nestStmts w b body) (nestExpr (nestExpr w c t) c it) c
      (blockRange? body.val)
    nestBlockWith (fun w b => nestStmts w b orelse) w c (blockRange? orelse.val)
  | .While _ t body orelse | .If _ t body orelse =>
    let w := nestBlockWith (fun w b => nestStmts w b body) (nestExpr w c t) c
      (blockRange? body.val)
    nestBlockWith (fun w b => nestStmts w b orelse) w c (blockRange? orelse.val)
  | .With _ items body _ | .AsyncWith _ items body _ =>
    nestBlockWith (fun w b => nestStmts w b body) (nestWithitems w c items) c
      (blockRange? body.val)
  | .Match _ subject cases => nestMatchCases (nestExpr w c subject) c cases
  | .Raise _ exc cause => nestOptExpr (nestOptExpr w c exc) c cause
  | .Try _ body handlers orelse final | .TryStar _ body handlers orelse final =>
    let w := nestBlockWith (fun w b => nestStmts w b body) w c (blockRange? body.val)
    let w := nestHandlers w c handlers
    let w := nestBlockWith (fun w b => nestStmts w b orelse) w c (blockRange? orelse.val)
    nestBlockWith (fun w b => nestStmts w b final) w c (blockRange? final.val)
  | .Assert _ t msg => nestOptExpr (nestExpr w c t) c msg
  | .Expr _ e => nestExpr w c e
  | .Import _ as | .ImportFrom _ _ as _ =>
    -- An alias of the import that the call rewrite adds lies anywhere in its block; any other
    -- alias lies in its own import statement.
    as.val.foldl (fun w a => match a with
      | .mk_alias ar m _ => w.key c ar (.alias m.val) (isAlias := zeroImport)) w
  | .Global .. | .Nonlocal .. | .Pass _ | .Break _ | .Continue _ => w
termination_by sizeOf s
decreasing_by all_goals walk_decreasing

/-- The expression `e`, in region `r`: a region of its own, narrow if `narrow`, labelled `label?`
if given, except a zero-width `{}` display. -/
def nestExpr (w : NestWalk) (r : Nat) (e : expr SourceRange) (narrow : Bool := false)
    (label? : Option NestLabel := none) : NestWalk :=
  let w := w.node r e.ann
  let label := label?.getD <| match e with
    | .Name _ x _ => NestLabel.name x.val
    | e => .node (nestExprPhrase e)
  let isComprehension := match e with
    | .ListComp .. | .SetComp .. | .DictComp .. | .GeneratorExp .. => true
    | _ => false
  let role := match e with
    | .Tuple .. => NestRole.tuple
    | .Starred .. => .starred
    | _ => .other
  -- A zero-width `{}` display isn't a region.
  let emptyDict := match e with
    | .Dict _ ks vs => ks.val.isEmpty && vs.val.isEmpty
    | _ => false
  let o := if emptyDict && isZeroWidth e.ann then
      ({ w with zeroWidth := w.zeroWidth.push e.ann.start.byteIdx }, r)
    else w.openRegion r e.ann label (narrow := narrow || isComprehension) (role := role)
  let w := o.1
  let c := o.2
  match e with
  | .Name .. | .Constant .. => w
  | .Dict _ ks vs => nestExprs (nestOptExprs w c ks) c vs
  | .BoolOp _ _ vs => nestExprs w c vs
  | .NamedExpr _ t v => nestExpr (nestExpr w c t) c v
  | .BinOp _ l _ rt => nestExpr (nestExpr w c l) c rt
  | .UnaryOp _ _ v => nestExpr w c v
  | .Lambda _ args body =>
    nestExpr (nestArguments w c args) c body (narrow := true) (label? := some .lambdaBody)
  | .IfExp _ t a b => nestExpr (nestExpr (nestExpr w c t) c a) c b
  | .Set _ es => nestExprs w c es
  | .JoinedStr _ es | .TemplateStr _ es => nestParts w c es
  | .ListComp _ elt gens | .SetComp _ elt gens | .GeneratorExp _ elt gens =>
    nestComprehensions (nestExpr w c elt) c gens
  | .DictComp _ k v gens => nestComprehensions (nestExpr (nestExpr w c k) c v) c gens
  | .Await _ v | .YieldFrom _ v => nestExpr w c v
  | .Yield _ v => nestOptExpr w c v
  | .Compare _ l _ rs => nestExprs (nestExpr w c l) c rs
  | .Call _ f args kws => nestKeywords (nestExprs (nestExpr w c f) c args) c kws
  | .FormattedValue _ v _ spec | .Interpolation _ v _ _ spec =>
    nestOptExpr (nestExpr w c v) c spec
  | .Attribute _ v _ _ | .Starred _ v _ => nestExpr w c v
  | .Subscript _ v i _ => nestExpr (nestExpr w c v) c i
  | .List _ es _ | .Tuple _ es _ => nestExprs w c es
  | .Slice _ lo hi step => nestOptExpr (nestOptExpr (nestOptExpr w c lo) c hi) c step
termination_by sizeOf e
decreasing_by all_goals walk_decreasing

/-- The parts `es` of an f-string or a t-string whose region is `r`: its string parts aren't
regions. -/
def nestParts (w : NestWalk) (r : Nat) (es : Ann (Array (expr SourceRange)) SourceRange) :
    NestWalk :=
  es.val.attach.foldl (fun w ⟨e, _⟩ =>
    if isStringPart e then
      let w := w.node r e.ann
      if isZeroWidth e.ann && w.zeroPart.isNone then { w with zeroPart := some e.ann } else w
    else nestExpr w r e) w
termination_by sizeOf es
decreasing_by walk_decreasing

/-- The expressions of `os`, in region `r`. -/
def nestOptExprs (w : NestWalk) (r : Nat) (os : Ann (Array (opt_expr SourceRange)) SourceRange) :
    NestWalk :=
  os.val.attach.foldl (fun w ⟨o, _⟩ =>
    match o with
    | .some_expr _ e => nestExpr w r e
    | .missing_expr _ => w) w
termination_by sizeOf os
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The values of the keywords `ks`, in region `r`. -/
def nestKeywords (w : NestWalk) (r : Nat) (ks : Ann (Array (keyword SourceRange)) SourceRange) :
    NestWalk :=
  ks.val.attach.foldl (fun w ⟨k, _⟩ =>
    match k with
    | .mk_keyword _ _ v => nestExpr w r v) w
termination_by sizeOf ks
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The parameter `a`, in region `r`, and its annotation. -/
def nestArg (w : NestWalk) (r : Nat) (a : arg SourceRange) : NestWalk :=
  match a with
  | .mk_arg ar p ann _ => nestOptExpr (w.key r ar (.param p.val)) r ann
termination_by sizeOf a
decreasing_by walk_decreasing

/-- The parameters `as`, in region `r`. -/
def nestArgs (w : NestWalk) (r : Nat) (as : Ann (Array (arg SourceRange)) SourceRange) :
    NestWalk :=
  as.val.attach.foldl (fun w ⟨a, _⟩ => nestArg w r a) w
termination_by sizeOf as
decreasing_by walk_decreasing

/-- The parameter of `o`, if any, in region `r`. -/
def nestOptArg (w : NestWalk) (r : Nat) (o : Ann (Option (arg SourceRange)) SourceRange) :
    NestWalk :=
  match _h : o.val with
  | some a => nestArg w r a
  | none => w
termination_by sizeOf o
decreasing_by walk_decreasing

/-- The parameters, annotations and defaults of `a`, in region `r`. -/
def nestArguments (w : NestWalk) (r : Nat) (a : arguments SourceRange) : NestWalk :=
  match a with
  | .mk_arguments _ posonly args vararg kwonly kwDefaults kwarg defaults =>
    nestExprs (nestOptArg (nestOptExprs (nestArgs (nestOptArg (nestArgs (nestArgs w r posonly) r
      args) r vararg) r kwonly) r kwDefaults) r kwarg) r defaults
termination_by sizeOf a
decreasing_by all_goals walk_decreasing

/-- The generators `cs` of the comprehension whose region is `c`; the first iterable is a narrow
region. -/
def nestComprehensions (w : NestWalk) (c : Nat)
    (cs : Ann (Array (comprehension SourceRange)) SourceRange) : NestWalk :=
  (cs.val.attach.foldl (fun (w, first) ⟨g, _⟩ =>
    match g with
    | .mk_comprehension _ t it ifs _ =>
      let w := nestExpr w c t
      let w := if first then nestExpr w c it (narrow := true) (label? := some .firstIterable)
        else nestExpr w c it
      (nestExprs w c ifs, false)) (w, true)).1
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The `except` clauses `hs`, each a narrow region of its own in region `r`. -/
def nestHandlers (w : NestWalk) (r : Nat)
    (hs : Ann (Array (excepthandler SourceRange)) SourceRange) : NestWalk :=
  hs.val.attach.foldl (fun w ⟨h, _⟩ =>
    match h with
    | .ExceptHandler hr ty _ body =>
      let o := w.openRegion r hr .handler (narrow := true) (ordered := true)
      let w := o.1
      let c := o.2
      nestBlockWith (fun w b => nestStmts w b body) (nestOptExpr w c ty) c (blockRange? body.val))
    w
termination_by sizeOf hs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The items of a `with` statement, in region `r`. -/
def nestWithitems (w : NestWalk) (r : Nat) (ws : Ann (Array (withitem SourceRange)) SourceRange) :
    NestWalk :=
  ws.val.attach.foldl (fun w ⟨i, _⟩ =>
    match i with
    | .mk_withitem _ ctx var => nestOptExpr (nestExpr w r ctx) r var) w

/-- The cases of a `match` statement, in region `r`, each body a block. -/
def nestMatchCases (w : NestWalk) (r : Nat)
    (cs : Ann (Array (match_case SourceRange)) SourceRange) : NestWalk :=
  cs.val.attach.foldl (fun w ⟨k, _⟩ =>
    match k with
    | .mk_match_case _ p guard body =>
      nestBlockWith (fun w b => nestStmts w b body) (nestOptExpr (nestPattern w r p) r guard) r
        (blockRange? body.val)) w
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The patterns `ps`, in region `r`. -/
def nestPatterns (w : NestWalk) (r : Nat) (ps : Ann (Array (pattern SourceRange)) SourceRange) :
    NestWalk :=
  ps.val.attach.foldl (fun w ⟨p, _⟩ => nestPattern w r p) w
termination_by sizeOf ps
decreasing_by walk_decreasing

/-- The expressions of the pattern `p`, in region `r`. -/
def nestPattern (w : NestWalk) (r : Nat) (p : pattern SourceRange) : NestWalk :=
  match p with
  | .MatchValue _ v => nestExpr w r v
  | .MatchSingleton .. | .MatchStar .. => w
  | .MatchSequence _ ps | .MatchOr _ ps => nestPatterns w r ps
  | .MatchMapping _ ks ps _ => nestPatterns (nestExprs w r ks) r ps
  | .MatchClass _ cls ps _ kps => nestPatterns (nestPatterns (nestExpr w r cls) r ps) r kps
  | .MatchAs _ inner _ =>
    match _h : inner.val with
    | some q => nestPattern w r q
    | none => w
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The expressions of the type parameters `tps`, in region `r`. -/
def nestTypeParams (w : NestWalk) (r : Nat)
    (tps : Ann (Array (type_param SourceRange)) SourceRange) : NestWalk :=
  tps.val.attach.foldl (fun w ⟨tp, _⟩ =>
    match tp with
    | .TypeVar _ _ bound dflt => nestOptExpr (nestOptExpr w r bound) r dflt
    | .ParamSpec _ _ dflt | .TypeVarTuple _ _ dflt => nestOptExpr w r dflt) w

end

/-- Whether region `inner` may have the same range as the region `outer` around it. -/
def NestRegion.mayShareRange (outer inner : NestRegion) : Bool :=
  outer.role == .exprStmt || outer.role == .block || (outer.role == .tuple && inner.role == .starred)

/-- Whether `a` and `b` are the same range. -/
def sameRange (a b : SourceRange) : Bool :=
  a.start.byteIdx == b.start.byteIdx && a.stop.byteIdx == b.stop.byteIdx

/-- The first place where the positions of the module `stmts` don't nest as its tree does, with
why, if any (the module docstring says what the check compares). `nodeCount` is the number of the
module's statements and expressions (`AstWalk.nodes`); a walk that records another number rejects
the module.

Cost: one walk of the tree records each node's start and the region that holds it, and each
region, parameter and import alias; then one sort of the regions, parameters and aliases by their
ranges, and one sweep over them with two stacks of open regions (all of them, and the narrow ones),
which push and pop each region once. So the check takes O(n log n) time and O(n) space for a
module of n nodes. -/
def nestingProblem? (stmts : Array (stmt SourceRange)) (nodeCount : Nat) :
    Option (SourceRange × String) := Id.run do
  let w := stmts.foldl (fun w s => nestStmt w 0 s) ({} : NestWalk)
  if w.starts.size != nodeCount then
    return some (SourceRange.none, s!"the nesting check walks {w.starts.size} nodes where the pass's walk has {nodeCount}")
  let regionOf (i : Nat) : NestRegion := w.regions[i]?.getD
    { range := SourceRange.none, parent := 0, depth := 0, narrowest := 0, narrow := true,
      role := .other, label := .module }
  -- Region 0, the module, holds everything; every other region ends at its range's stop.
  let stopOf (i : Nat) : Option Nat := if i == 0 then none else some (regionOf i).range.stop.byteIdx
  if let some r := w.nestedImport then
    return some (r, "a zero-width import statement inside another statement")
  -- No statement, expression, parameter or other alias has zero width, which CPython's parser
  -- never gives: only the call rewrite's zero-width `from … import` statement, its aliases and an
  -- empty `{}` display may, and these aren't regions.
  if let some r := w.zeroPart then
    return some (r, "a zero-width string part of an f-string")
  for g in w.regions.extract 1 w.regions.size do
    if isZeroWidth g.range then
      return some (g.range, s!"{g.label.text} has zero width")
  for k in w.keyed do
    if !k.isAlias && isZeroWidth k.range then
      return some (k.range, s!"{k.label.text} has zero width")
  -- Nor does a zero-width alias lie at a byte where a region ends: the rules count that byte as
  -- inside the region (`within`), but the sweep below closes the region there, and the next
  -- statement may start there too.
  let stops : Std.HashMap Nat Nat := (w.regions.extract 1 w.regions.size).zipIdx.foldl
    (fun m (g, i) => if m.contains g.range.stop.byteIdx then m else m.insert g.range.stop.byteIdx (i + 1))
    {}
  for k in w.keyed do
    if k.isAlias && isZeroWidth k.range then
      if let some i := stops.get? k.range.start.byteIdx then
        return some (k.range, s!"{k.label.text} has zero width at the end byte of {(regionOf i).label.text}")
  -- A node starts before the end of the region that holds it in the tree.
  for (s, r) in w.starts do
    if let some stop := stopOf r then
      if s ≥ stop then
        return some (⟨⟨s⟩, ⟨s⟩⟩, s!"a node at byte {s} lies after the end of {(regionOf r).label.text}, which holds it in the tree")
  -- A zero-width `from … import` statement is a statement of the module itself, which comes before
  -- every statement that reads one of its names; and each of its aliases starts before every read
  -- of its name. A read is any name with that spelling, in the statement's tree.
  let bound : Std.HashMap String (Nat × Nat) := stmts.zipIdx.foldl (fun m (s, i) => match s with
    | .ImportFrom r _ as _ =>
      if !isZeroWidth r then m else as.val.foldl (fun m a => match a with
        | .mk_alias ar n asname =>
          let x := (asname.val.map (·.val)).getD n.val
          let (i', a') := m.getD x (0, 0)
          m.insert x (max i i', max ar.start.byteIdx a')) m
    | _ => m) {}
  if !bound.isEmpty then
    for (s, j) in stmts.zipIdx do
      for n in AstWalk.walkStmt #[] s do
        if let .expr (.Name nr x _) := n then
          if let some (i, a) := bound.get? x.val then
            if j < i then
              return some (nr, s!"the name {x.val} is read by a statement before the zero-width import of it")
            if nr.start.byteIdx ≤ a then
              return some (nr, s!"the name {x.val} is read at or before the start of the zero-width import alias that binds it")
  -- A zero-width `from … import` statement or `{}` display starts where no other node starts.
  let handlerStarts := (w.regions.filter (·.label matches .handler)).map (·.range.start.byteIdx)
  let counts : Std.HashMap Nat Nat :=
    (w.starts.map (·.1) ++ w.keyed.map (·.range.start.byteIdx) ++ handlerStarts).foldl
      (fun m s => m.insert s (m.getD s 0 + 1)) {}
  for s in w.zeroWidth do
    if counts.getD s 0 > 1 then
      return some (⟨⟨s⟩, ⟨s⟩⟩, s!"a zero-width import statement or dict display at byte {s} starts where another node starts")
  -- The regions (1 on), the parameters and the aliases, sorted by start, then by stop from the
  -- largest, a region before a parameter or an alias, and an outer region before a deeper one.
  let events : Array (Nat × Nat × Nat × Nat × Nat) :=
    ((List.range w.regions.size).drop 1).toArray.map (fun i =>
      let g := regionOf i
      (g.range.start.byteIdx, g.range.stop.byteIdx, 0, g.depth, i)) ++
    w.keyed.mapIdx fun i k => (k.range.start.byteIdx, k.range.stop.byteIdx, 1, 0, i)
  let sorted := sortArray events fun (a1, a2, a3, a4, _) (b1, b2, b3, b4, _) =>
    a1 < b1 || (a1 == b1 && (a2 > b2 || (a2 == b2 && (a3 < b3 || (a3 == b3 && a4 < b4)))))
  -- `all` holds the open regions, `narrow` the open narrow ones; both start with the module.
  let mut all : Array Nat := #[0]
  let mut narrow : Array Nat := #[0]
  for (start, stop, kind, _, i) in sorted do
    let keyed? := if kind == 0 then none else w.keyed[i]?
    let isAlias := (keyed?.map (·.isAlias)).getD false
    let what := match keyed? with
      | some k => k.label.text
      | none => (regionOf i).label.text
    if stop < start then
      return some (⟨⟨start⟩, ⟨stop⟩⟩, s!"{what} ends before it starts")
    -- Close the regions that end at or before this range's start: they can't hold it. An alias
    -- is held only to the narrow regions.
    for _ in [0:all.size] do
      let top := all.back?.getD 0
      match stopOf top with
      | some topStop =>
        if topStop ≤ start then all := all.pop
        else
          if topStop < stop && !isAlias then
            return some (⟨⟨start⟩, ⟨stop⟩⟩, s!"{what} and {(regionOf top).label.text} overlap, but neither holds the other")
          break
      | none => break
    for _ in [0:narrow.size] do
      let top := narrow.back?.getD 0
      match stopOf top with
      | some topStop =>
        if topStop ≤ start then narrow := narrow.pop
        else
          if topStop < stop then
            return some (⟨⟨start⟩, ⟨stop⟩⟩, s!"{what} and {(regionOf top).label.text} overlap, but neither holds the other")
          break
      | none => break
    let top := all.back?.getD 0
    let t := regionOf top
    match keyed? with
    | none =>
      let g := regionOf i
      if g.parent != top then
        return some (g.range, s!"{what} lies, by its range, in {t.label.text}, but the tree puts it in {(regionOf g.parent).label.text}")
      if top != 0 && sameRange t.range g.range && !t.mayShareRange g then
        return some (g.range, s!"{what} has the same range as {t.label.text} around it")
      all := all.push i
      if g.narrow then narrow := narrow.push i
    | some k =>
      if k.isAlias then
        let held := (regionOf k.region).narrowest
        let pos := narrow.back?.getD 0
        if pos != held then
          return some (k.range, s!"{what} lies, by its range, in {(regionOf pos).label.text}, but the tree puts it in {(regionOf held).label.text}")
      else
        if top != k.region then
          return some (k.range, s!"{what} lies, by its range, in {t.label.text}, but the tree puts it in {(regionOf k.region).label.text}")
        if top != 0 && sameRange t.range k.range then
          return some (k.range, s!"{what} has the same range as {t.label.text} around it")
  -- The regions of a block, a compound statement other than `match` and an `except` clause lie
  -- in their order.
  return w.outOfOrder

end

end StrataPython.Admission
