/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Basic

/-! # Every construct of the Python syntax

The pass rejects by default, also in the syntax: each category of the Python dialect's AST has
one total classifier here, a match with an arm for every constructor and no wildcard, so a
constructor that the dialect adds can't be admitted by accident. An arm either admits its
constructor, naming the rules that check it further, or rejects it as `unmodelled-syntax`, with
the reason. The fields that hold numbers have positive tests: the classifier admits only the
values that it names (`SyntaxProps.lean` proves it). `checkSyntax` walks a module's AST top-down
and gives each expression its position, which a starred expression needs.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias excepthandler withitem comprehension
  match_case pattern opt_expr type_param keyword operator unaryop cmpop boolop constant
  expr_context)

public section

/-- The value of a number of the AST. -/
@[expose] def intVal : StrataPython.int SourceRange → Int
  | .IntPos _ n => n.val
  | .IntNeg _ n => -(n.val : Int)

/-- Why the classifier rejects a binary operator. Every operator is admitted: the dispatch rules
check the operands' special methods (`unmodelled-dunder`, `user-equality`). -/
@[expose] def classifyOperator : operator SourceRange → Option String
  | .Add _ | .Sub _ | .Mult _ | .MatMult _ | .Div _ | .Mod _ | .Pow _ | .LShift _ | .RShift _
  | .BitOr _ | .BitXor _ | .BitAnd _ | .FloorDiv _ => none

/-- Why the classifier rejects a unary operator. Every one is admitted, as for
`classifyOperator`. -/
@[expose] def classifyUnaryop : unaryop SourceRange → Option String
  | .Invert _ | .Not _ | .UAdd _ | .USub _ => none

/-- Why the classifier rejects a comparison operator. Every one is admitted; `identity` checks
`is` and `is not`, and `user-equality` the special methods. -/
@[expose] def classifyCmpop : cmpop SourceRange → Option String
  | .Eq _ | .NotEq _ | .Lt _ | .LtE _ | .Gt _ | .GtE _ | .Is _ | .IsNot _ | .In _ | .NotIn _ => none

/-- Why the classifier rejects a Boolean operator. Both are admitted. -/
@[expose] def classifyBoolop : boolop SourceRange → Option String
  | .And _ | .Or _ => none

/-- Whether `s` holds the AST export's spelling of a lone surrogate code point, U+D800 to U+DFFF:
the six characters `\udXXX`, or the ten of `\U0000dXXX`. A backslash followed by `udXXX` in the
source has the same spelling, so a string that holds it counts too. -/
@[expose] def hasSurrogateEscape (s : String) : Bool :=
  let hex (c : Char) : Bool := c.isDigit || "abcdefABCDEF".contains c
  let high (c : Char) : Bool := "89abcdefABCDEF".contains c
  go hex high s.toList
where
  /-- Whether the characters `cs` hold such a spelling. -/
  go (hex high : Char → Bool) : List Char → Bool
    | '\\' :: tl@('u' :: d :: c :: x :: y :: _) =>
      ((d == 'd' || d == 'D') && high c && hex x && hex y) || go hex high tl
    | '\\' :: tl@('U' :: '0' :: '0' :: '0' :: '0' :: d :: c :: x :: y :: _) =>
      ((d == 'd' || d == 'D') && high c && hex x && hex y) || go hex high tl
    | _ :: rest => go hex high rest
    | [] => false

/-- Why the classifier rejects a constant. A str constant with a lone surrogate code point, which the
AST export writes as its exact code points (`ConStringCp`), is rejected: the semantics' strings are
Lean strings, which cannot hold one. A plain str constant that spells `\udXXX` with a backslash
(`hasSurrogateEscape`) is rejected too, conservatively. `value-constant` rejects bytes, complex constants and `...` outside an
annotation or a stub, since it needs their position. -/
@[expose] def classifyConstant : constant SourceRange → Option String
  | .ConString _ s =>
    if hasSurrogateEscape s.val then
      some "a str constant that may hold a lone surrogate code point, U+D800 to U+DFFF, which the AST export spells as \\udXXX, as it spells a backslash followed by udXXX"
    else none
  | .ConStringCp .. =>
    some "a str constant holding a lone surrogate code point, U+D800 to U+DFFF, which the semantics' strings (Lean strings) cannot hold"
  | .ConTrue .. | .ConFalse .. | .ConPos .. | .ConNeg .. | .ConFloat .. | .ConNone ..
  | .ConEllipsis .. | .ConBytes .. | .ConComplex .. => none

/-- Why the classifier rejects an expression context. Each is admitted: `rigid-shapes` and the
class rules check writes and deletes. -/
@[expose] def classifyContext : expr_context SourceRange → Option String
  | .Load _ | .Store _ | .Del _ => none

/-- Why the classifier rejects an f-string field's conversion. It admits none (`-1`), `!s` (115)
and `!r` (114), which the semantics models, and rejects `!a` (97) and every other number. -/
@[expose] def classifyConversion (c : StrataPython.int SourceRange) : Option String :=
  if intVal c == -1 || intVal c == 115 || intVal c == 114 then none
  else if intVal c == 97 then some "the !a conversion of an f-string field"
  else some s!"an f-string conversion {intVal c}"

/-- Why the classifier rejects the parameters of a function or a `lambda`. Every form is admitted
here: positional-only, positional and keyword-only parameters, defaults, `*args` and
`**kwargs`. `lambda-parameters` restricts a `lambda`'s, and the annotation rules check
annotations. -/
@[expose] def classifyArguments : arguments SourceRange → Option String
  | .mk_arguments _ _posonly _args _vararg _kwonly _kwDefaults _kwarg _defaults => none

/-- Why the classifier rejects a keyword argument. A named one and `**` (no name) are admitted;
the call rules check the callee, and `keys-binding` a program class's `keys`, which `**` calls. -/
@[expose] def classifyKeyword : keyword SourceRange → Option String
  | .mk_keyword _ _name _value => none

/-- Why the classifier rejects an `except` clause. A clause with a type, a name or neither, a bare
`except:`, is admitted; the class rules check the type. -/
@[expose] def classifyHandler : excepthandler SourceRange → Option String
  | .ExceptHandler _ _ty _name _body => none

/-- Why the classifier rejects an item of a `with` statement. An item with or without `as` is
admitted; the dispatch rules check `__enter__` and `__exit__`. -/
@[expose] def classifyWithitem : withitem SourceRange → Option String
  | .mk_withitem _ _ctx _var => none

/-- Why the classifier rejects a name of an import. A name with or without `as` is admitted; the
name rules check the module and the member. -/
@[expose] def classifyAlias : alias SourceRange → Option String
  | .mk_alias _ _name _asname => none

/-- Why the classifier rejects a type parameter. Each kind is admitted here, since a rule rejects
every statement that has one. -/
@[expose] def classifyTypeParam : type_param SourceRange → Option String
  | .TypeVar .. | .ParamSpec .. | .TypeVarTuple .. => none

/-- Why the classifier rejects a comprehension's `for` clause. Its filters are admitted. Its async
flag must be 0 or 1, and `coroutine` rejects 1; the comprehension rules check its target. -/
@[expose] def classifyComprehension : comprehension SourceRange → Option String
  | .mk_comprehension _ _target _iter _ifs isAsync =>
    if intVal isAsync == 0 || intVal isAsync == 1 then none
    else some s!"a comprehension with the async flag {intVal isAsync}"

/-- Why the classifier rejects the right operand `r` of a `%` whose left operand isn't a str
literal, as in `x % r` or `x %= r`. CPython reads `r` by its type: as the arguments of a format, as
a mapping for a `%(name)` field, or as a number. So `r` must be a tuple display, a number literal
(also with a sign) or a str literal, whose meaning the left operand alone decides. -/
@[expose] def percentRightOperand : expr SourceRange → Option String
  | .Tuple .. | .Constant _ (.ConPos ..) _ | .Constant _ (.ConNeg ..) _ | .Constant _ (.ConFloat ..) _
  | .Constant _ (.ConString ..) _ => none
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos ..) _) | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat ..) _)
  | .UnaryOp _ (.UAdd _) (.Constant _ (.ConPos ..) _) | .UnaryOp _ (.UAdd _) (.Constant _ (.ConFloat ..) _) =>
    none
  | _ => some "a % whose left operand isn't a str literal and whose right operand isn't a tuple display, a number or a str literal: CPython reads the right operand by its type"

/-- Why the classifier rejects a statement, with the product types that it holds: parameters,
class keywords, type parameters, `except` clauses, `with` items, import names, an augmented
assignment's operator and an annotated assignment's `simple` flag. -/
@[expose] def classifyStmt : stmt SourceRange → Option String
  -- `function-decorator`, `stub-contract`, `coroutine` and `type-parameters` check functions.
  | .FunctionDef _ _ args _ _ _ _ tps | .AsyncFunctionDef _ _ args _ _ _ _ tps =>
    classifyArguments args <|> tps.val.toList.findSome? classifyTypeParam
  -- The class rules check classes.
  | .ClassDef _ _ _ kws _ _ tps =>
    kws.val.toList.findSome? classifyKeyword <|> tps.val.toList.findSome? classifyTypeParam
  | .Return .. | .Delete .. | .Assign .. => none
  -- `simple` is 1 for a name target without parentheses, and 0 for every other target.
  | .AnnAssign _ _ _ _ simple =>
    if intVal simple == 0 || intVal simple == 1 then none
    else some s!"an annotated assignment with the simple flag {intVal simple}"
  | .AugAssign _ _ op v => classifyOperator op <|> match op with
    | .Mod _ => percentRightOperand v
    | _ => none
  | .TypeAlias _ _ tps _ => tps.val.toList.findSome? classifyTypeParam
  | .For .. | .While .. | .If .. | .Raise .. | .Assert .. | .Expr .. | .Pass _ | .Break _
  | .Continue _ => none
  | .With _ items _ _ => items.val.toList.findSome? classifyWithitem
  | .Try _ _ hs _ _ => hs.val.toList.findSome? classifyHandler
  -- `coroutine` rejects these.
  | .AsyncFor .. => none
  | .AsyncWith _ items _ _ => items.val.toList.findSome? classifyWithitem
  -- `match` rejects a match statement, so its patterns need no classifier.
  | .Match .. => none
  | .TryStar .. => some "try with except*"
  | .Import _ names => names.val.toList.findSome? classifyAlias
  -- A relative import has a level of 1 or more, and the name rules reject its module as
  -- `unmodelled-module`.
  | .ImportFrom _ _ names level =>
    (match level.val with
      | none => none
      | some l => if intVal l ≥ 0 then none else some s!"an import with the level {intVal l}") <|>
    names.val.toList.findSome? classifyAlias
  -- `global-nonlocal` rejects these.
  | .Global .. | .Nonlocal .. => none

/-- Whether a format spec has a nested replacement field, as `f"{x:>{w}}"` does: a format spec is
a joined string of constant parts and fields. -/
@[expose] def hasNestedField : expr SourceRange → Bool
  | .JoinedStr _ parts => parts.val.any fun
    | .Constant .. => false
    | _ => true
  | _ => true

/-- Whether the `%` format `s` has a positional field: a `%` that neither ends a `%%` nor starts a
`%(name)` field. A trailing `%` counts as one. -/
@[expose] def hasPositionalField (s : String) : Bool :=
  go s.toList
where
  /-- Whether the characters `cs` hold a positional field. -/
  go : List Char → Bool
    | '%' :: '%' :: rest => go rest
    | '%' :: '(' :: rest => go rest
    | '%' :: _ => true
    | _ :: rest => go rest
    | [] => false

/-- Whether the `%` format `s` has a field with the `a` conversion, as `"%a"` and `"%-5a"` have,
which converts its argument with `ascii`, as an f-string's `!a` does (`classifyConversion`). The
conversion comes after the field's flags, width, precision and length modifier, as the
printf-style string formatting section of CPython's documentation gives them. -/
@[expose] def hasAsciiField (s : String) : Bool :=
  go s.toList
where
  /-- Whether the characters `cs` hold such a field. -/
  go : List Char → Bool
    | '%' :: '%' :: rest => go rest
    | '%' :: rest =>
      (rest.dropWhile ("#0- +*.123456789hlL".contains ·)).head? == some 'a' || go rest
    | _ :: rest => go rest
    | [] => false

/-- Why the classifier rejects `l % r` with a literal str format `l`. CPython's `%` reads a
non-tuple right operand as a mapping, through `__getitem__`, for a `%(name)` field, and it then
also skips the check that every argument is converted, so a format with no positional field
gives the format itself for any such operand: `"abc" % [1]` is `"abc"`, but `"abc" % 5` raises
TypeError. So a format with a `%(name)` field is rejected, and so is one with no positional
field unless `r` is a tuple display. A field with the `a` conversion is rejected too
(`hasAsciiField`). -/
@[expose] def classifyPercent (s : String) (r : expr SourceRange) : Option String :=
  if (s.splitOn "%(").length > 1 then some "a % format with a %(name) field"
  else if hasAsciiField s then some "the %a conversion of a % format field"
  else if hasPositionalField s then none
  else match r with
    | .Tuple .. => none
    | _ => some "a % format without a positional field whose right operand isn't a tuple display, which CPython reads as a mapping"

/-- Where an expression sits, for a starred expression. -/
inductive Position where
  /-- A call's argument, an element of a display, or an element of an assignment target, where
  a starred expression is admitted. -/
  | starOk
  /-- A subscript's index: the elements of a tuple there may not be starred. -/
  | index
  /-- A `del` target, or an element of a tuple or list in one: no element may be starred, whatever
  the starred node's context says. -/
  | delTarget
  /-- Anywhere else. -/
  | other
  deriving DecidableEq, Inhabited

/-- Why the classifier rejects an expression at the position `pos`, with the product types that
it holds: operators, `lambda` parameters, comprehension clauses, call keywords, f-string
conversions and expression contexts. -/
@[expose] def classifyExpr (pos : Position) : expr SourceRange → Option String
  | .BoolOp _ op _ => classifyBoolop op
  | .BinOp _ l op r =>
    classifyOperator op <|> match op, l with
      | .Mod _, .Constant _ (.ConString _ s) _ => classifyPercent s.val r
      | .Mod _, _ => percentRightOperand r
      | _, _ => none
  | .UnaryOp _ op _ => classifyUnaryop op
  | .Compare _ _ ops _ => ops.val.toList.findSome? classifyCmpop
  | .Lambda _ args _ => classifyArguments args
  -- `walrus` rejects an assignment expression.
  | .NamedExpr .. => none
  | .IfExp .. | .Dict .. | .Set .. => none
  | .Call _ _ _ kws => kws.val.toList.findSome? classifyKeyword
  | .Attribute _ _ _ ctx | .Subscript _ _ _ ctx | .Name _ _ ctx | .List _ _ ctx | .Tuple _ _ ctx =>
    classifyContext ctx
  | .ListComp _ _ gens | .SetComp _ _ gens | .DictComp _ _ _ gens | .GeneratorExp _ _ gens =>
    gens.val.toList.findSome? classifyComprehension
  -- `generator` and `coroutine` reject these.
  | .Await .. | .Yield .. | .YieldFrom .. => none
  | .FormattedValue _ _ conv spec =>
    classifyConversion conv <|> match spec.val with
      | some s => if hasNestedField s then some "a format spec with a nested replacement field" else none
      | none => none
  | .JoinedStr .. => none
  | .TemplateStr .. => some "a t-string"
  | .Interpolation .. => some "a field of a t-string"
  | .Constant _ k _ => classifyConstant k
  -- A slice is checked where the pass admits it.
  | .Slice .. => none
  -- CPython 3.12's parser refuses a starred element of a `del` target ("cannot delete starred").
  | .Starred _ _ (.Del _) => some "a starred element of a del target"
  | .Starred _ _ ctx =>
    if pos == .starOk then classifyContext ctx
    else if pos == .delTarget then some "a starred element of a del target"
    else some "* other than in a call's arguments, an element of a list, tuple or set display that isn't a subscript's index, or an element of an assignment target"

open StrataPython.AstWalk (ann_mem_sizeOf ann_some_sizeOf)
open scoped StrataPython.AstWalk

variable (m : String)

/-- `acc` with the rejection of the construct at `r`, if `why` gives one. -/
private def push (acc : Array Rejection) (r : SourceRange) (why : Option String) : Array Rejection :=
  match why with
  | some message => acc.push { rule := .unmodelledSyntax, module := m, message, range := r }
  | none => acc

mutual

/-- The rejections of the statements `ss`, after `acc`. -/
def syntaxStmts (acc : Array Rejection) (ss : Ann (Array (stmt SourceRange)) SourceRange) :
    Array Rejection :=
  ss.val.attach.foldl (fun acc ⟨s, _⟩ => syntaxStmt acc s) acc
termination_by sizeOf ss
decreasing_by walk_decreasing

/-- The rejections of the expressions `es`, each at the position `pos`, after `acc`. -/
def syntaxExprs (acc : Array Rejection) (pos : Position)
    (es : Ann (Array (expr SourceRange)) SourceRange) : Array Rejection :=
  es.val.attach.foldl (fun acc ⟨e, _⟩ => syntaxExpr acc pos e) acc
termination_by sizeOf es
decreasing_by walk_decreasing

/-- The rejections of an optional expression, at no position that admits `*`. -/
def syntaxOptExpr (acc : Array Rejection) (o : Ann (Option (expr SourceRange)) SourceRange) :
    Array Rejection :=
  match _h : o.val with
  | some e => syntaxExpr acc .other e
  | none => acc
termination_by sizeOf o
decreasing_by walk_decreasing

/-- The rejections of the statement `s` and of the nodes inside it. -/
def syntaxStmt (acc : Array Rejection) (s : stmt SourceRange) : Array Rejection :=
  let acc := push m acc s.ann (classifyStmt s)
  match s with
  | .FunctionDef _ _ args body decos ret _ tps
  | .AsyncFunctionDef _ _ args body decos ret _ tps =>
    syntaxStmts (syntaxOptExpr (syntaxArguments (syntaxTypeParams (syntaxExprs acc .other decos)
      tps) args) ret) body
  | .ClassDef _ _ bases kws body decos tps =>
    syntaxStmts (syntaxKeywords (syntaxExprs (syntaxTypeParams (syntaxExprs acc .other decos) tps)
      .other bases) kws) body
  | .Return _ v => syntaxOptExpr acc v
  | .Delete _ ts => syntaxExprs acc .delTarget ts
  | .Assign _ ts v _ => syntaxExpr (syntaxExprs acc .other ts) .other v
  | .TypeAlias _ n tps v => syntaxExpr (syntaxTypeParams (syntaxExpr acc .other n) tps) .other v
  | .AugAssign _ t _ v => syntaxExpr (syntaxExpr acc .other t) .other v
  | .AnnAssign _ t a v _ => syntaxOptExpr (syntaxExpr (syntaxExpr acc .other t) .other a) v
  | .For _ t it body orelse _ | .AsyncFor _ t it body orelse _ =>
    syntaxStmts (syntaxStmts (syntaxExpr (syntaxExpr acc .other t) .other it) body) orelse
  | .While _ c body orelse | .If _ c body orelse =>
    syntaxStmts (syntaxStmts (syntaxExpr acc .other c) body) orelse
  | .With _ items body _ | .AsyncWith _ items body _ => syntaxStmts (syntaxWithitems acc items) body
  | .Match _ subject cases => syntaxMatchCases (syntaxExpr acc .other subject) cases
  | .Raise _ exc cause => syntaxOptExpr (syntaxOptExpr acc exc) cause
  | .Try _ body handlers orelse final | .TryStar _ body handlers orelse final =>
    syntaxStmts (syntaxStmts (syntaxHandlers (syntaxStmts acc body) handlers) orelse) final
  | .Assert _ c msg => syntaxOptExpr (syntaxExpr acc .other c) msg
  | .Expr _ e => syntaxExpr acc .other e
  | .Import .. | .ImportFrom .. | .Global .. | .Nonlocal .. | .Pass _ | .Break _
  | .Continue _ => acc
termination_by sizeOf s
decreasing_by all_goals walk_decreasing

/-- The rejections of the expression `e`, at the position `pos`, and of the nodes inside it. A
call's arguments and the elements of a list, tuple or set display, also an assignment target,
may be starred, but not the elements of a tuple that is a subscript's index. -/
def syntaxExpr (acc : Array Rejection) (pos : Position) (e : expr SourceRange) :
    Array Rejection :=
  let acc := push m acc e.ann (classifyExpr pos e)
  match e with
  | .BoolOp _ _ vs => syntaxExprs acc .other vs
  | .NamedExpr _ t v => syntaxExpr (syntaxExpr acc .other t) .other v
  | .BinOp _ l _ r => syntaxExpr (syntaxExpr acc .other l) .other r
  | .UnaryOp _ _ v => syntaxExpr acc .other v
  | .Lambda _ args body => syntaxExpr (syntaxArguments acc args) .other body
  | .IfExp _ c t f => syntaxExpr (syntaxExpr (syntaxExpr acc .other c) .other t) .other f
  | .Dict _ ks vs => syntaxExprs (syntaxOptExprs acc ks) .other vs
  | .Set _ es => syntaxExprs acc .starOk es
  | .JoinedStr _ es | .TemplateStr _ es => syntaxExprs acc .other es
  | .ListComp _ elt gens | .SetComp _ elt gens | .GeneratorExp _ elt gens =>
    syntaxComprehensions (syntaxExpr acc .other elt) gens
  | .DictComp _ k v gens => syntaxComprehensions (syntaxExpr (syntaxExpr acc .other k) .other v) gens
  | .Await _ v | .YieldFrom _ v => syntaxExpr acc .other v
  | .Yield _ v => syntaxOptExpr acc v
  | .Compare _ l _ rs => syntaxExprs (syntaxExpr acc .other l) .other rs
  | .Call _ f args kws => syntaxKeywords (syntaxExprs (syntaxExpr acc .other f) .starOk args) kws
  | .FormattedValue _ v _ spec | .Interpolation _ v _ _ spec =>
    syntaxOptExpr (syntaxExpr acc .other v) spec
  | .Attribute _ v _ _ | .Starred _ v _ => syntaxExpr acc .other v
  | .Subscript _ v i _ => syntaxExpr (syntaxExpr acc .other v) .index i
  | .List _ es _ => syntaxExprs acc (if pos == .delTarget then .delTarget else .starOk) es
  | .Tuple _ es _ =>
    syntaxExprs acc (if pos == .index then .other else if pos == .delTarget then .delTarget
      else .starOk) es
  | .Slice _ lo hi step => syntaxOptExpr (syntaxOptExpr (syntaxOptExpr acc lo) hi) step
  | .Constant .. | .Name .. => acc
termination_by sizeOf e
decreasing_by all_goals walk_decreasing

/-- The rejections of a dict display's optional keys. -/
def syntaxOptExprs (acc : Array Rejection)
    (os : Ann (Array (opt_expr SourceRange)) SourceRange) : Array Rejection :=
  os.val.attach.foldl (fun acc ⟨o, _⟩ =>
    match o with
    | .some_expr _ e => syntaxExpr acc .other e
    | .missing_expr _ => acc) acc
termination_by sizeOf os
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The rejections of a call's or a class's keyword arguments. -/
def syntaxKeywords (acc : Array Rejection) (ks : Ann (Array (keyword SourceRange)) SourceRange) :
    Array Rejection :=
  ks.val.attach.foldl (fun acc ⟨k, _⟩ =>
    match k with
    | .mk_keyword _ _ v => syntaxExpr acc .other v) acc
termination_by sizeOf ks
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The rejections of a parameter's annotation. -/
def syntaxArg (acc : Array Rejection) (a : arg SourceRange) : Array Rejection :=
  match a with
  | .mk_arg _ _ ann _ => syntaxOptExpr acc ann
termination_by sizeOf a
decreasing_by walk_decreasing

/-- The rejections of the parameters `as`. -/
def syntaxArgs (acc : Array Rejection) (as : Ann (Array (arg SourceRange)) SourceRange) :
    Array Rejection :=
  as.val.attach.foldl (fun acc ⟨a, _⟩ => syntaxArg acc a) acc
termination_by sizeOf as
decreasing_by walk_decreasing

/-- The rejections of an optional parameter. -/
def syntaxOptArg (acc : Array Rejection) (o : Ann (Option (arg SourceRange)) SourceRange) :
    Array Rejection :=
  match _h : o.val with
  | some a => syntaxArg acc a
  | none => acc
termination_by sizeOf o
decreasing_by walk_decreasing

/-- The rejections of a function's or a `lambda`'s parameters. -/
def syntaxArguments (acc : Array Rejection) (a : arguments SourceRange) : Array Rejection :=
  match a with
  | .mk_arguments _ posonly args vararg kwonly kwDefaults kwarg defaults =>
    syntaxExprs (syntaxOptArg (syntaxOptExprs (syntaxArgs (syntaxOptArg (syntaxArgs (syntaxArgs acc
      posonly) args) vararg) kwonly) kwDefaults) kwarg) .other defaults
termination_by sizeOf a
decreasing_by all_goals walk_decreasing

/-- The rejections of a comprehension's `for` clauses. -/
def syntaxComprehensions (acc : Array Rejection)
    (cs : Ann (Array (comprehension SourceRange)) SourceRange) : Array Rejection :=
  cs.val.attach.foldl (fun acc ⟨c, _⟩ =>
    match c with
    | .mk_comprehension _ t it ifs _ => syntaxExprs (syntaxExpr (syntaxExpr acc .other t) .other it)
      .other ifs) acc
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The rejections of a `try` statement's `except` clauses. -/
def syntaxHandlers (acc : Array Rejection)
    (hs : Ann (Array (excepthandler SourceRange)) SourceRange) : Array Rejection :=
  hs.val.attach.foldl (fun acc ⟨h, _⟩ =>
    match h with
    | .ExceptHandler _ ty _ body => syntaxStmts (syntaxOptExpr acc ty) body) acc
termination_by sizeOf hs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The rejections of a `with` statement's items. -/
def syntaxWithitems (acc : Array Rejection)
    (ws : Ann (Array (withitem SourceRange)) SourceRange) : Array Rejection :=
  ws.val.attach.foldl (fun acc ⟨w, _⟩ =>
    match w with
    | .mk_withitem _ ctx var => syntaxOptExpr (syntaxExpr acc .other ctx) var) acc

/-- The rejections of a match statement's cases. -/
def syntaxMatchCases (acc : Array Rejection)
    (cs : Ann (Array (match_case SourceRange)) SourceRange) : Array Rejection :=
  cs.val.attach.foldl (fun acc ⟨c, _⟩ =>
    match c with
    | .mk_match_case _ p guard body => syntaxStmts (syntaxOptExpr (syntaxPattern acc p) guard) body)
    acc
termination_by sizeOf cs
decreasing_by all_goals (simp_wf; have := ann_mem_sizeOf ‹_ ∈ _›; simp at this; omega)

/-- The rejections of the patterns `ps`. -/
def syntaxPatterns (acc : Array Rejection) (ps : Ann (Array (pattern SourceRange)) SourceRange) :
    Array Rejection :=
  ps.val.attach.foldl (fun acc ⟨p, _⟩ => syntaxPattern acc p) acc
termination_by sizeOf ps
decreasing_by walk_decreasing

/-- The rejections of the expressions inside a pattern. -/
def syntaxPattern (acc : Array Rejection) (p : pattern SourceRange) : Array Rejection :=
  match p with
  | .MatchValue _ v => syntaxExpr acc .other v
  | .MatchSingleton .. | .MatchStar .. => acc
  | .MatchSequence _ ps | .MatchOr _ ps => syntaxPatterns acc ps
  | .MatchMapping _ ks ps _ => syntaxPatterns (syntaxExprs acc .other ks) ps
  | .MatchClass _ cls ps _ kps => syntaxPatterns (syntaxPatterns (syntaxExpr acc .other cls) ps) kps
  | .MatchAs _ inner _ =>
    match _h : inner.val with
    | some q => syntaxPattern acc q
    | none => acc
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The rejections of type parameters' bounds and defaults. -/
def syntaxTypeParams (acc : Array Rejection)
    (tps : Ann (Array (type_param SourceRange)) SourceRange) : Array Rejection :=
  tps.val.attach.foldl (fun acc ⟨tp, _⟩ =>
    match tp with
    | .TypeVar _ _ bound dflt => syntaxOptExpr (syntaxOptExpr acc bound) dflt
    | .ParamSpec _ _ dflt | .TypeVarTuple _ _ dflt => syntaxOptExpr acc dflt) acc

end

/-- The rejections of the syntax classifiers over the statements `stmts` of module `m`, top-down,
each expression at its position. A starred expression is admitted in a call's arguments, as an
element of a list, tuple or set display that isn't a subscript's index, and as an element of an
assignment target (UNPK-1). -/
def checkSyntax (stmts : Array (stmt SourceRange)) : Array Rejection :=
  stmts.foldl (syntaxStmt m) #[]

end

end StrataPython.Admission
