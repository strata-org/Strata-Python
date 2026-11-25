/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Builtins
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # The admission pass's rules for names: modules, builtins, dunders and annotations

Each rule looks at the nodes of one module. A construct is admitted only if an allowlist
(`Admission/Lists.lean`, `Admission/Builtins.lean`) admits it; the by-design lists are checked
first.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias keyword)

public section

/-- What a read of a name may denote by imports of a module's member (`from m import x as y`, or
`import m.x as y`), from the bindings that the read may get (`nameReads`): `certain (m, x)` when
every one of them is an import of `(m, x)`, and `possible ms` when some of them are imports of the
members `ms`, each once, and the others bind the name otherwise. -/
inductive ImportedRead where
  | certain (member : String × String)
  | possible (members : Array (String × String))

/-- What each read of a name in a module may denote by imports (`ImportedRead`), by the read's
start; a read that no import may bind has no entry. A rule reads it only by its polarity: a rule
that rejects for a member reads `mayImport`, and a rule that admits or relaxes for one reads
`mustImport?`. Both views hold only together with three other rules, which `nameReads` names: a
binding of a builtin's name, an import in a class body, and a metaclass of a class's own are
rejected. -/
structure ImportedReads where
  private byStart : Std.HashMap Nat ImportedRead

/-- No entries. -/
def ImportedReads.empty : ImportedReads := ⟨{}⟩

instance : EmptyCollection ImportedReads := ⟨ImportedReads.empty⟩

/-- Every member that the read of a name at `r` may denote by an import. -/
def ImportedReads.mayImport (t : ImportedReads) (r : SourceRange) : Array (String × String) :=
  match t.byStart.get? r.start.byteIdx with
  | some (.certain mx) => #[mx]
  | some (.possible ms) => ms
  | none => #[]

/-- The member that the read of a name at `r` denotes for certain: every binding that the read may
get is an import of it. -/
def ImportedReads.mustImport? (t : ImportedReads) (r : SourceRange) : Option (String × String) :=
  match t.byStart.get? r.start.byteIdx with
  | some (.certain mx) => some mx
  | _ => none

/-- What the rules know about a module before checking its nodes. -/
structure NameContext where
  module : String
  /-- The module that each read of a name denotes, by the read's start (`NameReads.modules`). -/
  moduleReads : Std.HashMap Nat String := {}
  /-- The reads of a name that its scope binds both to a module and otherwise
  (`NameReads.mixed`). -/
  mixedModuleReads : Array (String × SourceRange) := #[]
  /-- The members of modules that each read of a name may denote by imports
  (`NameReads.members`). -/
  importedReads : ImportedReads := {}
  /-- The modules that PySpec specs declare and the program's own modules, with the names each
  one admits as members. They come before the allowlists. -/
  ownMembers : Std.HashMap String (Std.HashSet String) := {}
  /-- The names of the PySpec model modules that a model imports, through any chain of imports,
  from a member that the by-design rules deny (`memberByDesign`), each with the rule and that
  member. -/
  modelImportDenials : Std.HashMap (String × String) (Rule × String) := {}
  /-- Every module the pass admits, with every prefix of its dotted name (`xml`, `xml.etree`). -/
  modulePaths : Std.HashSet String := {}
  /-- The modules the pass admits themselves, without the packages on the way to them: a spec or
  a program module describes each one. -/
  modules : Std.HashSet String := {}
  /-- The ranges of the bases of every attribute access, names and attribute chains, as
  `(start, stop)`, without the objects of the calls of `getattr` and `hasattr`
  (`attrReadObjects`). -/
  attrBases : Std.HashSet (Nat × Nat) := {}
  /-- The starts of the names `property`, `classmethod` and `staticmethod` that decorate a
  function. -/
  methodDecorators : Std.HashSet Nat := {}
  /-- The starts of the names that a property accessor reads (`propertyAccessorReads`): they get
  the class body's property, not a builtin. -/
  accessorReads : Std.HashSet Nat := {}
  /-- The starts of the names `super` in `super().name(…)` directly in a method (`methodSupers`). -/
  zeroArgSupers : Std.HashSet Nat := {}
  /-- The ranges of every callee and every decorator, as `(start, stop)`. -/
  calleesAndDecorators : Std.HashSet (Nat × Nat) := {}
  /-- The ranges of every class base, as `(start, stop)`. -/
  classBases : Std.HashSet (Nat × Nat) := {}
  /-- The outermost ranges of the annotations, sorted by start. -/
  annotationRanges : Array SourceRange := #[]
  /-- The outermost ranges of the class bodies, sorted by start: CPython's mangling scope. -/
  classBodies : Array SourceRange := #[]
  /-- The outermost ranges of the function, class, `lambda` and comprehension scopes, sorted by
  start. -/
  localScopes : Array SourceRange := #[]
  /-- The starts of the callees `id` in the forms that EQHS-2 admits (`identityForms`). -/
  idForms : Std.HashSet Nat := {}
  /-- The starts of the callees `type` that the name rule leaves alone: those in the form that
  CGEN-1 admits (`identityForms`), and those of calls with other than one argument, which the
  call's own rule rejects. -/
  typeOk : Std.HashSet Nat := {}
  /-- The module-level names that the module binds once, by a statement of its top level that
  isn't a compound statement, to a string literal, which no `global` statement declares: a read
  of one at the module's top level gives that string. -/
  constants : Std.HashMap String String := {}
  /-- What the program's imports load, to tell a submodule `p.q` from `p`'s attribute. -/
  imports : ImportFacts := {}
  /-- The module's top-level statements. -/
  topStmts : Array (stmt SourceRange) := #[]
  /-- The starts of the reads of a class of `typeOnlyClasses` that are uses as a type
  (`typeUses`). -/
  typeUses : Std.HashSet Nat := {}

/-- Every member `(m, x)` that the read of a name at `r` may denote by an import of a module's
member (`ImportedReads.mayImport`). -/
def NameContext.mayImport (c : NameContext) (r : SourceRange) : Array (String × String) :=
  c.importedReads.mayImport r

/-- The member `(m, x)` that the read of a name at `r` denotes for certain by imports
(`ImportedReads.mustImport?`). -/
def NameContext.mustImport? (c : NameContext) (r : SourceRange) : Option (String × String) :=
  c.importedReads.mustImport? r

/-- How `p.q`, read at position `pos` of the module, reads (`ImportFacts.read`). -/
def NameContext.subRead (c : NameContext) (pos : Nat) (p q : String) : SubmoduleRead :=
  c.imports.read c.module pos p q

/-- Whether `path` is a module the pass admits, or a prefix of one, e.g. `xml.etree`. -/
def NameContext.isModulePath (c : NameContext) (path : String) : Bool :=
  c.modulePaths.contains path

/-- `m` and every prefix of its dotted name. -/
def modulePrefixes (m : String) : List String :=
  let segs := m.splitOn "."
  (List.range segs.length).map fun i => ".".intercalate (segs.take (i + 1))

/-- Whether module `path` admits the member `name`: the program's own module or a spec first,
then the allowlist. -/
def NameContext.admitsMember (c : NameContext) (path name : String) : Bool :=
  match c.ownMembers.get? path with
  | some names => names.contains name
  | none => match admittedMembers? path with
    | some ms => ms.contains name
    | none => false

/-- The module an expression denotes: a name bound by an import, or a submodule of one. -/
def modulePath? (c : NameContext) : expr SourceRange → Option String
  | .Name r _ _ => c.moduleReads.get? r.start.byteIdx
  | .Attribute r v a _ => (modulePath? c v).bind fun p =>
    let q := s!"{p}.{a.val}"
    if c.isModulePath q && c.subRead r.start.byteIdx p a.val == .submodule then some q else none
  | _ => none

private def rej (c : NameContext) (rule : Rule) (range : SourceRange) (message : String) :
    Rejection :=
  { rule, module := c.module, message, range }

/-- The by-design rule for an attribute named `a`, on any receiver. -/
def attrDenied (a : String) : Option Rule :=
  if frameAttrs.contains a then some .introspection
  else match dunderAttrDenied a with
    | some rule => some rule
    | none => memberDenied a

/-- The by-design rule for the member `name` of the module `path`, for its name (`attrDenied`) or
as a member of that module (`moduleMemberDenied`), with what the rejection's message adds. -/
def memberNameDenied (path name : String) : Option (Rule × String) :=
  (attrDenied name).map (·, "") <|>
    (moduleMemberDenied path name).map (·, moduleMemberDeniedNote path)
/-- The by-design rule for member `name` of module `path`, whatever the module or its spec admits:
the rule for the attribute name or for that member of a module (`moduleMemberDenied`), a
module's `__dict__`, or a denied module. -/
def memberByDesign (path name : String) : Option Rule :=
  match attrDenied name <|> moduleMemberDenied path name with
  | some rule => some rule
  | none => if name == "__dict__" then some .rigidShapes else moduleDenied (topModule path)

/-- The rejection of an import of module `path`, if it isn't admitted. Only a module that a spec or
a program module describes itself is admitted, not a package on the way to one, which no spec
describes. With `package`, as for the module of `from p import q`, a package is admitted too, and
the rules check each imported name. -/
def checkModule (c : NameContext) (path text : String) (r : SourceRange) (package := false) :
    Option Rejection :=
  match moduleDenied (topModule path) with
  | some rule => some (rej c rule r text)
  | none =>
    if c.modules.contains path || (package && c.isModulePath path) then none
    else if c.isModulePath path then
      some (rej c .unmodelledModule r s!"{text}: no spec describes {path} itself")
    else some (rej c .unmodelledModule r text)

/-- The rejection of member `name` of module `path`, if it isn't admitted. By-design names come
first, whatever the module or its spec admits; a module's `__dict__` is its namespace. A name that
a model imports from a member that the by-design rules deny gets that member's rule. -/
def checkMember (c : NameContext) (path name text : String) (r : SourceRange)
    (read : SubmoduleRead := .submodule) : Option Rejection :=
  let full := s!"{path}.{name}"
  match memberNameDenied path name with
  | some (rule, note) => some (rej c rule r (text ++ note))
  | none =>
    if name == "__dict__" then some (rej c .rigidShapes r text)
    else if let some (rule, source) := c.modelImportDenials[(path, name)]? then
      some (rej c rule r s!"{text}, which the PySpec models import from {source}")
    else if c.isModulePath full && read == .submodule then checkModule c full text r
    else if c.isModulePath full then
      some (rej c .unmodelledMember r s!"{text}: {c.imports.unknownReason path name}")
    else if c.admitsMember path name then none
    else some (rej c .unmodelledMember r text)

/-- Whether a denied attribute name is one only because a module has it: a denied module's
name. On another receiver it is an ordinary attribute. -/
def isModuleish (a : String) : Bool :=
  (moduleDenied a).isSome

/-- The by-design rule for writing the dunder `a` as an attribute. The class rules decide writes
of `__class__` and `__bases__`. -/
def dunderWriteDenied : String → Option Rule
  | "__dict__" => some .rigidShapes
  | "__del__" => some .finalization
  | "__instancecheck__" | "__subclasscheck__" => some .mroBypass
  | a => dunderAttrDenied a

/-- The rejection of reading or writing attribute `a`, on a receiver that isn't a module. A name
for which `isModuleish` holds can only be an ordinary attribute there, which isn't modelled yet. -/
def checkAttrRead (c : NameContext) (a text : String) (r : SourceRange) : Option Rejection :=
  match attrDenied a with
  | some rule =>
    if isModuleish a then some (rej c .unmodelledMember r text)
    else some (rej c rule r text)
  | none =>
    if isDunder a && !(readableDunderAttrs.contains a || admittedDunderMethods.contains a) then
      some (rej c .unmodelledDunder r text)
    else none

/-- The by-design rule for writing or defining the dunder `a`, besides `dunderAttrDenied`. -/
def dunderDefinitionDenied : String → Option Rule
  | "__dict__" => some .rigidShapes
  | "__del__" => some .finalization
  | "__instancecheck__" | "__subclasscheck__" | "__class__" => some .mroBypass
  -- SHAPE-4: attribute syntax would stop meaning field access.
  | "__getattr__" | "__getattribute__" | "__setattr__" | "__delattr__" | "__new__" => some .mroBypass
  | "__prepare__" => some .metaclass
  | a => dunderAttrDenied a

/-- Whether a string is a dotted name, e.g. `"Node"` or `"pkg.Node"`. -/
def isDottedName (s : String) : Bool :=
  (s.splitOn ".").all fun seg =>
    !seg.isEmpty && seg.all (fun ch => ch.isAlphanum || ch == '_') && !seg.front.isDigit &&
      !pythonKeywords.contains seg



/-- Whether an expression is the name `Annotated`, written as a name or an attribute. -/
def isAnnotatedName : expr SourceRange → Bool
  | .Name _ n _ | .Attribute _ _ n _ => n.val == "Annotated"
  | _ => false

/-- Whether an expression is the name `Literal`, written as a name or an attribute. -/
def isLiteralName : expr SourceRange → Bool
  | .Name _ n _ | .Attribute _ _ n _ => n.val == "Literal"
  | _ => false

/-- Whether an annotation is a type: names, attribute chains, subscripts, `|`, `None`, `...`
inside a subscript, and a string whose text is a dotted name. Inside `Literal[...]`, other
constants are admitted too. Tuples and lists are admitted inside a subscript. -/
def isTypeAnnotation (inSubscript inLiteral : Bool) : expr SourceRange → Bool
  | .Name .. => true
  | .Attribute _ v _ _ => isTypeAnnotation false false v
  | .Subscript _ v i _ => isTypeAnnotation false false v && isTypeAnnotation true (isLiteralName v) i
  | .BinOp _ l (.BitOr _) r =>
    isTypeAnnotation inSubscript inLiteral l && isTypeAnnotation inSubscript inLiteral r
  | .Tuple _ es _ | .List _ es _ =>
    inSubscript && es.val.attach.all fun ⟨e, _⟩ => isTypeAnnotation true inLiteral e
  | .Constant _ (.ConNone _) _ => true
  | .Constant _ (.ConEllipsis _) _ => inSubscript
  | .Constant _ (.ConString _ s) _ => inLiteral || isDottedName s.val
  | .Constant .. => inLiteral
  | .UnaryOp _ (.USub _) (.Constant ..) => inLiteral
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := ann_mem_sizeOf ‹_ ∈ _›)
  all_goals omega

/-- Whether an annotation is a type as `isTypeAnnotation` says, except that any string counts, a
string forward reference that isn't a dotted name such as `"List[int]"`, and so does any
metadata of `Annotated`, such as `Annotated[int, f()]`: the rules don't read these yet. -/
def isTypeAnnotationAnyString (inSubscript inLiteral : Bool) : expr SourceRange → Bool
  | .Name .. => true
  | .Attribute _ v _ _ => isTypeAnnotationAnyString false false v
  -- `Annotated`'s arguments after the first are values of any form.
  | .Subscript _ v (.Tuple _ es _) _ =>
    isTypeAnnotationAnyString false false v &&
      if isAnnotatedName v then
        es.val.size ≥ 2 && (es.val.attach.zipIdx.all fun (⟨e, _⟩, j) =>
          j != 0 || isTypeAnnotationAnyString true false e)
      else es.val.attach.all fun ⟨e, _⟩ => isTypeAnnotationAnyString true (isLiteralName v) e
  | .Subscript _ v i _ => isTypeAnnotationAnyString false false v && isTypeAnnotationAnyString true (isLiteralName v) i
  | .BinOp _ l (.BitOr _) r =>
    isTypeAnnotationAnyString inSubscript inLiteral l && isTypeAnnotationAnyString inSubscript inLiteral r
  | .Tuple _ es _ | .List _ es _ =>
    inSubscript && es.val.attach.all fun ⟨e, _⟩ => isTypeAnnotationAnyString true inLiteral e
  | .Constant _ (.ConNone _) _ => true
  | .Constant _ (.ConEllipsis _) _ => inSubscript
  | .Constant _ (.ConString ..) _ => true
  | .Constant .. => inLiteral
  | .UnaryOp _ (.USub _) (.Constant ..) => inLiteral
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := ann_mem_sizeOf ‹_ ∈ _›)
  all_goals omega

/-- The annotations a node carries: of an annotated assignment, of a function's parameters, and
of its return. -/
def annotations : Node → Array (expr SourceRange)
  | .stmt (.AnnAssign _ _ a _ _) => #[a]
  | .stmt (.FunctionDef _ _ args _ _ ret ..) | .stmt (.AsyncFunctionDef _ _ args _ _ ret ..) =>
    let params := match args with
      | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
        posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray
    let fromParams := params.filterMap fun | .mk_arg _ _ a _ => a.val
    fromParams ++ ret.val.toArray
  | _ => #[]

/-- Whether an expression is the literal `None`, `True` or `False`. -/
def isSingletonLiteral : expr SourceRange → Bool
  | .Constant _ (.ConNone _) _ | .Constant _ (.ConTrue _) _ | .Constant _ (.ConFalse _) _ => true
  | _ => false

/-- A keyword argument's value, or `none` if the call doesn't pass it. -/
def keywordValue? (kws : Ann (Array (keyword SourceRange)) SourceRange) (name : String) :
    Option (expr SourceRange) :=
  kws.val.findSome? fun kw => match kw with
    | .mk_keyword _ k v => if (k.val.map (·.val)) == some name then some v else none

/-- Whether a keyword argument is set: passed, and not the literal `False`. -/
def keywordSet (kws : Ann (Array (keyword SourceRange)) SourceRange) (name : String) : Bool :=
  match keywordValue? kws name with
  | some (.Constant _ (.ConFalse _) _) | none => false
  | some _ => true

/-- Whether a keyword argument is the literal `True`. -/
def keywordTrue (kws : Ann (Array (keyword SourceRange)) SourceRange) (name : String) : Bool :=
  match keywordValue? kws name with
  | some (.Constant _ (.ConTrue _) _) => true
  | _ => false

/-- Whether a call passes `**` arguments. -/
def hasDoubleStar (kws : Ann (Array (keyword SourceRange)) SourceRange) : Bool :=
  kws.val.any fun kw => match kw with
    | .mk_keyword _ k _ => k.val.isNone

/-- The `dataclasses` member a call's callee denotes for certain, through aliases, and through
`getattr` with a literal name (`calleeView`): a name whose read gets only imports of that member
(`NameContext.mustImport?`), or an attribute of the module. -/
def dataclassesMustBe? (c : NameContext) (f : expr SourceRange) : Option String :=
  match calleeView f with
  | .Name r _ _ => match c.mustImport? r with
    | some ("dataclasses", x) => some x
    | _ => none
  | .Attribute _ v n _ => if modulePath? c v == some "dataclasses" then some n.val else none
  | _ => none

/-- Every `dataclasses` member that a call's callee may denote (`dataclassesMustBe?`): for a name,
each member that an import among the bindings that its read may get binds it to
(`NameContext.mayImport`). -/
def dataclassesMayBe (c : NameContext) (f : expr SourceRange) : Array String :=
  match calleeView f with
  | .Name r _ _ => (c.mayImport r).filterMap fun (m, x) => if m == "dataclasses" then some x else none
  | .Attribute _ v n _ => if modulePath? c v == some "dataclasses" then #[n.val] else #[]
  | _ => #[]

/-- Whether a replacement field of the format string `s`, nested ones included, reads an
attribute or an item: its field name holds "." or "[", as in "{0.real}" or "{k[0]}". "{{" is a
literal brace, and the format spec after ":" or "!" is not part of the field name. -/
def formatReadsFields (s : String) : Bool :=
  go s.toList
where
  go : List Char → Bool
    | [] => false
    | '{' :: '{' :: rest => go rest
    | '{' :: rest =>
      (rest.takeWhile (fun ch => ch != '}' && ch != ':' && ch != '!')).any
        (fun ch => ch == '.' || ch == '[') || go rest
    | _ :: rest => go rest

/-- Why the rules reject a replacement field of the format string `s` of `str.format` or
`str.format_map`, as they reject the same field of an f-string (`classifyConversion`,
`hasNestedField`): the `!a` conversion, as in "{!a}", or a format spec with a nested replacement
field, as in "{:{}}". The format string syntax section of CPython's `string` documentation gives
the fields: a field name, then optionally "!" and a conversion, then optionally ":" and a format
spec. "{{" is a literal brace. -/
def formatFieldProblem? (s : String) : Option String :=
  go s.toList
where
  go : List Char → Option String
    | '{' :: '{' :: rest => go rest
    | '{' :: rest =>
      let afterName := (rest.takeWhile (· != '}')).dropWhile (fun c => c != '!' && c != ':')
      match afterName with
      | '!' :: 'a' :: _ => some "the !a conversion of a format string field"
      | _ =>
        if (afterName.dropWhile (· != ':')).contains '{' then
          some "a format spec with a nested replacement field"
        else go rest
    | _ :: rest => go rest
    | [] => none

/-- The dict methods that write. -/
def dictWriters : List String :=
  ["update", "setdefault", "pop", "popitem", "clear", "__setitem__", "__delitem__", "__ior__"]

/-- The range of the callee of `e` when `e` calls the builtin `f` by name with one plain
positional argument and no keyword, as `id(x)` or `type(x)`. -/
def oneArgCallee? (f : String) : expr SourceRange → Option SourceRange
  | .Call _ (.Name r n _) args kws =>
    match args.val.toList with
    | [a] => if n.val == f && kws.val.isEmpty && !(a matches .Starred ..) then some r else none
    | _ => none
  | _ => none

/-- The starts of the callees `id` and `type` among `ns` in the forms that EQHS-2 and CGEN-1
admit. `id(x)` is admitted as a positional argument of `print`, and as an operand of a comparison
whose neighbouring operators are each `==` or `!=` with an `id(...)` on their other side, as in
`id(a) == id(b) != id(c)`. `type(x)` is admitted as an operand of a comparison whose neighbouring
operators are each `==` or `!=`, as in `C == type(x) != D`, but not in `C < type(x) == D`. -/
def identityForms (ns : Array Node) : Std.HashSet Nat × Std.HashSet Nat :=
  ns.foldl (fun (ids, types) n => match n with
    | .expr (.Call _ (.Name _ p _) args _) =>
      if p.val != "print" then (ids, types) else
      (args.val.foldl (fun s a => match oneArgCallee? "id" a with
        | some r => s.insert r.start.byteIdx
        | none => s) ids, types)
    | .expr (.Compare _ l ops rs) =>
      let operands := #[l] ++ rs.val
      let eqAt (j : Nat) : Bool := match ops.val[j]? with
        | some (.Eq _) | some (.NotEq _) => true
        | _ => false
      operands.zipIdx.foldl (fun (ids, types) (e, i) =>
        -- The operators beside operand `i`, `ops[i - 1]` and `ops[i]`, and their other operands.
        let beside := (if i == 0 then [] else [(i - 1, i - 1)]) ++
          (if i < ops.val.size then [(i, i + 1)] else [])
        let allEq := beside.all (eqAt ·.1)
        let ids := match oneArgCallee? "id" e with
          | some r =>
            if allEq && beside.all (fun (_, k) => (operands[k]?).any (oneArgCallee? "id" · |>.isSome))
            then ids.insert r.start.byteIdx else ids
          | none => ids
        let types := match oneArgCallee? "type" e with
          | some r => if allEq then types.insert r.start.byteIdx else types
          | none => types
        (ids, types)) (ids, types)
    | _ => (ids, types)) ({}, {})

/-- The rejections of a call `ac` of `getattr`, `hasattr`, `setattr` or `delattr` at `r`, besides
those of the attribute access that it makes, which the rules check as an attribute node
(`attrAccessNode?`): a literal name that attribute syntax can't spell; a private name inside a
class, where CPython renames `o.__x` but not the string; a delete by a computed name; and a write
by a computed name to a module's attribute. A computed name that a read at the module's top level
gives as a module-level string constant (`NameContext.constants`) is checked as that string too.
Any other computed name is the analysis-based rule `computed-attribute-name`. -/
def checkAttrCall (c : NameContext) (r : SourceRange) (ac : AttrCall) : Array Rejection :=
  let rej rule message : Rejection := { rule, module := c.module, message, range := r }
  let text (a : String) := s!"{ac.builtin}(…, \"{a}\")"
  let literal (a : String) : Array Rejection :=
    if !isAttributeName a then
      #[rej .computedName s!"{text a}, whose name attribute syntax can't spell"]
    else if isPrivateName a && withinAny c.classBodies r then
      #[rej .computedName s!"{text a} inside a class, where CPython renames a private name in code but not in a string"]
    else #[]
  match ac.name with
  | some a => literal a
  | none =>
    if ac.kind == .delete then #[rej .rigidShapes "delattr with a computed name"]
    else if ac.kind == .write && (ac.receiver.bind (modulePath? c)).isSome then
      #[rej .rigidShapes "setattr with a computed name on a module"]
    else match ac.nameArg with
      | some (.Name _ x _) =>
        match c.constants.get? x.val with
        | some a =>
          if withinAny c.localScopes r then #[]
          else literal a ++ (if isAttributeName a then (checkAttrRead c a (text a) r).toArray else #[])
        | none => #[]
      | _ => #[]

/-- The rejections of one node. -/
def checkNameNode (c : NameContext) : Node → Array Rejection
  | .stmt (.Import _ names) =>
    names.val.filterMap fun a => match a with
      | .mk_alias r n as =>
        match checkModule c n.val s!"import {aliasText a}" r, as.val, n.val.splitOn "." with
        | some x, _, _ => some x
        -- `import p.q as x` binds `p`'s attribute `q`, as `from p import q` does.
        | none, some _, p :: q₀ :: rest =>
          let pkg := ".".intercalate (p :: q₀ :: rest).dropLast
          let q := (q₀ :: rest).getLast (List.cons_ne_nil _ _)
          if c.imports.fromRead pkg q == .submodule then none
          else some (rej c .unmodelledMember r s!"import {aliasText a}: {c.imports.unknownReason pkg q}")
        | none, _, _ => none
  | .stmt (.ImportFrom r m names level) =>
    let dots := "".pushn '.' ((level.val.map (·.value.toNat)).getD 0)
    let m := (m.val.map (·.val)).getD ""
    let text := s!"from {dots}{m} import {", ".intercalate (names.val.toList.map aliasText)}"
    let denied := names.val.filterMap fun a => match a with
      | .mk_alias ar n _ => (memberNameDenied m n.val).map fun (rule, note) =>
        rej c rule ar (s!"from {m} import {aliasText a}" ++ note)
    if names.val.any (fun | .mk_alias _ n _ => n.val == "*") then
      #[rej c .dynamicImport r text]
    else if !denied.isEmpty then denied
    else match checkModule c (dots ++ m) text r (package := true) with
      | some x => #[x]
      | none => names.val.filterMap fun a => match a with
        | .mk_alias ar n _ =>
          checkMember c m n.val s!"from {m} import {aliasText a}" ar (c.imports.fromRead m n.val)
  | .stmt s@(.FunctionDef _ n ..) | .stmt s@(.AsyncFunctionDef _ n ..) =>
    let ann := (annotations (.stmt s)).filter (!isTypeAnnotation false false ·)
    ann.map fun a =>
      if isTypeAnnotationAnyString false false a then
        rej c .unmodelledMember a.ann s!"an annotation of {n.val} with a string that isn't a dotted name or with Annotated metadata that isn't a constant, which the rules don't read yet"
      else rej c .annotations a.ann s!"an annotation of {n.val}"
  | .stmt (.AnnAssign _ t a _ _) =>
    if isTypeAnnotation false false a then #[]
    else
      let name := match t with
        | .Name _ n _ => n.val
        | _ => "…"
      if isTypeAnnotationAnyString false false a then
        #[rej c .unmodelledMember a.ann s!"the annotation of {name} with a string that isn't a dotted name or with Annotated metadata that isn't a constant, which the rules don't read yet"]
      else #[rej c .annotations a.ann s!"the annotation of {name}"]
  | .expr (.Name r n ctx) =>
    if isWrite ctx then #[]
    else if (c.moduleReads.get? r.start.byteIdx).isSome &&
        !c.attrBases.contains (r.start.byteIdx, r.stop.byteIdx) then
      #[rej c .moduleValue r s!"the module {n.val} used as a value"]
    else if (c.mayImport r).any (fun mx => mx == ("dataclasses", "dataclass") ||
          mx == ("dataclasses", "field")) &&
        !c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) then
      #[rej c .hashing r s!"{n.val} used as a value"]
    else if (c.mayImport r).contains ("typing", "TypedDict") &&
        !c.classBases.contains (r.start.byteIdx, r.stop.byteIdx) then
      #[rej c .unmodelledMember r "TypedDict other than as a class base"]
    else match builtinDenied n.val with
      | some rule => #[rej c rule r n.val]
      | none =>
        -- In an annotation, a builtin is a type or no type, as the annotation rules decide.
        let inAnnotation := withinAny c.annotationRanges r
        if isDunder n.val then
          if admittedModuleDunders.contains n.val then #[]
          else #[rej c .unmodelledDunder r n.val]
        else if ["property", "classmethod", "staticmethod"].contains n.val then
          if c.methodDecorators.contains r.start.byteIdx || inAnnotation then #[]
          else #[rej c .unmodelledBuiltin r s!"{n.val}, other than as a decorator"]
        else if n.val == "super" then
          if c.zeroArgSupers.contains r.start.byteIdx || inAnnotation then #[]
          else #[rej c .unmodelledBuiltin r "super, other than as super().name(…) directly in a method"]
        else if n.val == "id" then
          if c.idForms.contains r.start.byteIdx || inAnnotation then #[]
          else #[rej c .identity r "id other than as a positional argument of print or as an operand of == or != against another id(…)"]
        else if n.val == "type" then
          if c.typeOk.contains r.start.byteIdx || inAnnotation then #[]
          else #[rej c .dynamicCode r "type other than type(x) as an operand of == or !="]
        else if n.val == "getattr" || n.val == "hasattr" then
          if c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) || inAnnotation then #[]
          else #[rej c .computedName r s!"{n.val} other than as a callee"]
        else if n.val == "print" then
          -- A call through another name may pass `file=` (`print` with `file=` or `**`, below).
          if c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) || inAnnotation then #[]
          else #[rej c .unmodelledBuiltin r "print other than as a callee: a call that the rules don't see may pass it file="]
        else if (callableByName.get? n.val).any (·.narrower) then
          -- A call through another name may use a form that the list doesn't admit.
          if c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) || inAnnotation then #[]
          else #[rej c .unmodelledBuiltin r s!"{n.val} other than as a callee: a call that the rules don't see may use a form that the list of builtins doesn't admit"]
        else if typeOnlyClassNames.contains n.val && !inAnnotation &&
            !c.typeUses.contains r.start.byteIdx && !c.accessorReads.contains r.start.byteIdx then
          #[rej c .unmodelledBuiltin r s!"{n.val} other than as a type: in an annotation, as the second argument of isinstance, as a base, in an except clause, as an operand of == or !=, or in a type alias's value"]
        else if allBuiltinsSet.contains n.val && !admittedBuiltins.contains n.val &&
            !c.accessorReads.contains r.start.byteIdx then
          #[rej c .unmodelledBuiltin r n.val]
        else #[]
  | .expr (.Subscript r (.Attribute _ _ ⟨_, "__dict__"⟩ _) _ ctx) =>
    if isWrite ctx then #[rej c .rigidShapes r "__dict__ written through a subscript"] else #[]
  | .expr (.Subscript r (.Call _ (.Name _ ⟨_, "vars"⟩ _) _ _) _ ctx) =>
    if isWrite ctx then #[rej c .rigidShapes r "vars(…) written through a subscript"] else #[]
  | .expr (.Attribute r v a ctx) =>
    match modulePath? c v with
    | some p =>
      if p == "dataclasses" && (a.val == "dataclass" || a.val == "field") &&
          !c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) then
        #[rej c .hashing r s!"dataclasses.{a.val} used as a value"]
      else if p == "typing" && a.val == "TypedDict" &&
          !c.classBases.contains (r.start.byteIdx, r.stop.byteIdx) then
        #[rej c .unmodelledMember r "typing.TypedDict other than as a class base"]
      else if isWrite ctx then #[rej c .rigidShapes r s!"{p}.{a.val} written from outside its module"]
      else
        let read := c.subRead r.start.byteIdx p a.val
        if c.isModulePath s!"{p}.{a.val}" && read == .submodule then
          if c.attrBases.contains (r.start.byteIdx, r.stop.byteIdx) then #[]
          else #[rej c .moduleValue r s!"the module {p}.{a.val} used as a value"]
        else (checkMember c p a.val s!"{p}.{a.val}" r read).toArray
    | none =>
      let base := match v with
        | .Name _ m _ => m.val
        | _ => "…"
      let text := s!"{base}.{a.val}"
      let called := c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx)
      if !isWrite ctx && (a.val == "format" || a.val == "format_map") then
        -- A replacement field may read any attribute or item of the arguments.
        match strLit? v, v with
        | some lit, _ =>
          (if formatReadsFields lit then
            #[rej c .computedName r s!"a format string field that reads an attribute or an item, in {a.val}(…)"]
          else #[]) ++ (formatFieldProblem? lit).toArray.map fun why =>
            rej c .unmodelledSyntax r s!"{why}, in {a.val}(…)"
        -- `str.format(s, …)`: the call's first argument is the format string.
        | none, .Name _ ⟨_, "str"⟩ _ =>
          if called then #[] else #[rej c .computedName r s!"str.{a.val} other than called"]
        -- The rule can't tell whether the receiver is a `str`, so a property or a method named
        -- `format` of a program class is rejected too.
        | none, _ => #[rej c .computedName r s!"{text} on a format string that isn't a literal"]
      else if isWrite ctx && isDunder a.val then
        -- The class rules decide writes of `__class__`, `__bases__` and `__mro__`.
        if a.val == "__class__" || a.val == "__bases__" || a.val == "__mro__" then #[]
        else match dunderWriteDenied a.val with
          | some rule => #[rej c rule r s!"{text} written"]
          | none => #[rej c .unmodelledDunder r s!"{text} written"]
      else (checkAttrRead c a.val text r).toArray
  | .expr (.Call r f args kws) =>
    let starred := args.val.any (fun | .Starred .. => true | _ => false) || hasDoubleStar kws
    -- `getattr(str, "format")(…)` is `str.format(…)`.
    match calleeView f with
    | .Name _ n _ =>
      if n.val == "type" && (args.val.size != 1 || starred) then
        #[rej c .dynamicCode r "type with other than one argument"]
      -- `print(…, file=o)` calls `o.write`, which no rule models; `**` may pass `file`.
      else if n.val == "print" && kws.val.any (fun kw => match kw.arg.val with
          | some k => k.val == "file"
          | none => true) then
        #[rej c .unmodelledBuiltin r "print with file= or **, which calls the write method of the object that it gets"] ++
          checkHashing c r f kws
      else if n.val == "vars" && (args.val.isEmpty || starred) then
        -- `vars()` is `locals()`, and `vars(o)` is `o.__dict__`: both are rejected by design.
        #[rej c .dynamicCode r (if starred then "vars with * or ** arguments" else "vars without an argument")]
      else if n.val == "dir" && (args.val.isEmpty || starred) then
        -- `dir()` lists the local names, as `locals()` does.
        #[rej c .dynamicCode r (if starred then "dir with * or ** arguments" else "dir without an argument")]
      else match attrCall? (.Call r f args kws) with
        | some ac => checkAttrCall c r ac
        | none => checkHashing c r f kws
    | .Attribute _ (.Name _ ⟨_, "str"⟩ _) meth _ =>
      if meth.val == "format" || meth.val == "format_map" then
        match (args.val[0]?).bind strLit? with
        | some lit =>
          (if formatReadsFields lit then
            #[rej c .computedName r s!"a format string field that reads an attribute or an item, in str.{meth.val}(…)"]
          else #[]) ++ (formatFieldProblem? lit).toArray.map fun why =>
            rej c .unmodelledSyntax r s!"{why}, in str.{meth.val}(…)"
        | none => #[rej c .computedName r s!"str.{meth.val} on a format string that isn't a literal"]
      else checkHashing c r f kws
    | .Attribute _ recv meth _ =>
      -- A call of a dict method that writes, on `o.__dict__` or `vars(o)`, writes the namespace.
      let target := match recv with
        | .Attribute _ _ ⟨_, "__dict__"⟩ _ => some "__dict__"
        | .Call _ (.Name _ ⟨_, "vars"⟩ _) (⟨_, #[_]⟩) _ => some "vars(…)"
        | _ => none
      match target with
      | some t =>
        if dictWriters.contains meth.val then #[rej c .rigidShapes r s!"{t} written through {meth.val}"]
        else checkHashing c r f kws
      | none => checkHashing c r f kws
    | _ => checkHashing c r f kws
  | .expr (.Compare r l ops rs) =>
    -- EQHS-3: `is` and `is not` only against the literal None, True or False.
    let operands := #[l] ++ rs.val
    let bad := ops.val.zipIdx.any fun (op, i) => match op with
      | .Is _ | .IsNot _ =>
        !(isSingletonLiteral (operands.getD i l) || isSingletonLiteral (operands.getD (i + 1) l))
      | _ => false
    if bad then #[rej c .identity r "is other than against None, True or False"] else #[]
  | _ => #[]
where
  /-- The hashing rejections of a call of `dataclass` or `field`, under any alias, for each of
  them that the callee may denote (`dataclassesMayBe`). -/
  checkHashing (c : NameContext) (r : SourceRange) (f : expr SourceRange)
      (kws : Ann (Array (keyword SourceRange)) SourceRange) : Array Rejection :=
    (dataclassesMayBe c f).flatMap fun
    | "dataclass" =>
      if hasDoubleStar kws then #[rej c .hashing r "dataclass with ** arguments"]
      else if keywordSet kws "unsafe_hash" && !keywordTrue kws "frozen" then
        #[rej c .hashing r "dataclass(unsafe_hash=True) without frozen=True"]
      else #[]
    | "field" =>
      if hasDoubleStar kws then #[rej c .hashing r "field with ** arguments"]
      else if keywordSet kws "hash" && (keywordValue? kws "compare").isSome &&
          !keywordTrue kws "compare" then
        #[rej c .hashing r "field(hash=True, compare=False)"]
      else #[]
    | _ => #[]

/-- The names that a literal value of `__slots__` lists, each as a binding at its string. -/
def slotNames : expr SourceRange → Array Binding
  | .Tuple _ es _ | .List _ es _ => es.val.filterMap fun e =>
    (strLit? e).map fun n => { name := n, range := e.ann }
  | e => ((strLit? e).map fun n => #[{ name := n, range := e.ann }]).getD #[]

/-- The rejections for the names that a class body binds: dunders, and imports, whose objects
would be attributes of the class that the name rules can't follow (`K.t` after
`import typing as t` in `K`'s body). -/
def checkClassDunders (c : NameContext) (body : Array (stmt SourceRange)) (frozen : Bool) :
    Array Rejection :=
  -- A `__hash__` that reads its instance's fields, in a class with no frozen flag, disagrees
  -- with equality once a field changes: rejected by design, as `hashing`.
  let readsFields (args : arguments SourceRange) (ns : Array Node) : Bool :=
    let .mk_arguments _ posOnly pos .. := args
    match ((posOnly.val ++ pos.val)[0]? : Option (StrataPython.arg SourceRange)) with
    | some (.mk_arg _ self _ _) => ns.any fun
      | .expr (.Attribute _ (.Name _ v _) _ _) => v.val == self.val
      | _ => false
    | none => false
  let hashReadsFields := body.any fun
    | .FunctionDef _ n args hb .. => n.val == "__hash__" && readsFields args (nodes hb.val)
    | .Assign _ targets (.Lambda _ args e) _ =>
      targets.val.any (fun | .Name _ n _ => n.val == "__hash__" | _ => false) &&
        readsFields args (walkExpr #[] e)
    | _ => false
  -- `__class__: object` binds nothing, but a dataclass makes it a field that its constructor
  -- writes.
  let declared := body.filterMap fun
    | .AnnAssign _ (.Name r n _) _ v _ =>
      if v.val.isNone && isDunder n.val then
        some <| match n.val with
          | "__class__" => rej c .frozenClassGraph r "__class__ declared in a class body"
          | "__dict__" => rej c .rigidShapes r "__dict__ declared in a class body"
          | x => rej c .unmodelledDunder r s!"{x} declared in a class body"
      else none
    | _ => none
  -- A name in `__slots__` makes a descriptor of that name in the class: `__slots__ = ("__bool__",)`
  -- defines `__bool__`, as a value that isn't a method. The class rules decide `__dict__`.
  let slotBindings : Array Binding := (body.flatMap fun
    | .Assign _ targets v _ =>
      if targets.val.any (fun | .Name _ n _ => n.val == "__slots__" | _ => false) then slotNames v
      else #[]
    | .AnnAssign _ (.Name _ n _) _ v _ =>
      if n.val == "__slots__" then (v.val.map slotNames).getD #[] else #[]
    | _ => #[]).filter (·.name != "__dict__")
  let slotStarts : Std.HashSet Nat := slotBindings.foldl (·.insert ·.range.start.byteIdx) {}
  declared ++ (scopeBindings body ++ slotBindings).filterMap fun b =>
    let what := if slotStarts.contains b.range.start.byteIdx then s!"{b.name} in __slots__"
      else if !b.decorators.isEmpty then s!"{b.name} defined with a decorator"
      else s!"{b.name} defined"
    if b.fromImport then
      some (rej c .moduleValue b.range s!"{b.name} imported in a class body")
    else if !isDunder b.name then none
    else match dunderDefinitionDenied b.name with
      | some rule => some (rej c rule b.range what)
      | none =>
        if b.name == "__hash__" && hashReadsFields && !frozen then
          some (rej c .hashing b.range "__hash__ computed from fields, without frozen=True")
        else if ["__eq__", "__ne__", "__hash__"].contains b.name then
          some (rej c .userEquality b.range what)
        -- A decorated def, e.g. `@property def __len__`, makes no plain method.
        else if b.isDef && b.decorators.isEmpty && admittedDunderMethods.contains b.name then none
        else if admittedDunderData.contains b.name then none
        else some (rej c .unmodelledDunder b.range what)

/-- The rejections for the dunder names that a module binds, also through `global` in a
function. -/
def checkModuleDunders (c : NameContext) (stmts : Array (stmt SourceRange)) (ns : Array Node) :
    Array Rejection :=
  let globals := ns.flatMap fun
    | .stmt (.Global r names) => names.val.map fun n => (n.val, r)
    | _ => #[]
  let bound := (scopeBindings stmts).map (fun b => (b.name, b.range)) ++ globals
  bound.filterMap fun (n, r) =>
    if !isDunder n then none
    else match n with
      | "__getattr__" | "__dir__" => some (rej c .dynamicImport r s!"a module-level {n}")
      | "__builtins__" => some (rej c .builtinsModule r "__builtins__ bound")
      | _ =>
        -- Binding these two in a module's globals has no effect on CPython's builtins.
        if admittedModuleDunders.contains n || n == "__import__" || n == "__build_class__" then none
        else some (rej c .unmodelledDunder r s!"{n} bound in the module")

/-- The starts of the names `super` that SHAPE-8 admits: in
`super().name(…)`, with no arguments to `super`, directly in a method's body (a `def` that is a
statement of a class body), not in a nested function, `lambda` or comprehension. The method must
have a positional parameter and not be a `@staticmethod`: `super()` takes the method's first
argument, and raises RuntimeError without one, or TypeError for a static method's. -/
def methodSupers (ns : Array Node) : Std.HashSet Nat :=
  let methodBodies : Std.HashSet (Nat × Nat) := ns.foldl (fun s n => match n with
    | .stmt (.ClassDef _ _ _ _ body ..) => body.val.foldl (fun s st => match st with
      | .FunctionDef _ _ args fb decos .. | .AsyncFunctionDef _ _ args fb decos .. =>
        let .mk_arguments _ posOnly pos .. := args
        let static := decos.val.any fun | .Name _ x _ => x.val == "staticmethod" | _ => false
        if static || (posOnly.val.isEmpty && pos.val.isEmpty) then s
        else match blockRange? fb.val with
        | some b => s.insert (b.start.byteIdx, b.stop.byteIdx)
        | none => s
      | _ => s) s
    | _ => s) {}
  let scopes := ns.filterMap innerScope?
  -- The innermost scope around `r`: the one that starts last.
  let innermost (r : SourceRange) : Option SourceRange :=
    scopes.foldl (fun best sc =>
      if within r sc then match best with
        | some b => if b.start.byteIdx < sc.start.byteIdx then some sc else best
        | none => some sc
      else best) none
  ns.foldl (fun s n => match n with
    | .expr (.Call _ (.Attribute _ (.Call _ (.Name r ⟨_, "super"⟩ _) args kws) _ _) _ _) =>
      if args.val.isEmpty && kws.val.isEmpty &&
          (innermost r).any (fun sc => methodBodies.contains (sc.start.byteIdx, sc.stop.byteIdx))
      then s.insert r.start.byteIdx else s
    | _ => s) {}

/-- A scope that a name read may resolve in: a function's, class's, `lambda`'s or
comprehension's, with its range and the bindings it makes, by name. `global` or `nonlocal`
names it doesn't bind; `isClass` because a class scope is seen only from its own body. -/
private structure ReadScope where
  range : SourceRange
  bindings : Std.HashMap String (Array Binding)
  isClass : Bool := false
  /-- A part of `range` that the enclosing scope evaluates: a comprehension's first iterable. -/
  outside : Option SourceRange := none
  /-- The names that the scope declares `global`: a read of one in the scope, or in a scope
  nested in it that doesn't bind it, resolves in the module scope. -/
  globals : Std.HashSet String := {}
  /-- The scope's bindings of the names that it declares `global` or `nonlocal`, by name. -/
  declared : Std.HashMap String (Array Binding) := {}
  /-- The scope's number, in the order in which `nameReads` opens the scopes: 0 is the module
  scope's. -/
  id : Nat := 0

/-- The parameters of a function or `lambda`, as bindings. -/
private def paramsOf : arguments SourceRange → Array Binding
  | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).map
      fun | .mk_arg r a _ _ => { name := a.val, range := r }

/-- `bs` by name. -/
private def byName (bs : Array Binding) : Std.HashMap String (Array Binding) :=
  bs.foldl (fun m b => m.alter b.name (·.getD #[] |>.push b)) {}

/-- The `ReadScope` of a function's or class's body, whose names in the module's `scopeTable`
are `s`, with the extra bindings `more` (a function's parameters). The names that `s` declares
`global` or `nonlocal` are bound elsewhere. -/
private def bodyScope (range : SourceRange) (s : ScopeNames) (more : Array Binding := #[])
    (isClass := false) : ReadScope :=
  { range, isClass, globals := s.globals
    declared := byName (s.bindings.filter (s.outside.contains ·.name))
    bindings := byName ((s.bindings ++ more).filter (!s.outside.contains ·.name)) }

/-- The scope that a node opens, if any, with a function's or class's names read from `t`, the
`scopeTable` of the node's module. -/
private def readScope? (t : ScopeTable) : Node → Option ReadScope
  | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
    (blockRange? body.val).map fun range => bodyScope range (t.names body.val) (paramsOf args)
  | .stmt (.ClassDef _ _ _ _ body ..) =>
    (blockRange? body.val).map fun range => bodyScope range (t.names body.val) (isClass := true)
  | .expr (.Lambda _ args body) =>
    some { range := body.ann, bindings := (paramsOf args).foldl (fun m b =>
      m.alter b.name (·.getD #[] |>.push b)) {} }
  | .expr (.ListComp r _ gens) | .expr (.SetComp r _ gens) | .expr (.DictComp r _ _ gens)
  | .expr (.GeneratorExp r _ gens) =>
    -- CPython evaluates the first iterable in the enclosing scope.
    let outside := match (gens.val[0]? : Option (StrataPython.comprehension SourceRange)) with
      | some (.mk_comprehension _ _ it _ _) => some it.ann
      | none => none
    some { range := r, outside, bindings := gens.val.foldl (fun m g => match g with
      | .mk_comprehension _ t _ _ _ => (walkExpr #[] t).foldl (fun m n => match n with
        -- A target binds its stored names, not the names it reads, e.g. `k` of `d[k]`.
        | .expr (.Name nr x (.Store _)) =>
          m.alter x.val (·.getD #[] |>.push { name := x.val, range := nr })
        | _ => m) m) {} }
  | _ => none

/-- What the reads of names of a module denote by imports, each read by its start (`nameReads`). -/
structure NameReads where
  /-- The module that a read denotes: every binding that the read may get is an import of that
  module. -/
  modules : Std.HashMap Nat String := {}
  /-- The reads, one per name and scope, of a name whose bindings that the read may get are both
  imports of a module and something else: such a read may or may not be a module. -/
  mixed : Array (String × SourceRange) := #[]
  /-- The members of modules that a read may denote by imports. -/
  members : ImportedReads := {}

/-- For each read of a name in a module, in order: its range, its name, the number of the scope
that it resolves in (0 is the module scope's), and `summary` of the bindings that the read may
get, as CPython 3.12 resolves it. A read resolves in the innermost enclosing scope that binds the
name, where a class scope encloses only its own body and a comprehension's first iterable lies in
the enclosing scope, or in the module scope when a scope on the way declares the name `global`, or
when no scope binds it. A read that resolves in a class body may get the class's bindings and the
module's: CPython reads a class body's names in the class's namespace, then in the module's
globals (`LOAD_NAME`), so a read before the class's own binding gets the module's, e.g. a method's
default before a later `def` of the name. A scope's bindings of a name are its own, and those that
the scopes nested in it make after `global` (for the module scope) or `nonlocal` declarations of
the name: `nonlocal x` binds `x` in the innermost enclosing function scope that binds `x` itself.
`table` is the module's `scopeTable`, and `extra` holds the starts of the names in a store context
that read the name too, e.g. the target of `x += v`. One pass with a stack of the open scopes
resolves each read; then `summary` runs once for each name and scope that reads resolve in. -/
def readsWith {α : Type} (summary : Array Binding → α) (stmts : Array (stmt SourceRange))
    (ns : Array Node) (table : ScopeTable := scopeTable ns) (extra : Std.HashSet Nat := {}) :
    Array (SourceRange × String × Nat × α) := Id.run do
  let moduleScope := byName (scopeBindings stmts)
  let mut stack : Array ReadScope := #[]
  -- Each scope's own bindings, by its number, and the bindings that scopes nested in it make of
  -- a name that they declare `global` or `nonlocal`, by the scope's number and the name.
  let mut scopes : Std.HashMap Nat (Std.HashMap String (Array Binding)) := {}
  let mut declared : Std.HashMap (Nat × String) (Array Binding) := {}
  let mut nextId := 1
  -- The numbers of the class scopes.
  let mut classScopes : Std.HashSet Nat := {}
  -- Each read: its range, its name, and the number of the scope that it resolves in.
  let mut reads : Array (SourceRange × String × Nat) := #[]
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    for _ in [0:stack.size] do
      if stack.back?.any fun s => s.range.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    if let .expr (.Name nr x ctx) := n then
      if !isWrite ctx || extra.contains nr.start.byteIdx then
        let inner := stack.filter fun s => within nr s.range && !(s.outside.any (within nr ·))
        -- A class scope is seen only by the class's own body.
        let visible := inner.toList.reverse.zipIdx.filter fun (s, i) => !s.isClass || i == 0
        let scope := match visible.find? fun (s, _) =>
            s.globals.contains x.val || s.bindings.contains x.val with
          | some (s, _) => if s.globals.contains x.val then 0 else s.id
          | none => 0
        reads := reads.push (nr, x.val, scope)
    if let some s := readScope? table n then
      let s := { s with id := nextId }
      nextId := nextId + 1
      for (x, bs) in s.declared do
        -- `global x` binds `x` in the module scope; `nonlocal x`, in the innermost enclosing
        -- function scope that binds `x` itself. CPython refuses a `nonlocal` with no such scope.
        let target := if s.globals.contains x then some 0 else
          (stack.toList.reverse.find? fun t =>
            !t.isClass && within s.range t.range && t.bindings.contains x).map (·.id)
        if let some t := target then
          declared := declared.alter (t, x) fun prev => some (prev.getD #[] ++ bs)
      scopes := scopes.insert s.id s.bindings
      if s.isClass then classScopes := classScopes.insert s.id
      stack := stack.push s
  let mut summaries : Std.HashMap (Nat × String) α := {}
  let mut out : Array (SourceRange × String × Nat × α) := #[]
  for (nr, x, scope) in reads do
    let key := (scope, x)
    let s := match summaries[key]? with
      | some s => s
      | none =>
        let module := moduleScope.getD x #[] ++ declared.getD (0, x) #[]
        let own := if scope == 0 then module
          else ((scopes.get? scope).bind (·.get? x)).getD #[] ++ declared.getD key #[]
        summary (if classScopes.contains scope then own ++ module else own)
    summaries := summaries.insert key s
    out := out.push (nr, x, scope, s)
  return out

/-- What each read of a name in a module denotes by imports (`NameReads`), from the bindings that
the read may get (`readsWith`). A read that comes before every binding that it may get raises
`NameError` or `UnboundLocalError`, or gets a builtin, which no binding has. This rests on three
other rules: they reject a binding of a builtin's name (`checkRebindingIn`), an import in a class
body (`checkClassDunders`), and a metaclass of a class's own (the metaclass rule, `checkClasses`),
whose `__prepare__` may put names in the class's namespace before its body runs. With the bases
that `computed-base` admits, the metaclass of an admitted class is `type` or TypedDict's, whose
`__prepare__` gives an empty namespace.
`fromModule pm y` is the module that `from pm import y` binds, if any, and `table` is the module's
`scopeTable`. -/
def nameReads (stmts : Array (stmt SourceRange)) (ns : Array Node)
    (fromModule : String → String → Option String) (table : ScopeTable := scopeTable ns) :
    NameReads := Id.run do
  -- The bindings that a read may get, summed up: the module of the first import and whether every
  -- binding imports that module, and the members that the imports bind it to and whether every
  -- binding imports the first of them.
  let summarize (bs : Array Binding) : Option (String × Bool) × Array (String × String) × Bool :=
    let ms := bs.map fun b => match b.source with
      | .importModule path => some path
      | .importMember pm y => fromModule pm y
      | _ => none
    let imported := bs.filterMap fun b => match b.source with
      | .importMember pm y => some (pm, y)
      | _ => none
    let only := match imported[0]? with
      | some first => imported.size == bs.size && imported.all (· == first)
      | none => false
    ((ms.findSome? id).map fun q => (q, ms.all (· == some q)),
      imported.foldl (fun acc mx => if acc.contains mx then acc else acc.push mx) #[], only)
  let mut out : NameReads := {}
  let mut seenMixed : Std.HashSet (Nat × String) := {}
  for (nr, x, scope, (module, members, onlyMember)) in readsWith summarize stmts ns table do
    let key := (scope, x)
    match module with
    | some (q, true) => out := { out with modules := out.modules.insert nr.start.byteIdx q }
    | some (_, false) =>
      if !seenMixed.contains key then
        seenMixed := seenMixed.insert key
        out := { out with mixed := out.mixed.push (x, nr) }
    | none => pure ()
    if let some first := members[0]? then
      let read : ImportedRead := if onlyMember then .certain first else .possible members
      out := { out with members := { byStart := out.members.byStart.insert nr.start.byteIdx read } }
  return out

/-- The starts of the names that `e` is, or that are elements of tuple displays in `e`, nested
ones included: `int` and `float` in `(int, (float,))`, but not `int` in `conv(int)`. -/
def tupleNames : expr SourceRange → List Nat
  | .Name r _ _ => [r.start.byteIdx]
  | .Tuple _ es _ => es.val.attach.toList.flatMap fun ⟨e, _⟩ => tupleNames e
  | _ => []
termination_by e => sizeOf e
decreasing_by
  have := Array.sizeOf_lt_of_mem ‹e ∈ es.val›
  cases es; simp_all; omega

/-- The starts of the reads of a class of `typeOnlyClasses` among `ns` that use it as a type, where
the class is admitted: as the second argument of `isinstance` or an element of a tuple display
there (`tupleNames`), in a base, in an `except` clause's type, as an operand of a comparison whose
neighbouring operators are each `==` or `!=` (CGEN-1's `type(x) == int`), in a type alias's value
(`aliasValues`), and as the value of a module-level name that the module binds once, and that only
such uses and annotations read (`annotationRanges`). A name that another module may import
(`exported`) gets no such exemption: the rules don't follow its uses there. -/
def typeUses (ns : Array Node) (topStmts : Array (stmt SourceRange))
    (annotationRanges aliasValues : Array SourceRange) (exported : Bool) : Std.HashSet Nat :=
  -- The second argument of `isinstance` or `issubclass` uses a class as a type when it is the
  -- class's name, or an element of a tuple display there, nested ones included.
  let tested : Std.HashSet Nat := ns.foldl (fun s n => match n with
    | .expr (.Call _ (.Name _ f _) args _) =>
      if f.val == "isinstance" || f.val == "issubclass" then
        (((args.val[1]?).map tupleNames).getD []).foldl (·.insert ·) s
      else s
    | _ => s) {}
  let ranges := outermost (aliasValues ++ ns.flatMap fun
    | .stmt (.ClassDef _ _ bases ..) => bases.val.map (·.ann)
    | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) => hs.val.filterMap fun
      | .ExceptHandler _ ty _ _ => ty.val.map (·.ann)
    | _ => #[])
  let compared : Std.HashSet Nat := ns.foldl (fun s n => match n with
    | .expr (.Compare _ l ops rs) =>
      let operands := #[l] ++ rs.val
      let eqAt (j : Nat) : Bool := match ops.val[j]? with
        | some (.Eq _) | some (.NotEq _) => true
        | _ => false
      operands.zipIdx.foldl (fun s (e, i) => match e with
        | .Name r _ _ =>
          if (i == 0 || eqAt (i - 1)) && (i ≥ ops.val.size || eqAt i) then s.insert r.start.byteIdx
          else s
        | _ => s) s
    | _ => s) {}
  let exempt (r : SourceRange) (uses : Std.HashSet Nat) : Bool :=
    withinAny ranges r || withinAny annotationRanges r || compared.contains r.start.byteIdx ||
      tested.contains r.start.byteIdx || uses.contains r.start.byteIdx
  let reads : Array (String × SourceRange) := ns.filterMap fun
    | .expr (.Name r x ctx) => if isWrite ctx then none else some (x.val, r)
    | _ => none
  let base : Std.HashSet Nat := reads.foldl (fun s (x, r) =>
    if typeOnlyClassNames.contains x && exempt r {} then s.insert r.start.byteIdx else s) {}
  if exported then base else
  -- The module-level names bound once, by `X = Y`, with the read `Y`.
  let aliases : Std.HashMap String SourceRange :=
    ((scopeBindings topStmts).foldl (fun m b => m.alter b.name (·.getD #[] |>.push b))
      ({} : Std.HashMap String (Array Binding))).fold (fun acc x bs => match bs with
      | #[{ source := .assign (.Name r _ _), .. }] => acc.insert x r
      | _ => acc) {}
  -- A worklist: an alias whose reads are all exempt exempts its value, a read of another name,
  -- which may in turn exempt that name's value. Each read is counted once and each alias is
  -- taken once.
  let pending : Std.HashMap String Nat := reads.foldl (fun m (x, r) =>
    if aliases.contains x && !exempt r base then m.alter x (some <| ·.getD 0 + 1) else m) {}
  let valueName : Std.HashMap Nat String := reads.foldl (fun m (x, r) => m.insert r.start.byteIdx x) {}
  Id.run do
    let mut uses := base
    let mut pending := pending
    let mut todo : Array String := aliases.fold (fun acc x _ =>
      if pending.getD x 0 == 0 then acc.push x else acc) #[]
    let mut done : Std.HashSet String := {}
    -- An alias enters the list when it has no pending read, at most twice.
    for _ in [0:2 * aliases.size + 1] do
      let some x := todo.back? | break
      todo := todo.pop
      if done.contains x then continue
      done := done.insert x
      let some vr := aliases.get? x | continue
      if uses.contains vr.start.byteIdx then continue
      uses := uses.insert vr.start.byteIdx
      -- The value's read was not exempt before, so its name has one fewer pending read.
      if let some y := valueName.get? vr.start.byteIdx then
        if aliases.contains y then
          let n := pending.getD y 0 - 1
          pending := pending.insert y n
          if n == 0 then todo := todo.push y
    return uses

/-- The name rules' context for one module. `own` gives the modules that specs declare and the
program's own modules, with the names each admits. `aliasValues` are the values of the module's
type aliases, `exported` says whether another module may import the module's names
(`typeUses`), and `scopes` is the module's `scopeTable`. -/
def nameContext (module : String) (own : List (String × List String))
    (topStmts : Array (stmt SourceRange)) (ns : Array Node) (imports : ImportFacts := {})
    (modelImportDenials : Std.HashMap (String × String) (Rule × String) := {})
    (aliasValues : Array SourceRange := #[]) (exported := true)
    (scopes : ScopeTable := scopeTable ns) : NameContext :=
  let ownMembers : Std.HashMap String (Std.HashSet String) :=
    own.foldl (fun m (k, names) => m.insert k (names.foldl (·.insert ·) {})) {}
  let modules : Std.HashSet String := (admittedModules.map (·.1) ++ own.map (·.1)).foldl (·.insert ·) {}
  let modulePaths : Std.HashSet String :=
    modules.fold (fun s m => (modulePrefixes m).foldl (·.insert ·) s) {}
  let c0 : NameContext := { module, ownMembers, modulePaths, modules, imports, topStmts, modelImportDenials }
  -- The module that each read of a name denotes, by scope: `import a.b` binds `a`;
  -- `import a.b as c` binds `c` to `a.b`; `from p import m` binds `m` when `p.m` is a module.
  let reads := nameReads topStmts ns (table := scopes) fun pm y =>
    let q := s!"{pm}.{y}"
    if c0.isModulePath q && imports.fromRead pm y == .submodule then some q else none
  let (idForms, typeForms) := identityForms ns
  let declaredGlobal : Std.HashSet String := ns.foldl (fun s n => match n with
    | .stmt (.Global _ xs) => xs.val.foldl (fun s x => s.insert x.val) s
    | _ => s) {}
  -- The names that statements of the top level assign alone, by their starts.
  let topAssigned : Std.HashSet Nat := topStmts.foldl (fun s st => match singleAssignment? st with
    | some (r, _) => s.insert r.start.byteIdx
    | none => s) {}
  let constants : Std.HashMap String String :=
    ((scopeBindings topStmts).foldl (fun m b => m.alter b.name (·.getD #[] |>.push b))
      ({} : Std.HashMap String (Array Binding))).fold (fun acc x bs => match bs with
      | #[b] => match b.source with
        | .assign v => match strLit? v with
          | some lit =>
            if !declaredGlobal.contains x && topAssigned.contains b.range.start.byteIdx then
              acc.insert x lit
            else acc
          | none => acc
        | _ => acc
      | _ => acc) {}
  let annotationRanges := outermost (ns.flatMap fun n => (annotations n).map (·.ann))
  let c : NameContext := { c0 with
    moduleReads := reads.modules, mixedModuleReads := reads.mixed, importedReads := reads.members
    typeUses := typeUses ns topStmts annotationRanges aliasValues exported
    attrBases :=
      let objects := attrReadObjects ns
      ns.foldl (fun s n => match n with
        | .expr (.Attribute _ v _ _) =>
          let k := (v.ann.start.byteIdx, v.ann.stop.byteIdx)
          if objects.contains k then s else s.insert k
        | _ => s) {}
    methodDecorators := ns.foldl (fun s n => match n with
      | .stmt (.FunctionDef _ _ _ _ decos ..) | .stmt (.AsyncFunctionDef _ _ _ _ decos ..) =>
        decos.val.foldl (fun s d => match d with
          | .Name r x _ =>
            if ["property", "classmethod", "staticmethod"].contains x.val then s.insert r.start.byteIdx
            else s
          | _ => s) s
      | _ => s) {}
    accessorReads := ns.foldl (fun s n => match n with
      | .stmt (.ClassDef _ _ _ _ body ..) => (propertyAccessorReads body.val).fold (·.insert ·) s
      | _ => s) {}
    classBases := ns.foldl (fun s n => match n with
      | .stmt (.ClassDef _ _ bases ..) =>
        bases.val.foldl (fun s b => s.insert (b.ann.start.byteIdx, b.ann.stop.byteIdx)) s
      | _ => s) {}
    calleesAndDecorators := ns.foldl (fun s n => match n with
      | .expr (.Call _ f _ _) => s.insert (f.ann.start.byteIdx, f.ann.stop.byteIdx)
      | .stmt (.FunctionDef _ _ _ _ decos ..) | .stmt (.AsyncFunctionDef _ _ _ _ decos ..)
      | .stmt (.ClassDef _ _ _ _ _ decos _) =>
        decos.val.foldl (fun s d => s.insert (d.ann.start.byteIdx, d.ann.stop.byteIdx)) s
      | _ => s) {}
    zeroArgSupers := methodSupers ns
    annotationRanges
    classBodies := outermost (ns.filterMap fun
      | .stmt (.ClassDef _ _ _ _ body ..) => blockRange? body.val
      | _ => none)
    localScopes := outermost (ns.filterMap innerScope?)
    idForms := idForms
    typeOk := ns.foldl (fun s n => match n with
      | .expr (.Call _ (.Name r ⟨_, "type"⟩ _) args kws) =>
        if args.val.size != 1 || hasDoubleStar kws || args.val.any (· matches .Starred ..) then
          s.insert r.start.byteIdx
        else s
      | _ => s) typeForms
    constants }
  c

/-- The rejections of the names that CPython 3.12 renames in a class's code, which the name rules
read as written. In the body of class `C`, at any depth (its methods, the functions, lambdas and
comprehensions in them, and its methods' defaults and decorators, but not `C`'s own bases and
decorators), CPython renames a private name `__x` to `_C__x` (`mangle`), unless `C`'s name is only
underscores. So the rules reject such a name wherever the class's code reads or binds it: a name,
a parameter, a `def` or `class` name, an import's module or name, an attribute of a module, an
`except` or `match` name, and a `global` or `nonlocal` name. Two kinds are left to the class and
member rules, which rename them as CPython does: the attribute of a value that isn't a module,
e.g. `self.__x`, and a field, a class attribute, a method or a class that the class body binds
itself. A TypedDict's private item is rejected instead (`checkTypedDictPrivateItems`). No read
reaches the members by their names, and no other spelling binds them: the rules also reject a
name, a `def` or a `class` in the class's code spelled as CPython renames a private name there,
`_C__x`. -/
def checkMangledNames (c : NameContext) (ns : Array Node) : Array Rejection := Id.run do
  -- The open class bodies, innermost last: each class's name, its body's range, and the starts of
  -- the names that its body binds itself (the targets of its assignments and annotated
  -- assignments, and its `def` and `class` statements).
  let mut classes : Array (String × SourceRange × Std.HashSet Nat) := #[]
  let mut out : Array Rejection := #[]
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    for _ in [0:classes.size] do
      if classes.back?.any fun (_, b, _) => b.stop.byteIdx ≤ r.start.byteIdx then
        classes := classes.pop
      else break
    if let some (k, _, own) := classes.toList.reverse.find? (within r ·.2.1) then
      let stripped := k.dropWhile (· == '_')
      let rejectIf (x : String) (at_ : SourceRange) : Array Rejection :=
        let m := mangle k x
        if m == x then #[] else
          #[rej c .unmodelledSyntax at_ s!"the private name {x} inside class {k}, which CPython 3.12 renames to {m}"]
      -- A name spelled as one that CPython renames in the class, e.g. `_C__x` in class `C`.
      let rejectSpelled (x : String) (at_ : SourceRange) : Array Rejection :=
        if !stripped.isEmpty && x.startsWith s!"_{stripped}__" && !x.endsWith "__" then
          #[rej c .unmodelledSyntax at_ s!"the name {x} inside class {k}, spelled as CPython 3.12 renames a private name there"]
        else #[]
      let params (args : arguments SourceRange) : Array Rejection :=
        let .mk_arguments _ posonly ps vararg kwonly _ kwarg _ := args
        (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).flatMap
          fun
            | .mk_arg ar a _ _ => rejectIf a.val ar
      -- An import's name, unless it has a dot, e.g. `import __m.x`, and the name that it binds,
      -- `__m` there.
      let aliases (as : Array (alias SourceRange)) : Array Rejection :=
        as.flatMap fun
          | .mk_alias ar a asname =>
            let bound := (asname.val.map (·.val)).getD ((a.val.splitOn ".").headD a.val)
            let imported := if a.val.contains '.' then #[] else rejectIf a.val ar
            if imported.isEmpty then rejectIf bound ar else imported
      out := out ++ match n with
        | .expr (.Name nr x ctx) =>
          rejectSpelled x.val nr ++
            if own.contains nr.start.byteIdx && ctx matches .Store _ then #[] else rejectIf x.val nr
        | .stmt (.FunctionDef dr f args ..) | .stmt (.AsyncFunctionDef dr f args ..) =>
          rejectSpelled f.val dr ++ (if own.contains dr.start.byteIdx then #[] else rejectIf f.val dr) ++
            params args
        | .stmt (.ClassDef dr cn ..) =>
          rejectSpelled cn.val dr ++ if own.contains dr.start.byteIdx then #[] else rejectIf cn.val dr
        -- A module's attribute, e.g. `lib.__f`, which CPython reads as `lib._C__f`. The member rules
        -- rename the attributes of other values themselves.
        | .expr (.Attribute ar v a _) => if (modulePath? c v).isSome then rejectIf a.val ar else #[]
        | .expr (.Lambda _ args _) => params args
        | .stmt (.Import _ as) => aliases as.val
        | .stmt (.ImportFrom ir m as _) =>
          -- `from __m import x` and `from .__m import x` import `_C__m`; a dotted module name, e.g.
          -- `from p.__m import x`, isn't renamed.
          (match m.val with
            | some mn => if mn.val.contains '.' then #[] else rejectIf mn.val ir
            | none => #[]) ++ aliases as.val
        | .stmt (.Global gr xs) | .stmt (.Nonlocal gr xs) => xs.val.flatMap (rejectIf ·.val gr)
        | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) => hs.val.flatMap fun
          | .ExceptHandler hr _ hn _ => (hn.val.map (rejectIf ·.val hr)).getD #[]
        | .stmt (.Match _ _ cases) => cases.val.flatMap fun
          | .mk_match_case _ p _ _ => (patternCaptures p).flatMap fun (x, pr) => rejectIf x pr
        | _ => #[]
    if let .stmt (.ClassDef _ k _ _ body ..) := n then
      if let some b := blockRange? body.val then
        let own : Std.HashSet Nat := body.val.foldl (fun s st => match st with
          | .Assign _ ts _ _ => ts.val.foldl (fun s t => match t with
            | .Name tr _ _ => s.insert tr.start.byteIdx
            | _ => s) s
          | .AnnAssign _ (.Name tr _ _) .. => s.insert tr.start.byteIdx
          | .FunctionDef dr .. | .AsyncFunctionDef dr .. | .ClassDef dr .. => s.insert dr.start.byteIdx
          | _ => s) {}
        classes := classes.push (k.val, b, own)
  return out

/-- The rejections of one module by the name rules, with the module's name context `c`
(`nameContext`). -/
def checkNamesWith (c : NameContext) (stmts : Array (stmt SourceRange)) (ns : Array Node) :
    Array Rejection :=
  let classes := ns.flatMap fun
    | .stmt (.ClassDef _ _ _ _ body decos ..) =>
      let frozen := decos.val.any fun
        | .Call _ f _ kws => dataclassesMustBe? c f == some "dataclass" && keywordTrue kws "frozen"
        | _ => false
      checkClassDunders c body.val frozen
    | _ => #[]
  -- A class pattern's keyword `x=…` reads the subject's attribute `x`.
  let patterns := ns.flatMap fun
    | .stmt (.Match _ _ cases) => cases.val.flatMap fun
      | .mk_match_case _ p _ _ => (classPatternAttrs p).filterMap fun (a, r) =>
        checkAttrRead c a s!"case …({a}=…)" r
    | _ => #[]
  -- A name that is a module on some runs only: its module-level checks can't follow it.
  let mixed := c.mixedModuleReads.map fun (x, r) =>
    rej c .rebinding r s!"a read of {x}, which may get a module or another value"
  ns.flatMap (checkNameNode c) ++ checkModuleDunders c stmts ns ++ classes ++ patterns ++ mixed ++
    checkMangledNames c ns

/-- The rejections of one module by the name rules. `own` gives the modules that specs declare
and the program's own modules, with the names each admits, and `scopes` is the module's
`scopeTable`. -/
def checkNames (module : String) (own : List (String × List String))
    (stmts : Array (stmt SourceRange)) (ns : Array Node) (imports : ImportFacts := {})
    (scopes : ScopeTable := scopeTable ns) : Array Rejection :=
  checkNamesWith (nameContext module own stmts ns imports (scopes := scopes)) stmts ns

end

end StrataPython.Admission
