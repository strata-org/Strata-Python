/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Lists
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # The admission pass's rules for names: modules, builtins, dunders and annotations

Each rule looks at the nodes of one module. A construct is admitted only if an allowlist
(`Admission/Lists.lean`) admits it; the by-design lists are checked first.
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
`mustImport?`. -/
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
  /-- Every module the pass admits, with every prefix of its dotted name (`xml`, `xml.etree`). -/
  modulePaths : Std.HashSet String := {}
  /-- The modules the pass admits themselves, without the packages on the way to them: a spec or
  a program module describes each one. -/
  modules : Std.HashSet String := {}
  /-- The ranges of the bases of every attribute access, names and attribute chains, as
  `(start, stop)`. -/
  attrBases : Std.HashSet (Nat × Nat) := {}
  /-- The starts of the names `property` that decorate a function. -/
  propertyDecorators : Std.HashSet Nat := {}
  /-- The starts of the names `super` that are called with no argument. -/
  zeroArgSupers : Std.HashSet Nat := {}
  /-- The ranges of every callee and every decorator, as `(start, stop)`. -/
  calleesAndDecorators : Std.HashSet (Nat × Nat) := {}
  /-- The ranges of every class base, as `(start, stop)`. -/
  classBases : Std.HashSet (Nat × Nat) := {}
  /-- What the program's imports load, to tell a submodule `p.q` from `p`'s attribute. -/
  imports : ImportFacts := {}
  /-- The module's top-level statements. -/
  topStmts : Array (stmt SourceRange) := #[]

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
first, whatever the module or its spec admits. -/
def checkMember (c : NameContext) (path name text : String) (r : SourceRange)
    (read : SubmoduleRead := .submodule) : Option Rejection :=
  let full := s!"{path}.{name}"
  match memberNameDenied path name with
  | some (rule, note) => some (rej c rule r (text ++ note))
  | none =>
    if c.isModulePath full && read == .submodule then checkModule c full text r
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
  | "__del__" => some .finalization
  | "__instancecheck__" | "__subclasscheck__" | "__class__" => some .mroBypass
  | "__prepare__" => some .metaclass
  | a => dunderAttrDenied a

/-- Python 3.12's keywords that are no expression on their own: `"class"` is no forward
reference, but `"None"` is. -/
def pythonKeywords : List String :=
  ["and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif",
   "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda",
   "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"]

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

/-- Whether an expression is a literal whose identity CPython leaves undefined: an int, float,
complex, str or bytes constant (signed too), or a tuple display. -/
def isValueLiteral : expr SourceRange → Bool
  | .Constant _ c _ => match c with
    | .ConNone _ | .ConTrue _ | .ConFalse _ | .ConEllipsis _ => false
    | _ => true
  | .UnaryOp _ _ (.Constant _ c _) => match c with
    | .ConNone _ | .ConTrue _ | .ConFalse _ | .ConEllipsis _ => false
    | _ => true
  | .Tuple .. => true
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

/-- Every `dataclasses` member that a call's callee may denote, through aliases: for a name, each
member that an import among the bindings that its read may get binds it to
(`NameContext.mayImport`), and for an attribute of the module, its name. -/
def dataclassesMayBe (c : NameContext) : expr SourceRange → Array String
  | .Name r _ _ => (c.mayImport r).filterMap fun (m, x) => if m == "dataclasses" then some x else none
  | .Attribute _ v n _ => if modulePath? c v == some "dataclasses" then #[n.val] else #[]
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
        if isDunder n.val then
          if admittedModuleDunders.contains n.val then #[]
          else #[rej c .unmodelledDunder r n.val]
        else if n.val == "property" then
          if c.propertyDecorators.contains r.start.byteIdx then #[]
          else #[rej c .unmodelledBuiltin r "property, other than as a decorator"]
        else if n.val == "super" then
          if c.zeroArgSupers.contains r.start.byteIdx then #[]
          else #[rej c .unmodelledBuiltin r "super, other than as super()"]
        else if n.val == "print" then
          -- A call through another name may pass `file=` (`print` with `file=` or `**`, below).
          if c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx) then #[]
          else #[rej c .unmodelledBuiltin r "print other than as a callee: a call that the rules don't see may pass it file="]
        else if allBuiltinsSet.contains n.val && !admittedBuiltins.contains n.val then
          #[rej c .unmodelledBuiltin r n.val]
        else #[]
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
      if isWrite ctx && isDunder a.val then
        -- The class rules decide writes of `__class__` and `__bases__`.
        if a.val == "__class__" || a.val == "__bases__" then #[]
        else match dunderWriteDenied a.val with
          | some rule => #[rej c rule r s!"{text} written"]
          | none => #[rej c .unmodelledDunder r s!"{text} written"]
      else (checkAttrRead c a.val text r).toArray
  | .expr (.Call r f args kws) =>
    let starred := args.val.any (fun | .Starred .. => true | _ => false) || hasDoubleStar kws
    match f with
    | .Name _ n _ =>
      if n.val == "type" && (args.val.size != 1 || starred) then
        #[rej c .dynamicCode r "type with other than one argument"]
      else if n.val == "getattr" || n.val == "hasattr" then
        match (args.val[1]?).bind strLit? with
        | some a => (checkAttrRead c a s!"{n.val}(…, \"{a}\")" r).toArray
        | none => #[rej c .computedName r s!"{n.val} with a computed name"]
      else if n.val == "setattr" || n.val == "delattr" then
        match (if starred then none else (args.val[1]?).bind strLit?) with
        | some a =>
          -- The same labels as the attribute write `o.a = v`; the class rules decide writes of
          -- `__class__` and `__bases__`.
          let text := s!"{n.val}(…, \"{a}\")"
          if a == "__class__" || a == "__bases__" then #[]
          else if isDunder a then
            match dunderWriteDenied a with
            | some rule => #[rej c rule r text]
            | none => #[rej c .unmodelledDunder r text]
          else (checkAttrRead c a text r).toArray
        | none => #[rej c .rigidShapes r s!"{n.val} with a computed name"]
      -- `print(…, file=o)` calls `o.write`, which no rule models; `**` may pass `file`.
      else if n.val == "print" && kws.val.any (fun kw => match kw.arg.val with
          | some k => k.val == "file"
          | none => true) then
        #[rej c .unmodelledBuiltin r "print with file= or **, which calls the write method of the object that it gets"] ++
          checkHashing c r f kws
      else checkHashing c r f kws
    | _ => checkHashing c r f kws
  | .expr (.Compare r l ops rs) =>
    if (ops.val.any fun | .Is _ | .IsNot _ => true | _ => false) &&
        (isValueLiteral l || rs.val.any isValueLiteral) then
      #[rej c .identity r "is with a literal"]
    else #[]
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
def checkClassDunders (c : NameContext) (body : Array (stmt SourceRange)) : Array Rejection :=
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
  (scopeBindings body ++ slotBindings).filterMap fun b =>
    let what := if slotStarts.contains b.range.start.byteIdx then s!"{b.name} in __slots__"
      else if !b.decorators.isEmpty then s!"{b.name} defined with a decorator"
      else s!"{b.name} defined"
    if b.fromImport then
      some (rej c .moduleValue b.range s!"{b.name} imported in a class body")
    else if !isDunder b.name then none
    else match dunderDefinitionDenied b.name with
      | some rule => some (rej c rule b.range what)
      | none =>
        if ["__eq__", "__ne__", "__hash__"].contains b.name then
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

/-- What each read of a name in a module denotes by imports (`NameReads`), from the bindings that
the read may get, as CPython 3.12 resolves it. A read resolves in the innermost enclosing scope
that binds the name, where a class scope encloses only its own body and a comprehension's first
iterable lies in the enclosing scope, or in the module scope when a scope on the way declares the
name `global`, or when no scope binds it. A read that resolves in a class body may get the class's
bindings and the module's: CPython reads a class body's names in the class's namespace, then in
the module's globals (`LOAD_NAME`), so a read before the class's own binding gets the module's,
e.g. a method's default before a later `def` of the name. A scope's bindings of a name are its
own, and those that the scopes nested in it make after `global` (for the module scope) or
`nonlocal` declarations of the name: `nonlocal x` binds `x` in the innermost enclosing function
scope that binds `x` itself. A read that comes before every binding that it may get raises
`NameError` or `UnboundLocalError`, or gets a builtin, or, in a class body, a name that the
class's metaclass puts in its namespace before the body runs (`__prepare__`). The rules reject an
import in a class body (`checkClassDunders`).
`fromModule pm y` is the module that `from pm import y` binds, if any, and `table` is the module's
`scopeTable`. One pass with a stack of the open scopes resolves each read; then the bindings of
each name that each scope's reads may get are summed up once. -/
def nameReads (stmts : Array (stmt SourceRange)) (ns : Array Node)
    (fromModule : String → String → Option String) (table : ScopeTable := scopeTable ns) :
    NameReads := Id.run do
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
      if !isWrite ctx then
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
  let mut summaries : Std.HashMap (Nat × String)
    (Option (String × Bool) × Array (String × String) × Bool) := {}
  let mut out : NameReads := {}
  let mut seenMixed : Std.HashSet (Nat × String) := {}
  for (nr, x, scope) in reads do
    let key := (scope, x)
    let summary := match summaries[key]? with
      | some s => s
      | none =>
        let module := moduleScope.getD x #[] ++ declared.getD (0, x) #[]
        let own := if scope == 0 then module
          else ((scopes.get? scope).bind (·.get? x)).getD #[] ++ declared.getD key #[]
        summarize (if classScopes.contains scope then own ++ module else own)
    summaries := summaries.insert key summary
    let (module, members, onlyMember) := summary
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

/-- The rejections of one module by the name rules. `own` gives the modules that specs declare
and the program's own modules, with the names each admits, and `scopes` is the module's
`scopeTable`. -/
def checkNames (module : String) (own : List (String × List String))
    (stmts : Array (stmt SourceRange)) (ns : Array Node) (imports : ImportFacts := {})
    (scopes : ScopeTable := scopeTable ns) : Array Rejection :=
  let ownMembers : Std.HashMap String (Std.HashSet String) :=
    own.foldl (fun m (k, names) => m.insert k (names.foldl (·.insert ·) {})) {}
  let modules : Std.HashSet String := (admittedModules.map (·.1) ++ own.map (·.1)).foldl (·.insert ·) {}
  let modulePaths : Std.HashSet String :=
    modules.fold (fun s m => (modulePrefixes m).foldl (·.insert ·) s) {}
  let c0 : NameContext := { module, ownMembers, modulePaths, modules, imports, topStmts := stmts }
  -- The module that each read of a name denotes, by scope: `import a.b` binds `a`;
  -- `import a.b as c` binds `c` to `a.b`; `from p import m` binds `m` when `p.m` is a module.
  let reads := nameReads stmts ns (table := scopes) fun pm y =>
    let q := s!"{pm}.{y}"
    if c0.isModulePath q && imports.fromRead pm y == .submodule then some q else none
  let c := { c0 with
    moduleReads := reads.modules, mixedModuleReads := reads.mixed, importedReads := reads.members
    attrBases := ns.foldl (fun s n => match n with
      | .expr (.Attribute _ v _ _) => s.insert (v.ann.start.byteIdx, v.ann.stop.byteIdx)
      | _ => s) {}
    propertyDecorators := ns.foldl (fun s n => match n with
      | .stmt (.FunctionDef _ _ _ _ decos ..) | .stmt (.AsyncFunctionDef _ _ _ _ decos ..) =>
        decos.val.foldl (fun s d => match d with
          | .Name r x _ => if x.val == "property" then s.insert r.start.byteIdx else s
          | _ => s) s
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
    zeroArgSupers := ns.foldl (fun s n => match n with
      | .expr (.Call _ (.Name r x _) args kws) =>
        if x.val == "super" && args.val.isEmpty && kws.val.isEmpty then s.insert r.start.byteIdx
        else s
      | _ => s) {} }
  let classes := ns.flatMap fun
    | .stmt (.ClassDef _ _ _ _ body ..) => checkClassDunders c body.val
    | _ => #[]
  -- A name that is a module on some runs only: its module-level checks can't follow it.
  let mixed := c.mixedModuleReads.map fun (x, r) =>
    rej c .rebinding r s!"a read of {x}, which may get a module or another value"
  ns.flatMap (checkNameNode c) ++ checkModuleDunders c stmts ns ++ classes ++ mixed

end

end StrataPython.Admission
