/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.AstWalk
public import Std.Data.HashSet

/-! # The admission pass: rules and rejections

The rules walk the AST with `StrataPython/AstWalk.lean`.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias excepthandler withitem comprehension
  match_case pattern opt_expr type_param keyword)

public section

/-- Why a construct is rejected. -/
inductive Reason where
  /-- PyHard leaves it out on purpose. -/
  | byDesign
  /-- Nothing fundamental stops it; PyHard doesn't support it yet. -/
  | notYet
  deriving DecidableEq, Repr, Inhabited

/-- A rule of the admission pass. -/
inductive Rule where
  /-- Code or a namespace used at run time: `eval`, `exec`, `compile`, `globals`, `locals`, `vars`,
  `breakpoint`, `types.FunctionType`, `type` with other than one argument. -/
  | dynamicCode
  /-- A module imported by a computed name (`__import__`, `importlib`), `from m import *`, or a module-level `__getattr__`. -/
  | dynamicImport
  /-- Threads and signals. -/
  | threadsSignals
  /-- Finalization and weak references. -/
  | finalization
  /-- Memory outside the object model, and objects rebuilt from bytes. -/
  | rawMemory
  /-- The builtins module. -/
  | builtinsModule
  /-- Frames, tracebacks and code objects, reached as attributes or through `sys`, and every
  member of `sys` other than those that only read a fact about the interpreter
  (`sysAdmittedMembers`), e.g. `sys.setrecursionlimit` or `sys.excepthook`
  (`moduleMemberDenied`). -/
  | introspection
  /-- `id`, and `is` on values whose identity CPython leaves undefined. -/
  | identity
  /-- A hash that disagrees with equality: `unsafe_hash=True` without `frozen=True`, `field(hash=True, compare=False)`. -/
  | hashing
  /-- An annotation that is not a type: Python 3.12 evaluates it. -/
  | annotations
  /-- A module used as a value, by a name or by an attribute chain, e.g. `[p.q]` after
  `import p.q`, anywhere but as the base of an attribute access. -/
  | moduleValue
  /-- A write that changes an object's set of attributes or replaces its namespace, or any use of
  an object's `__dict__`. -/
  | rigidShapes
  /-- A write to `__class__` or `__bases__` in a function, a lambda or a generator expression. -/
  | frozenClassGraph
  /-- An override that bypasses the class hierarchy or a builtin collection's own lookup. -/
  | mroBypass
  /-- A class body whose names depend on run-time values, or that binds a name twice. -/
  | classNamespace
  /-- A metaclass: a class that derives from `type`, the `metaclass=` keyword, or a hook that
  only a metaclass uses, such as `__prepare__`. -/
  | metaclass
  /-- A second binding of a name that class declarations rely on, or a binding of a builtin's
  name where a class statement can see it. -/
  | rebinding
  /-- Modules of the program that import each other in a cycle. -/
  | importCycle
  /-- A module that has no model or spec yet. The pass reads no spec of a CPython module other
  than `sys` and `json` (`readsModelOf`), e.g. of `timeit`. -/
  | unmodelledModule
  /-- A member of an admitted module that has no model yet. -/
  | unmodelledMember
  /-- A builtin that has no model yet. -/
  | unmodelledBuiltin
  /-- A dunder attribute or method that has no model yet. -/
  | unmodelledDunder
  /-- `getattr` or `hasattr` with a computed attribute name. -/
  | computedName
  /-- A class base the pass can't resolve, e.g. `class C(*bases)` or `class C(make())`. -/
  | computedBase
  /-- A user `__eq__`, `__ne__` or `__hash__`, until their verified form exists. -/
  | userEquality
  /-- A binding of the attribute `keys` on a program object: a method, a class attribute, a
  `__slots__` entry, a dataclass field or a write. CPython calls an object's `keys` for `f(**o)`,
  `dict(o)` and `d.update(o)`, which the rules don't model. -/
  | keysBinding
  /-- A construct of the Python syntax that no rule admits yet (`checkSyntax`). -/
  | unmodelledSyntax
  /-- A module that CPython 3.12's compiler refuses for a reason that the translator's scope
  pass finds (`Dyn.PyScope.analyze`): a `global` or `nonlocal` declaration that conflicts with a
  parameter, a use or another declaration; a duplicate parameter or keyword argument; a misplaced
  starred target; an assignment expression where CPython forbids it in a comprehension; `import
  *` in a function; `yield`, `return`, `break` or `continue` outside their place; and a bare
  `except:` that isn't last. It also covers a binding of `__debug__` (`debugBindings`). The parser
  (`py_to_strata`) refuses every module that the compiler refuses, so this rule matters for an AST
  that doesn't come through it, e.g. a `.ion` file that `pydyn` or `pyAnalyze` reads. It misses
  the compiler's other errors, e.g. `x = *a`, which `unmodelled-syntax` rejects. -/
  | syntaxError
  /-- A loop over a dict or set that PyLate v0 finds certainly changes its keys and then takes
  another step, where CPython raises RuntimeError. Nothing proves that PyLate v0 sees every raise,
  so this may also reject a program that raises before the loop. -/
  | mutationDuringIteration
  /-- Iteration through `__getitem__` without `__iter__`, which PyLate v0 finds. -/
  | getitemIteration
  /-- A TypedDict operation that changes its declared shape, which PyLate v0 finds. -/
  | typedDictShape
  deriving DecidableEq, Repr, Inhabited

/-- The rule's ID in diagnostics and tests. -/
def Rule.id : Rule → String
  | .dynamicCode => "dynamic-code"
  | .dynamicImport => "dynamic-import"
  | .threadsSignals => "threads-signals"
  | .finalization => "finalization"
  | .rawMemory => "raw-memory"
  | .builtinsModule => "builtins-module"
  | .introspection => "introspection"
  | .identity => "identity"
  | .hashing => "hashing"
  | .annotations => "annotations"
  | .moduleValue => "module-value"
  | .rigidShapes => "rigid-shapes"
  | .frozenClassGraph => "frozen-class-graph"
  | .mroBypass => "mro-bypass"
  | .classNamespace => "class-namespace"
  | .metaclass => "metaclass"
  | .rebinding => "rebinding"
  | .importCycle => "import-cycle"
  | .unmodelledModule => "unmodelled-module"
  | .unmodelledMember => "unmodelled-member"
  | .unmodelledBuiltin => "unmodelled-builtin"
  | .unmodelledDunder => "unmodelled-dunder"
  | .computedName => "computed-name"
  | .computedBase => "computed-base"
  | .userEquality => "user-equality"
  | .keysBinding => "keys-binding"
  | .unmodelledSyntax => "unmodelled-syntax"
  | .syntaxError => "syntax-error"
  | .mutationDuringIteration => "mutation-during-iteration"
  | .getitemIteration => "getitem-iteration"
  | .typedDictShape => "typed-dict-shape"

/-- Every rule (`Rule.mem_all`). -/
def Rule.all : List Rule :=
  [.dynamicCode, .dynamicImport, .threadsSignals, .finalization, .rawMemory, .builtinsModule,
   .introspection, .identity, .hashing, .annotations, .moduleValue, .rigidShapes,
   .frozenClassGraph, .mroBypass, .classNamespace, .metaclass, .rebinding, .importCycle,
   .unmodelledModule, .unmodelledMember, .unmodelledBuiltin, .unmodelledDunder, .computedName,
   .computedBase, .userEquality, .keysBinding, .unmodelledSyntax, .syntaxError,
   .mutationDuringIteration, .getitemIteration,
   .typedDictShape]

/-- `Rule.all` lists every rule. -/
theorem Rule.mem_all (r : Rule) : r ∈ Rule.all := by
  cases r <;> simp [Rule.all]

/-- What the rule rejects, in a few words, for the docs. -/
def Rule.summary : Rule → String
  | .dynamicCode => "code or a namespace used at run time: `eval`, `exec`, `compile`, `globals`, `locals`, `vars`, `breakpoint`, `types.FunctionType`, `type` with other than one argument"
  | .dynamicImport => "a module imported by a computed name, `from m import *`, or a module-level `__getattr__`"
  | .threadsSignals => "threads and signals"
  | .finalization => "finalization and weak references"
  | .rawMemory => "memory outside the object model, and objects rebuilt from bytes"
  | .builtinsModule => "the builtins module"
  | .introspection =>
    "frames, tracebacks, code objects, `__self__`, every member of `sys` but those that only read a fact about the interpreter (`sysAdmittedMembers`), e.g. `sys.version_info` and `sys.getrecursionlimit`, also one that a model of `sys` declares, and every member of a module below `sys`, e.g. `sys.monitoring.register_callback`. So `sys.modules`, `sys.setrecursionlimit`, `sys.settrace`, `sys.excepthook` and an unknown member such as `sys.foo` are rejected. On a program object, such a name is an ordinary attribute"
  | .identity => "`id`, and `is` on values whose identity CPython leaves undefined"
  | .hashing => "a hash that disagrees with equality"
  | .annotations => "an annotation that is not a type"
  | .moduleValue => "a module used as a value"
  | .rigidShapes => "a write that adds or deletes an attribute, any use of an object's `__dict__` (a read too), or a write to another module's attribute"
  | .frozenClassGraph => "a write to `__class__` or `__bases__` in a function"
  | .mroBypass => "an override that bypasses the class hierarchy, or a name that a subclass of a builtin collection defines and that the collection has or that its C code calls, e.g. `upper` on a `str` subclass or `__missing__` on a `dict` subclass"
  | .classNamespace => "a class body whose names depend on run-time values, or that binds a name twice"
  | .metaclass => "a metaclass"
  | .rebinding => "a second binding of a name that class declarations rely on, or of a builtin's name where a class statement can see it"
  | .importCycle => "modules of the program that import each other in a cycle"
  | .unmodelledModule => "a module that has no model or spec yet, also a package that has none itself, whatever the modules below it have"
  | .unmodelledMember => "a member of an admitted module that has no model yet"
  | .unmodelledBuiltin => "a builtin that has no model yet, `print` with `file=` or `**`, which calls the write method of the object that it gets, and `print` other than as a callee, where a call that the rules don't see may pass it `file=`"
  | .unmodelledDunder => "a dunder attribute or method that has no model yet, and `__mro__` other than on a program class"
  | .computedName => "`getattr` or `hasattr` with a computed attribute name"
  | .computedBase => "a class base that the pass can't resolve"
  | .userEquality => "a user `__eq__`, `__ne__` or `__hash__`"
  | .keysBinding => "a binding of `keys` on a program object: a method, a class attribute, a `__slots__` entry, a dataclass field or a write. CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the rules don't model; a write by a computed name is the analysis-based rule `computed-attribute-name`"
  | .unmodelledSyntax => "a construct of the Python syntax that no rule admits yet: `try` with `except*`, a t-string, the `!a` conversion of an f-string field, a format spec with a nested replacement field, e.g. `f\"{x:>{w}}\"`, a literal `%` format with a `%(name)` field, or with no positional field and a right operand that isn't a tuple display, which CPython reads as a mapping, a `%` whose left operand isn't a str literal and whose right operand isn't a tuple display, a number or a str literal, which CPython reads by its type, a str constant that may hold a lone surrogate code point, and `*` other than in a call's arguments, an element of a list, tuple or set display that isn't a subscript's index, e.g. `d[*i]`, or an element of an assignment target, and `*` anywhere in a `del` target; and a module whose AST's positions may not be the byte offsets of its source text, or don't nest as its tree does, which the rules compare to tell nodes apart and to nest them: a module that comes without its text, or whose text has a carriage return that no line feed follows or a coding declaration of an encoding that may decode it otherwise than UTF-8 does, one whose AST gives two names, import aliases, parameters, `def` or `class` statements, lambdas or comprehensions one start, and one whose nodes lie, by their ranges, in other nodes than the tree puts them in, or whose statements don't follow the tree's order"
  | .syntaxError => "a module that CPython 3.12's compiler refuses for a reason that the translator's scope pass finds: a conflicting `global` or `nonlocal`, a duplicate parameter or keyword argument, a misplaced starred target, a forbidden assignment expression in a comprehension, `import *` in a function, a misplaced `yield`, `return`, `break` or `continue`, or a bare `except:` that isn't last; or a binding of `__debug__`, which the pass finds itself. The parser refuses every module that the compiler refuses; this rule covers an AST that doesn't come through it, e.g. a `.ion` input"
  | .mutationDuringIteration => "a loop over a dict or set that PyLate v0 finds certainly changes its keys and then takes another step, where CPython raises RuntimeError. Nothing proves that PyLate v0 sees every raise, so this may also reject a program that raises before the loop"
  | .getitemIteration => "iteration through `__getitem__` without `__iter__`"
  | .typedDictShape => "a TypedDict operation that changes its declared shape"

/-- Where the rule comes from: the restriction IDs of docs/PyHardInputRestrictions.md §3, such as
CGEN-2; a section of POMAD (StrataPython/Admission/PyLateV0/doc/POMAD.md); CPython 3.12's
compiler; or the admission pass's own design, in docs/PythonToDyn.md §11. -/
def Rule.source : Rule → String
  | .dynamicCode => "CGEN-1, CGEN-4"
  | .introspection => "REFL-2"
  | .identity => "EQHS-2, EQHS-3"
  | .hashing | .userEquality => "EQHS-1"
  | .annotations => "ANNO-1"
  | .rigidShapes => "POMAD §4.9; SHAPE-1"
  | .classNamespace => "POMAD §5.2"
  | .frozenClassGraph => "POMAD §5.2; SHAPE-3"
  | .mroBypass => "POMAD §5.2; SHAPE-4"
  | .builtinsModule | .rebinding => "REFL-3"
  | .unmodelledDunder => "SHAPE-6"
  | .unmodelledBuiltin => "SHAPE-8"
  | .metaclass => "CGEN-3, SHAPE-5"
  | .dynamicImport => "POMAD §5.5; CGEN-9"
  | .threadsSignals | .finalization | .rawMemory | .importCycle | .getitemIteration => "POMAD §5.5"
  | .computedName => "POMAD §4.7; REFL-1"
  | .computedBase => "SHAPE-7"
  | .unmodelledModule | .unmodelledMember => "CGEN-9, CMPR-5"
  | .syntaxError => "CPython 3.12's compiler"
  | .mutationDuringIteration => "CMPR-3"
  | .typedDictShape => "POMAD §4.9"
  | .moduleValue | .keysBinding | .unmodelledSyntax => "docs/PythonToDyn.md §11"

/-- Whether the rule rejects by design or not yet. -/
def Rule.reason : Rule → Reason
  | .unmodelledModule | .unmodelledMember | .unmodelledBuiltin | .unmodelledDunder | .computedName | .computedBase | .userEquality | .keysBinding | .unmodelledSyntax => .notYet
  | .dynamicCode | .dynamicImport | .threadsSignals | .finalization | .rawMemory | .builtinsModule
  | .introspection | .identity | .hashing | .annotations | .moduleValue | .rigidShapes
  | .frozenClassGraph | .mroBypass | .classNamespace | .metaclass | .rebinding | .importCycle
  | .syntaxError | .mutationDuringIteration | .getitemIteration | .typedDictShape => .byDesign

/-- A rejected construct. -/
structure Rejection where
  rule : Rule
  /-- The module the construct is in. -/
  module : String
  /-- The construct, e.g. `eval`, `import threading` or `from os.path import *`. -/
  message : String
  range : SourceRange
  deriving Repr, Inhabited

/-- Why the construct is rejected. -/
def Rejection.reason (r : Rejection) : Reason := r.rule.reason

/-- A statement or an expression of the module. -/
abbrev Node := StrataPython.AstWalk.Node SourceRange

export StrataPython.AstWalk (walkStmts walkStmt walkExpr nodes ann_mem_sizeOf)

open scoped StrataPython.AstWalk

/-! ## Helpers for the rules -/

/-- Whether `r` lies within `outer`. -/
def within (r outer : SourceRange) : Bool :=
  outer.start.byteIdx ≤ r.start.byteIdx && r.stop.byteIdx ≤ outer.stop.byteIdx

/-- Whether an expression context writes or deletes. -/
def isWrite : StrataPython.expr_context SourceRange → Bool
  | .Store _ | .Del _ => true
  | .Load _ => false

/-- The text of a string literal. -/
def strLit? : expr SourceRange → Option String
  | .Constant _ (.ConString _ s) _ => some s.val
  | _ => none

/-- The first segment of a dotted module name. -/
def topModule (name : String) : String :=
  (name.splitOn ".").headD name

/-- An import alias as written: `x` or `x as y`. -/
def aliasText : alias SourceRange → String
  | .mk_alias _ n as => match as.val with
    | some a => s!"{n.val} as {a.val}"
    | none => n.val

/-- Whether a name is a dunder, `__x__`. -/
def isDunder (n : String) : Bool :=
  n.length > 4 && n.startsWith "__" && n.endsWith "__"

/-- The names, import aliases, parameters, `def` and `class` statements, lambdas and
comprehensions among the nodes `ns` (`AstWalk.nodes`) that start at a byte where one of them before
it starts. The rules key these nodes by their start offsets, e.g. a read of a name and the import
that binds it, or a class by its statement's start, so they require what CPython's parser gives:
each of them starts at a byte of its own. An AST from elsewhere, e.g. from a rewrite that gives an
import alias a zero-width range at a later read of its name, may break this, and then a read could
take another node's verdict; `check` rejects such a module. -/
def sharedStarts (ns : Array (AstWalk.Node SourceRange)) : Array SourceRange := Id.run do
  let argRanges (args : arguments SourceRange) : Array SourceRange :=
    let .mk_arguments _ posonly ps vararg kwonly _ kwarg _ := args
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).map fun
      | .mk_arg r .. => r
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array SourceRange := #[]
  for n in ns do
    let rs : Array SourceRange := match n with
      | .expr (.Name r ..) | .stmt (.ClassDef r ..) | .expr (.ListComp r ..) | .expr (.SetComp r ..)
      | .expr (.DictComp r ..) | .expr (.GeneratorExp r ..) => #[r]
      | .stmt (.Import _ as) | .stmt (.ImportFrom _ _ as _) => as.val.map fun | .mk_alias r .. => r
      | .stmt (.FunctionDef r _ args ..) | .stmt (.AsyncFunctionDef r _ args ..)
      | .expr (.Lambda r args _) => #[r] ++ argRanges args
      | _ => #[]
    for r in rs do
      if seen.contains r.start.byteIdx then out := out.push r
      else seen := seen.insert r.start.byteIdx
  return out

/-! ## The module's source text and the AST's positions

The AST's exporter gives each node the byte offset where its line starts, counting lines at line
feeds, plus CPython's column, which counts the UTF-8 bytes of the decoded line. These are the
node's byte offsets in the module's source text when the text has no carriage return that no line
feed follows (CPython ends a line there) and is UTF-8 as CPython decodes it: no coding declaration
names another encoding, unless the text is ASCII and the encoding is ASCII or Latin-1, which
decode ASCII bytes as themselves. A byte order mark at the start, which CPython's columns don't
count, puts every position of the first line three bytes before its text; the positions keep
their order and their nesting. The nesting check (`nestingProblem?`) checks that the nodes nest as
the tree does and lie in their order, so the pass trusts nothing about the AST's positions
(`Module`). -/

/-- The encoding that a coding declaration of `name` names (PEP 263), as CPython's tokenizer reads
the name (`get_normal_name`): `some true` for UTF-8, `some false` for ASCII or Latin-1, which
decode ASCII bytes as themselves, and `none` for any other. -/
def declaredEncoding (name : String) : Option Bool :=
  let n := String.ofList (name.toList.map fun ch => if ch == '_' then '-' else ch.toLower)
  let family (base : String) : Bool := n == base || n.startsWith (base ++ "-")
  if family "utf-8" || n == "utf8" then some true
  else if family "latin-1" || family "iso-8859-1" || family "iso-latin-1" || n == "ascii" ||
      n == "us-ascii" then some false
  else none

/-- Whether `c` may come before a coding declaration's `#` on its line (PEP 263): a space, a tab or
a form feed. -/
def codingBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\x0c'

/-- The encoding name of the coding declaration on the line `line`, as CPython 3.12's tokenizer
reads it (PEP 263, `get_coding_spec`): the line's first character other than spaces, tabs and form
feeds is `#`, and some text after it holds `coding:` or `coding=`, then spaces or tabs, then a
non-empty run of ASCII letters, digits, `-`, `_` and `.`, the name. The first such name of the line
counts, e.g. `utf-8` in `# coding: utf-8, not coding: cp1252`. -/
def codingName? (line : String) : Option String :=
  match line.toList.dropWhile codingBlank with
  | '#' :: rest => go rest
  | _ => none
where
  /-- The name after `coding:` or `coding=` at the start of `cs`, if any. -/
  nameAt? (cs : List Char) : Option String :=
    match cs with
    | 'c' :: 'o' :: 'd' :: 'i' :: 'n' :: 'g' :: sep :: tail =>
      let name := (tail.dropWhile fun ch => ch == ' ' || ch == '\t').takeWhile fun ch =>
        (ch.isAlphanum && ch.toNat < 128) || ch == '-' || ch == '_' || ch == '.'
      if (sep == ':' || sep == '=') && !name.isEmpty then some (String.ofList name) else none
    | _ => none
  /-- The first name after `coding:` or `coding=` in `cs`. -/
  go : List Char → Option String
    | [] => none
    | c :: rest => match nameAt? (c :: rest) with
      | some name => some name
      | none => go rest

/-- Whether CPython 3.12's tokenizer looks for a coding declaration on the line after `line`, the
first line, which holds none: `line` is blank or a comment, i.e. after its spaces, tabs and form
feeds comes `#`, a carriage return or the line's end. -/
def blankOrComment (line : String) : Bool :=
  match line.toList.dropWhile codingBlank with
  | [] | '#' :: _ | '\r' :: _ => true
  | _ => false

/-- Why the AST's positions of a module whose statements are `stmts` and whose source text is
`source` may not be the nodes' byte offsets in `source`, each with where: a text that is missing,
the first carriage return that no line feed follows, and the coding declaration that CPython 3.12
reads, if its encoding may decode the text otherwise than UTF-8 does (`declaredEncoding`). CPython
reads the declaration of the first line, after a byte order mark, if it has one (`codingName?`), or
else that of the second line, if the first line is blank or a comment (`blankOrComment`). -/
def sourceFormProblems (stmts : Array (stmt SourceRange)) (source : String) :
    Array (SourceRange × String) := Id.run do
  if source.isEmpty then
    return if stmts.isEmpty then #[] else
      #[(SourceRange.none, "the module comes without its source text, so the pass can't check the AST's positions")]
  let bytes := source.toUTF8
  let at_ (i : Nat) : SourceRange := ⟨⟨i⟩, ⟨i⟩⟩
  let mut out : Array (SourceRange × String) := #[]
  -- The ends of the first two lines.
  let mut lineEnds : Array Nat := #[]
  for i in [0:bytes.size] do
    let b := bytes[i]?
    if b == some 10 && lineEnds.size < 2 then lineEnds := lineEnds.push i
    if b == some 13 && bytes[i + 1]? != some 10 then
      out := out.push (at_ i, "a carriage return that no line feed follows: CPython ends a line there, but the AST's positions count lines only at line feeds")
      break
  let ascii := bytes.data.all (· < 128)
  let ends := if lineEnds.size < 2 then lineEnds.push bytes.size else lineEnds
  let mut lineStart := 0
  for lineEnd in ends.extract 0 2 do
    let line := (String.fromUTF8? (bytes.extract lineStart lineEnd)).getD ""
    let line := if lineStart == 0 then (line.dropPrefix "\uFEFF").toString else line
    match codingName? line with
    | some name =>
      let ok := match declaredEncoding name with
        | some utf8 => utf8 || ascii
        | none => false
      if !ok then
        out := out.push (⟨⟨lineStart⟩, ⟨lineEnd⟩⟩, s!"the coding declaration {name}: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8")
      break
    | none => if !blankOrComment line then break
    lineStart := lineEnd + 1
  return out

/-- The places where the pattern `p` captures `__debug__`, which CPython 3.12's compiler refuses
("cannot assign to __debug__"): a capture, a star or an `as` name, a mapping's rest name, and a
keyword attribute of a class pattern, e.g. `case C(__debug__=x)`. -/
def debugCaptures (p : pattern SourceRange) : Array SourceRange :=
  let debug (n : Option (Ann String SourceRange)) : Bool := (n.map (·.val == "__debug__")).getD false
  match p with
  | .MatchValue .. | .MatchSingleton .. => #[]
  | .MatchSequence _ ps => ps.val.attach.flatMap fun ⟨q, _⟩ => debugCaptures q
  | .MatchOr _ ps => ps.val.attach.flatMap fun ⟨q, _⟩ => debugCaptures q
  | .MatchMapping sr _ ps rest =>
    (ps.val.attach.flatMap fun ⟨q, _⟩ => debugCaptures q) ++ (if debug rest.val then #[sr] else #[])
  | .MatchClass sr _ ps kws kps =>
    (ps.val.attach.flatMap fun ⟨q, _⟩ => debugCaptures q) ++
      (kps.val.attach.flatMap fun ⟨q, _⟩ => debugCaptures q) ++
      (if kws.val.any (·.val == "__debug__") then #[sr] else #[])
  | .MatchStar sr n => if debug n.val then #[sr] else #[]
  | .MatchAs sr inner n =>
    (match _h : inner.val with
      | some q => debugCaptures q
      | none => #[]) ++ (if debug n.val then #[sr] else #[])
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The places where `stmts` binds or deletes `__debug__`, which CPython 3.12's compiler refuses
("cannot assign to __debug__"): a name that is stored or deleted, an attribute that is stored
(`x.__debug__ = v`), a parameter, a type parameter, a keyword argument, an import alias, a function
or class name, and the name of an `except` clause. `del x.__debug__`, `x.__debug__ += v` and
`import a.__debug__`, which the compiler accepts, aren't among them. A `match` pattern's
captures are `debugCaptures`. -/
def debugBindings (stmts : Array (stmt SourceRange)) : Array SourceRange :=
  let debug (s : String) : Bool := s == "__debug__"
  let argRanges (args : arguments SourceRange) : Array SourceRange :=
    let .mk_arguments _ posonly ps vararg kwonly _ kwarg _ := args
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).filterMap fun
      | .mk_arg r n .. => if debug n.val then some r else none
  let keywordRanges (kws : Ann (Array (keyword SourceRange)) SourceRange) : Array SourceRange :=
    kws.val.filterMap fun
      | .mk_keyword r k _ => if (k.val.map (debug ·.val)).getD false then some r else none
  let typeParamRanges (tps : Ann (Array (type_param SourceRange)) SourceRange) : Array SourceRange :=
    tps.val.filterMap fun
      | .TypeVar r n .. | .ParamSpec r n _ | .TypeVarTuple r n _ =>
        if debug n.val then some r else none
  -- `import a.b` binds `a`, and `from m import b` binds `b`.
  let aliasRanges (as : Ann (Array (alias SourceRange)) SourceRange) (dotted : Bool) :
      Array SourceRange :=
    as.val.filterMap fun
      | .mk_alias r n asname =>
        let bound := match asname.val with
          | some a => a.val
          | none => if dotted then (n.val.splitOn ".").headD n.val else n.val
        if debug bound then some r else none
  let nodes := AstWalk.nodes stmts
  -- The attribute targets of augmented assignments, which the compiler doesn't check.
  let augmented : Std.HashSet (Nat × Nat) := nodes.foldl (fun s n => match n with
    | .stmt (.AugAssign _ (.Attribute r ..) _ _) => s.insert (r.start.byteIdx, r.stop.byteIdx)
    | _ => s) {}
  nodes.flatMap fun
    | .expr (.Name r x (.Store _)) | .expr (.Name r x (.Del _)) => if debug x.val then #[r] else #[]
    | .expr (.Attribute r _ x (.Store _)) =>
      if debug x.val && !augmented.contains (r.start.byteIdx, r.stop.byteIdx) then #[r] else #[]
    | .expr (.Lambda _ args _) => argRanges args
    | .expr (.Call _ _ _ kws) => keywordRanges kws
    | .stmt (.FunctionDef r n args _ _ _ _ tps) | .stmt (.AsyncFunctionDef r n args _ _ _ _ tps) =>
      (if debug n.val then #[r] else #[]) ++ argRanges args ++ typeParamRanges tps
    | .stmt (.ClassDef r n _ kws _ _ tps) =>
      (if debug n.val then #[r] else #[]) ++ keywordRanges kws ++ typeParamRanges tps
    | .stmt (.TypeAlias _ _ tps _) => typeParamRanges tps
    | .stmt (.Match _ _ cases) => cases.val.flatMap fun
      | .mk_match_case _ p _ _ => debugCaptures p
    | .stmt (.Import _ as) => aliasRanges as true
    | .stmt (.ImportFrom _ _ as _) => aliasRanges as false
    | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) =>
      hs.val.filterMap fun
        | .ExceptHandler r _ n _ => if (n.val.map (debug ·.val)).getD false then some r else none
    | _ => #[]

/-- `xs` sorted by the strict order `lt`, stably, by a merge sort, which takes O(n log n) steps on
every input; `Array.qsort` takes O(n²) on some, e.g. on many equal keys. -/
def sortArray {α : Type} (xs : Array α) (lt : α → α → Bool) : Array α :=
  (xs.toList.mergeSort fun a b => !lt b a).toArray

/-- The outermost of `rs`, sorted by start: nested ranges are dropped. -/
def outermost (rs : Array SourceRange) : Array SourceRange :=
  let sorted := sortArray rs (fun a b => a.start.byteIdx < b.start.byteIdx ||
    (a.start.byteIdx == b.start.byteIdx && a.stop.byteIdx > b.stop.byteIdx))
  sorted.foldl (fun acc r => match acc.back? with
    | some last => if within r last then acc else acc.push r
    | none => acc.push r) #[]

/-- Whether `r` lies within one of `rs`, which are disjoint and sorted by start. -/
def withinAny (rs : Array SourceRange) (r : SourceRange) : Bool :=
  go 0 rs.size
where
  /-- Binary search for the last range starting at or before `r` in `[lo, hi)`. -/
  go (lo hi : Nat) : Bool :=
    if _h : lo < hi then
      let mid := (lo + hi) / 2
      match rs[mid]? with
      | some m =>
        if m.start.byteIdx ≤ r.start.byteIdx then
          if _h1 : hi - lo = 1 then within r m else go mid hi
        else go lo mid
      | none => false
    else false
  termination_by hi - lo
  decreasing_by all_goals omega

/-- What bound a name. -/
inductive BindingSource where
  /-- A `class` statement. -/
  | cls
  /-- A `def` statement. -/
  | fn
  /-- `import m`, or `import a.b` binding `a`: the module's dotted name. -/
  | importModule (path : String)
  /-- `from m import x`, or `import m.x as y`: the module and the member. -/
  | importMember (module name : String)
  /-- `x = e` with a single name target. -/
  | assign (value : expr SourceRange)
  /-- Any other binding: a parameter, a `for` target, `with … as`, `except … as`, a walrus,
  `del`, a match capture. -/
  | other
  deriving Inhabited

/-- One name a statement binds in its scope: its range, and for a `def` or a `class` its
decorators. -/
structure Binding where
  name : String
  range : SourceRange
  decorators : Array (expr SourceRange) := #[]
  isDef : Bool := false
  /-- Bound by an import. -/
  fromImport : Bool := false
  source : BindingSource := .other

/-- The names a statement binds in its own scope (a module or class body). -/
def bindings (s : stmt SourceRange) : Array Binding :=
  -- A walrus in a header (decorators, defaults, annotations, bases) binds in this scope.
  let headerWalrus (exprs : Array (expr SourceRange)) : Array Binding :=
    let ns := exprs.foldl walkExpr #[]
    let lambdas := outermost <| ns.filterMap fun
      | .expr (.Lambda _ _ body) => some body.ann
      | .expr (.ListComp r ..) | .expr (.SetComp r ..) | .expr (.DictComp r ..)
      | .expr (.GeneratorExp r ..) => some r
      | _ => none
    ns.filterMap fun
      | .expr (.NamedExpr _ (.Name r n _) _) =>
        if withinAny lambdas r then none else some { name := n.val, range := r }
      | _ => none
  match s with
  | .FunctionDef r n args _ decos ret .. | .AsyncFunctionDef r n args _ decos ret .. =>
    let header := match args with
      | .mk_arguments _ _ _ _ _ kwDefaults _ defaults =>
        decos.val ++ defaults.val ++ ret.val.toArray ++
          kwDefaults.val.filterMap fun | .some_expr _ e => some e | .missing_expr _ => none
    headerWalrus header ++ #[{ name := n.val, range := r, decorators := decos.val, isDef := true }]
  | .ClassDef r n bases _ _ decos _ =>
    headerWalrus (decos.val ++ bases.val) ++ #[{ name := n.val, range := r }]
  | .Import _ names | .ImportFrom _ _ names _ =>
    names.val.map fun a => match a with
      | .mk_alias r n as =>
        { name := (as.val.map (·.val)).getD (topModule n.val), range := r, fromImport := true }
  | .AnnAssign _ _ _ v _ => if v.val.isNone then #[] else bindingsOf s
  | s => bindingsOf s
where
  /-- The names that a statement other than a `def`, `class` or import writes in its scope. -/
  bindingsOf (s : stmt SourceRange) : Array Binding :=
    -- Names written in this scope: not inside a `lambda` or a comprehension.
    let ns := walkStmt #[] s
    let nested := outermost <| ns.filterMap fun
      | .expr (.Lambda r ..) | .expr (.ListComp r ..) | .expr (.SetComp r ..)
      | .expr (.DictComp r ..) | .expr (.GeneratorExp r ..) => some r
      | _ => none
    ns.filterMap fun
      | .expr (.Name r n ctx) =>
        if isWrite ctx && !withinAny nested r then some { name := n.val, range := r }
        else none
      | _ => none

/-- The range of a statement list, from its first statement, or that statement's first decorator,
to its last statement's end. A `def` or `class` statement's range starts after its decorators,
which CPython evaluates in the scope around the statement. -/
def blockRange? (body : Array (stmt SourceRange)) : Option SourceRange :=
  match body[0]?, body.back? with
  | some first, some last =>
    let decorators := match first with
      | .FunctionDef _ _ _ _ decos .. | .AsyncFunctionDef _ _ _ _ decos ..
      | .ClassDef _ _ _ _ _ decos _ => decos.val
      | _ => #[]
    let start := match (decorators[0]? : Option (expr SourceRange)) with
      | some d =>
        if d.ann.start.byteIdx < first.ann.start.byteIdx then d.ann.start else first.ann.start
      | none => first.ann.start
    some ⟨start, last.ann.stop⟩
  | _, _ => none

/-- The range of a scope's body that a statement opens: a function's or class's body, a
`lambda`'s body, or a comprehension. Names bound there are not bound in the enclosing scope. -/
def innerScope? : Node → Option SourceRange
  | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..)
  | .stmt (.ClassDef _ _ _ _ body ..) => blockRange? body.val
  | .expr (.Lambda _ _ e) => some e.ann
  | .expr (.ListComp r ..) | .expr (.SetComp r ..) | .expr (.DictComp r ..)
  | .expr (.GeneratorExp r ..) => some r
  | _ => none

/-- The names a pattern captures, with their ranges. -/
def patternCaptures (p : pattern SourceRange) : Array (String × SourceRange) :=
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

/-- What the bindings of some nodes depend on, each fact by a name's start. -/
structure BindingFacts where
  /-- The targets of walruses (`:=`). -/
  walrus : Std.HashSet Nat := {}
  /-- The names of `x: int` with no value, which bind nothing, but make the name a local of a
  function (`nodeBindings`). -/
  declared : Std.HashSet Nat := {}
  /-- The value of each assignment to a single name. -/
  assigned : Std.HashMap Nat (expr SourceRange) := {}

/-- `f` with the facts that the node `n` gives. -/
def BindingFacts.add (f : BindingFacts) : Node → BindingFacts
  | .expr (.NamedExpr _ t _) => { f with walrus := f.walrus.insert t.ann.start.byteIdx }
  | .stmt (.AnnAssign _ (.Name r ..) _ v _) =>
    if v.val.isNone then { f with declared := f.declared.insert r.start.byteIdx } else f
  | .stmt (.Assign _ ts v _) => match ts.val with
    | #[.Name r _ _] => { f with assigned := f.assigned.insert r.start.byteIdx v }
    | _ => f
  | _ => f

/-- The binding facts of the nodes `ns`. -/
def bindingFacts (ns : Array Node) : BindingFacts :=
  ns.foldl BindingFacts.add {}

/-- The bindings that the node `n` makes, given the facts `f` of its module or body: an
assignment or another store, a `def`, a `class`, an import, an `except … as` or a match
capture. With `declaredLocal`, for a function's body, an annotation without a value, `x: int`,
counts too, with no value: it binds nothing, but CPython 3.12 makes `x` a local of the function,
so a read of `x` there raises UnboundLocalError instead of reading a global `x`. -/
def nodeBindings (f : BindingFacts) (declaredLocal : Bool := false) : Node → Array Binding
  | .stmt (.FunctionDef r n _ _ decos ..) | .stmt (.AsyncFunctionDef r n _ _ decos ..) =>
    #[{ name := n.val, range := r, decorators := decos.val, isDef := true, source := .fn }]
  | .stmt (.ClassDef r n _ _ _ decos _) =>
    #[{ name := n.val, range := r, decorators := decos.val, source := .cls }]
  | .stmt (.Import _ names) =>
    names.val.map fun a => match a with
      | .mk_alias r n as =>
        -- `import p.q as x` binds `x` to `p`'s attribute `q` (CPython's `IMPORT_FROM`), as
        -- `from p import q` does: the submodule `p.q` only if `p` doesn't bind `q`.
        let segs := n.val.splitOn "."
        { name := (as.val.map (·.val)).getD (topModule n.val), range := r, fromImport := true,
          source := match as.val, segs.getLast? with
            | some _, some last =>
              if segs.length > 1 then .importMember (".".intercalate segs.dropLast) last
              else .importModule n.val
            | _, _ => .importModule (topModule n.val) }
  | .stmt (.ImportFrom _ m names _) =>
    names.val.map fun a => match a with
      | .mk_alias r n as =>
        { name := (as.val.map (·.val)).getD n.val, range := r, fromImport := true,
          source := .importMember ((m.val.map (·.val)).getD "") n.val }
  | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) =>
    hs.val.filterMap fun h => match h with
      | .ExceptHandler r _ n _ => n.val.map fun n => { name := n.val, range := r }
  | .stmt (.Match _ _ cases) =>
    cases.val.flatMap fun c => match c with
      | .mk_match_case _ p _ _ => (patternCaptures p).map fun (n, r) => { name := n, range := r }
  | .expr (.Name r n ctx) =>
    if isWrite ctx && (declaredLocal || !f.declared.contains r.start.byteIdx) then
      #[{ name := n.val, range := r,
          source := match f.assigned.get? r.start.byteIdx with
            | some v => .assign v
            | none => .other }]
    else #[]
  | _ => #[]

/-- Every binding of a scope whose body is `body`, in order: assignments and other stores,
`def`, `class`, imports and `except … as`, and for a function's body (`declaredLocal`), the
annotations without a value (`nodeBindings`). Bindings inside nested scopes are left out. -/
def scopeBindings (body : Array (stmt SourceRange)) (declaredLocal : Bool := false) :
    Array Binding :=
  let ns := nodes body
  let inner := outermost (ns.filterMap innerScope?)
  -- A walrus in a comprehension binds in the enclosing scope (PEP 572), so only function,
  -- class and lambda bodies hide it.
  let bodies := outermost (ns.filterMap fun n => match n with
    | .expr (.ListComp ..) | .expr (.SetComp ..) | .expr (.DictComp ..)
    | .expr (.GeneratorExp ..) => none
    | n => innerScope? n)
  let f := bindingFacts ns
  (ns.flatMap (nodeBindings f declaredLocal)).filter fun b =>
    if f.walrus.contains b.range.start.byteIdx then !withinAny bodies b.range
    else !withinAny inner b.range


/-! ## The names of every scope -/

/-- What a function's or class's body binds and declares in its own statements, outside its
nested scopes. -/
structure ScopeNames where
  /-- The bindings, in order, as `scopeBindings` gives them. -/
  bindings : Array Binding := #[]
  /-- The names that `global` declares. -/
  globals : Std.HashSet String := {}
  /-- The names that `global` or `nonlocal` declare. -/
  outside : Std.HashSet String := {}
  /-- The class statements. -/
  classes : Array (stmt SourceRange) := #[]
  /-- Whether a class statement lies anywhere in the body, also in a nested scope. -/
  hasClass : Bool := false

/-- The `ScopeNames` of every function's and class's body of a module, by the body's range
(`innerScope?`) as `(start, stop)`. -/
abbrev ScopeTable := Std.HashMap (Nat × Nat) ScopeNames

/-- The names of the body `body` in `t`, or empty names if `t` doesn't hold the body. -/
def ScopeTable.names (t : ScopeTable) (body : Array (stmt SourceRange)) : ScopeNames :=
  ((blockRange? body).bind fun r => t.get? (r.start.byteIdx, r.stop.byteIdx)).getD {}

/-- A scope that is open in `scopeTable`'s pass: its range (`innerScope?`), whether it is a
comprehension, whether it is a function's or class's body, and what that body has so far. -/
private structure OpenScope where
  range : SourceRange
  comprehension : Bool
  kept : Bool
  /-- Whether it is a function's body, where an annotation without a value binds its name. -/
  function : Bool := false
  names : ScopeNames := {}

/-- The innermost scope of `stack` (innermost last) whose range holds `r`, skipping
comprehensions if `walrus`. -/
private def OpenScope.owner? (stack : Array OpenScope) (r : SourceRange) (walrus : Bool) :
    Option Nat := Id.run do
  for k in [0:stack.size] do
    let i := stack.size - 1 - k
    if let some s := stack[i]? then
      if within r s.range && !(walrus && s.comprehension) then return some i
  return none

/-- `stack` without its innermost scope, with that scope's names in `out` if it is a function's or
class's body. A class statement in it also lies in the scope around it. -/
private def OpenScope.close (stack : Array OpenScope) (out : ScopeTable) :
    Array OpenScope × ScopeTable :=
  match stack.back? with
  | none => (stack, out)
  | some s =>
    let out := if s.kept then out.insert (s.range.start.byteIdx, s.range.stop.byteIdx) s.names
      else out
    let stack := if s.names.hasClass then
        stack.pop.modify (stack.size - 2) fun t => { t with names.hasClass := true }
      else stack.pop
    (stack, out)

/-- The `ScopeTable` of a module whose nodes are `ns`, by one pass with a stack of the open
scopes. Each binding goes to the innermost open scope whose range holds it (for a walrus target,
the innermost one that isn't a comprehension), and counts only if that scope is a function's or
class's body. A `global`, `nonlocal` or class statement goes to the innermost open scope that
holds it. That scope is the innermost open one, except for a node in the header of a `def` or a
`lambda`, e.g. a default, which lies outside the body. `AdmissionWalkTest` checks the table
against `scopeBindings` and `declaredOutside` on each body of every AST of the corpora. -/
def scopeTable (ns : Array Node) : ScopeTable := Id.run do
  -- The binding facts of the nodes in open scopes. A node comes before the names in it, so the
  -- facts about a name are known when the pass reaches it.
  let mut f : BindingFacts := {}
  let mut stack : Array OpenScope := #[]
  let mut out : ScopeTable := {}
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- Close the scopes that ended before this node.
    for _ in [0:stack.size] do
      if stack.back?.any fun s => s.range.stop.byteIdx ≤ r.start.byteIdx then
        (stack, out) := OpenScope.close stack out
      else break
    -- With no open scope, the node's bindings are the module's.
    if !stack.isEmpty then
      f := f.add n
      let declared := match n with
        | .expr (.Name r _ ctx) => isWrite ctx && f.declared.contains r.start.byteIdx
        | _ => false
      for b in nodeBindings f n (declaredLocal := true) do
        let walrus := f.walrus.contains b.range.start.byteIdx
        if let some i := OpenScope.owner? stack b.range walrus then
          stack := stack.modify i fun s =>
            if s.kept && (s.function || !declared) then
              { s with names.bindings := s.names.bindings.push b }
            else s
    match n with
    | .stmt (.Global gr xs) =>
      if let some i := OpenScope.owner? stack gr false then
        stack := stack.modify i fun s => { s with
          names.globals := xs.val.foldl (·.insert ·.val) s.names.globals
          names.outside := xs.val.foldl (·.insert ·.val) s.names.outside }
    | .stmt (.Nonlocal nr xs) =>
      if let some i := OpenScope.owner? stack nr false then
        stack := stack.modify i fun s =>
          { s with names.outside := xs.val.foldl (·.insert ·.val) s.names.outside }
    | .stmt c@(.ClassDef cr ..) =>
      if let some i := OpenScope.owner? stack cr false then
        stack := stack.modify i fun s =>
          { s with names.classes := s.names.classes.push c, names.hasClass := true }
    | _ => pure ()
    if let some range := innerScope? n then
      let comprehension := match n with
        | .expr (.ListComp ..) | .expr (.SetComp ..) | .expr (.DictComp ..)
        | .expr (.GeneratorExp ..) => true
        | _ => false
      let kept := match n with
        | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) | .stmt (.ClassDef ..) => true
        | _ => false
      let function := match n with
        | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) => true
        | _ => false
      stack := stack.push { range, comprehension, kept, function }
  for _ in [0:stack.size] do
    (stack, out) := OpenScope.close stack out
  return out

/-! ## Submodules

In CPython 3.12, `p.q` reads the attribute `q` of the module `p`. Importing the submodule `p.q`
(`import p.q`, or `from p import q` when `p` doesn't bind `q`) sets that attribute to the
submodule, after `p` has run. So `p.q` is the submodule only after such an import, and only if
`p` doesn't bind `q`. -/

/-- `m` and the packages it is in: `a.b.c` gives `a`, `a.b` and `a.b.c`. -/
def dottedPrefixes (m : String) : Array String :=
  let segs := m.splitOn "."
  ((List.range segs.length).map fun i => ".".intercalate (segs.take (i + 1))).toArray

/-- The modules that the import statement `s` loads: `import a.b` and `from a.b import x` load
`a` and `a.b`; then the `p.x` of each name `x` of `from p import x`, which loads the submodule
`p.x` unless `p` binds `x`. A relative import is left out. -/
def importLoads : stmt SourceRange → Array String × Array String
  | .Import _ names => (names.val.flatMap fun | .mk_alias _ n _ => dottedPrefixes n.val, #[])
  | .ImportFrom _ m names level =>
    if (level.val.map (·.value.toNat)).getD 0 != 0 then (#[], #[]) else
    match m.val with
    | some m => (dottedPrefixes m.val, names.val.map fun | .mk_alias _ x _ => s!"{m.val}.{x.val}")
    | none => (#[], #[])
  | _ => (#[], #[])

/-- How a read of `p.q` goes, where the program or a spec has a module `p.q`. -/
inductive SubmoduleRead where
  /-- It reads the submodule `p.q`. -/
  | submodule
  /-- It may read the submodule, a value that `p` binds to `q`, or fail with AttributeError. -/
  | unknown
  deriving DecidableEq

/-- What the program's imports may load, for `SubmoduleRead`. -/
structure ImportFacts where
  /-- The names that each program module binds, and that each spec module declares. -/
  binds : Std.HashMap String (Std.HashSet String) := {}
  /-- For each program module, the modules that its top-level imports load (`importLoads`),
  each with the end of the first import that loads it. A zero-width import, which a rewrite adds
  (`nestingProblem?`), counts as loading no module: its range doesn't say where it runs. -/
  loadedBy : Std.HashMap String (Std.HashMap String Nat) := {}

/-- The import facts of a program's modules, each given by its name and its statements, and of
the spec modules, each given by its name and the names it declares. -/
def ImportFacts.ofModules (modules : Array (String × Array (stmt SourceRange)))
    (specs : List (String × List String) := []) : ImportFacts :=
  let binds := modules.foldl (fun m (name, stmts) =>
    m.insert name ((scopeBindings stmts).foldl (·.insert ·.name) {})) {}
  let loadedBy := modules.foldl (fun m (name, stmts) =>
    m.insert name (stmts.foldl (fun acc s =>
      let (l, fl) := if s.ann.start.byteIdx == s.ann.stop.byteIdx then (#[], #[]) else importLoads s
      (l ++ fl).foldl (fun acc x =>
        if acc.contains x then acc else acc.insert x s.ann.stop.byteIdx) acc) {})) {}
  { binds := specs.foldl (fun m (name, names) =>
      m.insert name (names.foldl (·.insert ·) (m.getD name {}))) binds
    loadedBy }

/-- How `p.q` reads at position `pos` of the program module `m`: the submodule if `p` is a
program module or a spec module that doesn't bind `q`, and a top-level import of `m` that ends
before `pos` loads `p.q`.
If `p` binds `q`, e.g. by `from .q import q` in its `__init__`, the read is unknown: that
import loads `p.q` and then rebinds the attribute, and a later `import p.q` doesn't set it
again. -/
def ImportFacts.read (f : ImportFacts) (m : String) (pos : Nat) (p q : String) :
    SubmoduleRead :=
  -- What a package binds is known only for a program module or a spec module.
  let pkgBinds := !f.binds.contains p || (f.binds.getD p {}).contains q
  let here := (((f.loadedBy.get? m).bind (·.get? s!"{p}.{q}")).map (decide <| · ≤ pos)).getD false
  if here && !pkgBinds then .submodule else .unknown

/-- Why `p.q` may not be the submodule `p.q`, for a rejection's message: `p` is a module that the
pass doesn't know, such as a namespace package (a directory without `__init__.py`), or `p` may
bind `q` itself. -/
def ImportFacts.unknownReason (f : ImportFacts) (p q : String) : String :=
  if f.binds.contains p then s!"{p} may bind {q} to a value other than the module {p}.{q}"
  else s!"{p} is no module of the program or of a spec, e.g. a namespace package without \
    __init__.py, so the pass doesn't know what {p}.{q} reads"

/-- What the name that `from p import q` binds reads, where there is a module `p.q`: the
submodule, which the import loads, unless `p` may bind `q`. What `p` binds is known only for a
program module or a spec module. -/
def ImportFacts.fromRead (f : ImportFacts) (p q : String) : SubmoduleRead :=
  if !f.binds.contains p || (f.binds.getD p {}).contains q then .unknown else .submodule

end

end StrataPython.Admission
