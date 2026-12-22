/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PySpec.Module
meta import StrataPython.Dyn.PySpec.Module
meta import StrataDyn.WF
meta import StrataDyn.Env.WF
meta import StrataDyn.DDMRead

set_option autoImplicit false

/-! # The PySpec translation's pure parts

The model table's rejections, the format-version check, `CExpr.splitOld` on §12.4's
examples, the declared-type tests and schemas of §12.3, float literals, the checks of whole
model sets, and the names of schema binders' values and class invariants' predicates. The translation of whole models is tested by `StrataPythonTestExtra/PySpecDynTest`. -/

namespace StrataPython.PySpecTest

open StrataPython.Specs
open StrataPython.Dyn.PySpec
open StrataDDM (SourceRange)

meta section

/-- A short text of a checked clause, to compare. -/
def cls : ClassRef → String
  | .std m n => s!"{m}.{n}"
  | .model c => c.fullName

def txt : CExpr → String
  | .param p => p.name
  | .ghost _ n => s!"ghost {n}"
  | .binder n => n
  | .result => "result"
  | .raised => "exc"
  | .int i => toString i
  | .none => "None"
  | .str s => s!"\"{s}\""
  | .attr e f => s!"{txt e}.{f}"
  | .item e k => s!"{txt e}[{txt k}]"
  | .len e => s!"len({txt e})"
  | .arith op a b => s!"{op}({txt a}, {txt b})"
  | .cmp op a b => s!"{op}({txt a}, {txt b})"
  | .isNone e p => if p then s!"{txt e} is None" else s!"{txt e} is not None"
  | .old e => s!"old({txt e})"
  | .typeTest e cs => s!"typeTest({txt e}, {cs.map cls})"
  | .isInstance e c => s!"isinstance({txt e}, {cls c})"
  | .strIsOneOf e ls => s!"strIsOneOf({txt e}, {ls})"
  | .intIsOneOf e ls => s!"intIsOneOf({txt e}, {ls})"
  | .or a b => s!"or({txt a}, {txt b})"
  | .implies a b => s!"implies({txt a}, {txt b})"
  | .contains k e => s!"contains({txt e}, {k})"
  | .float f => toString f
  | .and a b => s!"and({txt a}, {txt b})"
  | .quant (.members _ x) c b => s!"all({x} in {txt c}: {txt b})"
  | .quant (.entries _ k v) c b => s!"allItems({k.getD "_"}, {v.getD "_"} in {txt c}: {txt b})"
  | .const b => toString b
  | _ => "?"

def xs : CExpr := .param { name := "xs", pos := 0, noneDefault := false }

/-! ## `OLD` -/

-- `len(OLD(xs)) == len(xs) + 1`: only `len(xs)` at the call moves into `base.old`.
#guard txt (CExpr.cmp "eq" (.len (.old xs)) (.arith "add" (.len xs) (.int 1))).splitOld ==
  "eq(old(len(xs)), add(len(xs), 1))"

-- `allocated == OLD(allocated) + 1`: the whole `OLD(allocated) + 1` moves.
#guard txt (CExpr.cmp "eq" (.ghost "m" "allocated")
    (.arith "add" (.old (.ghost "m" "allocated")) (.int 1))).splitOld ==
  "eq(ghost allocated, old(add(ghost allocated, 1)))"

-- `len(OLD(d)["k"])`: the item and the length move too.
#guard txt (CExpr.len (.item (.old xs) (.str "k"))).splitOld == "old(len(xs[\"k\"]))"

-- `OLD(xs) == xs`: the `xs` outside `OLD` is the list after the call, so only `OLD(xs)` moves.
#guard txt (CExpr.cmp "eq" (.old xs) xs).splitOld == "eq(old(xs), xs)"

-- The raised exception, like `result`, doesn't exist at the call, so no `OLD` may read it.
#guard CExpr.raised.mentionsResult && !(CExpr.old .raised).oldsWithoutResult
#guard txt (CExpr.cmp "eq" .raised (.old xs)).splitOld == "eq(exc, old(xs))"

-- A part that reads `result` never moves.
#guard txt (CExpr.cmp "eq" .result (.old xs)).splitOld == "eq(result, old(xs))"

-- A quantifier over an old collection whose body reads nothing moves whole.
#guard txt (CExpr.quant (.members true "x") (.old xs) (.const true)).splitOld ==
  "old(all(x in xs: true))"

-- A body that reads the binder reads state, so only the collection moves.
#guard txt (CExpr.quant (.members true "x") (.old xs) (.binder "x")).splitOld ==
  "all(x in old(xs): x)"

/-! ## Declared types (§12.3) -/

def tp (s : String) : SpecType := .ident .none (PythonIdent.ofString s).get! #[]

def emptyTable : Table := {}

#guard (paramTypeTest emptyTable (tp "builtins.int") xs).map txt ==
  some "typeTest(xs, #[builtins.int])"
#guard (paramTypeTest emptyTable (tp "builtins.float") xs).map txt ==
  some "typeTest(xs, #[builtins.float, builtins.int])"
#guard (paramTypeTest emptyTable (tp "builtins.complex") xs).map txt ==
  some "typeTest(xs, #[builtins.complex, builtins.float, builtins.int])"
#guard (paramTypeTest emptyTable (tp "typing.Any") xs).map txt == none
#guard (paramTypeTest emptyTable (.union .none (tp "builtins.str") (.noneType .none)) xs).map txt ==
  some "or(typeTest(xs, #[builtins.str]), xs is None)"
#guard (paramTypeTest emptyTable (.stringLiteral .none "a") xs).map txt ==
  some "strIsOneOf(xs, #[a])"
#guard (paramTypeTest emptyTable (.intLiteral .none 3) xs).map txt ==
  some "intIsOneOf(xs, #[3])"
-- An atom without a test, such as `BinaryIO`, gives `false` alone.
#guard (paramTypeTest emptyTable (tp "typing.BinaryIO") xs).map txt == some "false"
-- A return type with such an atom gives no test at all, which is weaker.
#guard (returnTypeTest emptyTable (.union .none (tp "builtins.int") (tp "typing.BinaryIO")) xs).map txt ==
  none
#guard (returnTypeTest emptyTable (tp "builtins.int") .result).map txt ==
  some "isinstance(result, builtins.int)"
-- `List[str]`'s schema tests each element.
#guard (schema emptyTable (.ident .none .typingList #[tp "builtins.str"]) xs 0 8).map txt ==
  some "all(item.0 in xs: typeTest(item.0, #[builtins.str]))"
#guard (paramTypeTest emptyTable (tp "builtins.bytes") xs).map txt == some "typeTest(xs, #[builtins.bytes])"
#guard (paramTypeTest emptyTable (tp "builtins.bool") xs).map txt == some "typeTest(xs, #[builtins.bool])"
#guard (paramTypeTest emptyTable (tp "typing.Sequence") xs).map txt ==
  some "typeTest(xs, #[collections.abc.Sequence])"
#guard (paramTypeTest emptyTable (tp "typing.Mapping") xs).map txt ==
  some "typeTest(xs, #[collections.abc.Mapping])"
#guard (paramTypeTest emptyTable (tp "typing.Generator") xs).map txt ==
  some "typeTest(xs, #[collections.abc.Generator])"
-- `Dict[str, int]`'s schema tests each key and value.
#guard (schema emptyTable (.ident .none .typingDict #[tp "builtins.str", tp "builtins.int"]) xs 0 8).map txt ==
  some "allItems(key.0, value.0 in xs: and(typeTest(key.0, #[builtins.str]), typeTest(value.0, #[builtins.int])))"
-- A TypedDict is a dict whose required keys are present, each with its value's test.
def td : SpecType := .typedDict .none #["a", "b"] #[tp "builtins.int", tp "typing.Any"] #[true, false]
#guard (paramTypeTest emptyTable td xs).map txt == some "typeTest(xs, #[builtins.dict])"
#guard (schema emptyTable td xs 0 8).map txt ==
  some "and(contains(xs, a), typeTest(xs[\"a\"], #[builtins.int]))"
-- In a union, each atom's schema holds for a value of that atom.
#guard (schema emptyTable (.union .none (.ident .none .typingList #[tp "builtins.str"]) (.noneType .none)) xs 0 8).map txt ==
  some "implies(typeTest(xs, #[builtins.list]), all(item.0 in xs: typeTest(item.0, #[builtins.str])))"
-- Past its nesting bound, a schema is `false`, which is stronger.
#guard (schema emptyTable (.ident .none .typingList #[tp "builtins.str"]) xs 0 0).map txt == some "false"

/-! ## Return schemas (§12.3, *Return schema*) -/

/-- The paths and conditions of `tp`'s return schema, printed. -/
def rs (t : Table) (tp : SpecType) (forceGuard : Bool := false) : List String :=
  (returnSchema t tp forceGuard).map fun (p, c) => s!"{p}: {txt c}"

def listOf (e : SpecType) : SpecType := .ident .none .typingList #[e]
def dictOf (k v : SpecType) : SpecType := .ident .none .typingDict #[k, v]
def tdOf (fs : List (String × SpecType × Bool)) : SpecType :=
  .typedDict .none (fs.map (·.1)).toArray (fs.map (·.2.1)).toArray (fs.map (·.2.2)).toArray
def ref (n : String) : SpecType := tp s!"m.{n}"
/-- A table of the module `m` with the aliases `as`. -/
def aliasTable (as : List (String × SpecType)) : Table :=
  { index := as.foldl (init := {}) fun i (n, d) => i.insert ("m", n) (.alias d) }

-- A required member states its presence and its type; a member that isn't required, its type
-- if present; `Any` gives no clause unless the member is required.
#guard rs emptyTable (tdOf [("a", tp "builtins.str", true), ("b", tp "builtins.int", false),
    ("c", tp "typing.Any", false), ("d", tp "typing.Any", true)]) ==
  ["a: and(contains(result, a), isinstance(result[\"a\"], builtins.str))",
   "b: implies(contains(result, b), isinstance(result[\"b\"], builtins.int))",
   "d: contains(result, d)"]

-- A list's elements and a dict's entries, with the presence of their member on the way.
#guard rs emptyTable (tdOf [("xs", listOf (tdOf [("n", tp "builtins.str", false)]), false),
    ("tags", dictOf (tp "builtins.str") (tp "builtins.int"), false)]) ==
  ["xs: implies(contains(result, xs), isinstance(result[\"xs\"], builtins.list))",
   "tags: implies(contains(result, tags), isinstance(result[\"tags\"], builtins.dict))",
   "xs[]: implies(contains(result, xs), all(item.1 in result[\"xs\"]: isinstance(item.1, builtins.dict)))",
   "tags{}: implies(contains(result, tags), allItems(key.1, value.1 in result[\"tags\"]: and(isinstance(key.1, builtins.str), isinstance(value.1, builtins.int))))",
   "xs[].n: implies(contains(result, xs), all(item.1 in result[\"xs\"]: implies(contains(item.1, n), isinstance(item.1[\"n\"], builtins.str))))"]

-- An `Optional` has children under its one atom's class test.
#guard rs emptyTable (.union .none (tdOf [("a", tp "builtins.int", true)]) (.noneType .none)) ==
  ["a: implies(isinstance(result, builtins.dict), and(contains(result, a), isinstance(result[\"a\"], builtins.int)))"]

-- Any other union has no children, also through an alias.
#guard rs emptyTable (.union .none (listOf (tp "builtins.int")) (listOf (tp "builtins.str"))) == []
#guard rs (aliasTable [("U", .union .none (listOf (tp "builtins.int")) (dictOf (tp "builtins.str") (tp "builtins.int")))])
  (ref "U") == []

-- A recursive alias stops at its second appearance on a path.
#guard rs (aliasTable [("Tree", listOf (ref "Tree"))]) (ref "Tree") ==
  ["[]: all(item.0 in result: isinstance(item.0, builtins.list))"]

/-- A table with a chain of `n` aliases, `A0` to `A{n-1}`, whose last is `List[int]`. -/
def aliasChain (n : Nat) : Table :=
  aliasTable (((List.range (n - 1)).map fun i => (s!"A{i}", ref s!"A{i+1}")) ++
    [(s!"A{n-1}", listOf (tp "builtins.int"))])

-- A chain of `aliasChainBound` aliases has both the type's test and the children; a chain one
-- longer has neither.
#guard aliasChainBound == 16
#guard (returnTypeTest (aliasChain 16) (ref "A0") .result).map txt ==
  some "isinstance(result, builtins.list)"
#guard rs (aliasChain 16) (ref "A0") == ["[]: all(item.0 in result: isinstance(item.0, builtins.int))"]
#guard (returnTypeTest (aliasChain 17) (ref "A0") .result).isNone
#guard rs (aliasChain 17) (ref "A0") == []

-- `hasFalse`, which `returnSchema_no_false` is about, finds the literal `False` as well as the
-- constant `false`.
#guard (CExpr.and .result (.bool false)).hasFalse
#guard (CExpr.const false).hasFalse
#guard !(CExpr.and .result (.bool true)).hasFalse

-- A special method's result may be `NotImplemented`, so its clauses hold under the class test.
#guard rs emptyTable (tdOf [("a", tp "builtins.int", true)]) (forceGuard := true) ==
  ["a: implies(isinstance(result, builtins.dict), and(contains(result, a), isinstance(result[\"a\"], builtins.int)))"]

-- The levels stop at `returnSchemaDepth`: a chain of 9 nested lists gives 8 clauses.
#guard (returnSchema emptyTable ((List.range 9).foldl (fun e _ => listOf e) (tp "builtins.int"))).map (·.1) ==
  ["[]", "[][]", "[][][]", "[][][][]", "[][][][][]", "[][][][][][]", "[][][][][][][]", "[][][][][][][][]"]

-- The clauses stop at `returnSchemaBudget`, in level order: 300 members give the first 256.
#guard (returnSchema emptyTable (tdOf ((List.range 300).map fun i => (s!"m{i}", tp "builtins.int", false)))).map (·.1) ==
  (List.range 256).map (s!"m{·}")

-- The next level gets only the capacity that the first left: 250 members, each a list, give the
-- 250 members and the elements of the first 6.
#guard (returnSchema emptyTable (tdOf ((List.range 250).map fun i => (s!"m{i}", listOf (tp "builtins.int"), false)))).map (·.1) ==
  (List.range 250).map (s!"m{·}") ++ (List.range 6).map (s!"m{·}[]")

-- A missing required flag counts as not required.
#guard rs emptyTable (.typedDict .none #["a"] #[tp "builtins.int"] #[]) ==
  ["a: implies(contains(result, a), isinstance(result[\"a\"], builtins.int))"]

-- A known gap of parameter schemas: the schema doesn't follow a TypedDict named by a quoted
-- forward reference, so it tests each element of `List["Inner"]` only as a dict, not `Inner`'s
-- required member `Name`. The `requires` is weaker than the model says.
#guard (schema (aliasTable [("Inner", tdOf [("Name", tp "builtins.str", true)])]) (listOf (ref "Inner"))
    xs 0 8).map txt ==
  some "all(item.0 in xs: typeTest(item.0, #[builtins.dict]))"

/-! ## Float literals -/

#guard (floatOfText? "1.5") == some 1.5 && (floatOfText? "-2.5e-07") == some (-2.5e-07)
#guard (floatOfText? "0") == some 0 && (floatOfText? "-inf").map (·.isInf) == some true
#guard (floatOfText? "nan").isNone && (floatOfText? "1.5x").isNone

/-! ## The model table -/

def input (m : String) (sigs : Array Signature) (version : Option Nat := some formatVersion) :
    ModelInput :=
  { module := ModuleName.ofString! m, version, sigs }

def rules (r : Except (Array Rejection) Table) : List String :=
  match r with
  | .ok _ => []
  | .error rs => (rs.map (·.rule)).toList

#guard rules (buildTable #[input "a" #[], input "a" #[]]) == ["duplicate-module"]

-- `a` imports from `b`, which imports from `a`.
#guard rules (buildTable #[
    input "a" #[.externTypeDecl "B" (PythonIdent.ofString "b.B").get!],
    input "b" #[.externTypeDecl "A" (PythonIdent.ofString "a.A").get!]]) ==
  ["import-cycle", "import-cycle"]

-- A nested class `_E` and a top-level class `_E` share the flattened name `a._E`.
def nestedE : ClassDef := { loc := .none, name := "_E", methods := #[] }
#guard rules (buildTable #[input "a" #[
    .classDef { loc := .none, name := "_E", methods := #[] },
    .classDef { loc := .none, name := "Outer", methods := #[], subclasses := #[nestedE] }]]) ==
  ["ambiguous-nested-class"]

-- Signatures from a file without the format command are refused.
#guard match translateModels #[input "a" #[] (version := none)] with
  | .error rs => (rs.map (·.rule)).toList == ["format-version"]
  | .ok _ => false

-- So are signatures from a file of format version 1.
#guard match translateModels #[input "a" #[] (version := some 1)] with
  | .error rs => (rs.map (·.rule)).toList == ["format-version"]
  | .ok _ => false

/-! ## Model sets -/

def ident (s : String) : PythonIdent := (PythonIdent.ofString s).get!

def method (n : String) : FunctionDecl :=
  { loc := .none, nameLoc := .none, name := n
    args := { args := #[{ name := "self", type := tp "typing.Any" }], kwonly := #[] }
    returnType := tp "typing.Any", isOverload := false, preconditions := #[], postconditions := #[] }

def cdef (n : String) (methods : Array String) (bases : Array String := #[]) : ClassDef :=
  { loc := .none, name := n, methods := methods.map method, bases := bases.map ident }

def tableOf (sigs : Array Signature) : Table := match buildTable #[input "m" sigs] with
  | .ok t => t
  | .error _ => {}

/-! ## Classes that CPython can't create -/

def setRules (sigs : Array Signature) : List String :=
  match translateModelSet #[input "m" sigs] with
  | .ok _ => []
  | .error rs => (rs.map (·.rule)).toList

#guard setRules #[.classDef (cdef "A" #[]), .classDef (cdef "B" #[]),
  .classDef (cdef "X" #[] #["m.A", "m.B"]), .classDef (cdef "Y" #[] #["m.B", "m.A"]),
  .classDef (cdef "Z" #[] #["m.X", "m.Y"])] == ["class-mro"]
#guard setRules #[.classDef (cdef "M" #[] #["builtins.dict", "builtins.Exception"])] == ["class-bases"]
#guard setRules #[.classDef (cdef "E" #[] #["builtins.Exception"])] == []

-- A class variable needs its place among the class body's bindings, so a class variable
-- without a position, beside a method without one, rejects the model.
#guard setRules #[.classDef { cdef "C" #["m"] with
  classVars := #[{ name := "y", value := "int" }] }] == ["internal"]
#guard setRules #[.classDef { cdef "C" #["m"] with
  classVars := #[{ name := "y", value := "int", loc := { start := ⟨5⟩, stop := ⟨6⟩ } }] }] == []

/-! ## Return types and mutable containers (§12.3) -/

-- A `bytes` result may be a `bytearray` or a `memoryview`; a model class gives the pair.
#guard (returnTypeTest emptyTable (tp "builtins.bytes") .result).map txt ==
  some "or(or(isinstance(result, builtins.bytes), isinstance(result, builtins.bytearray)), isinstance(result, builtins.memoryview))"
#guard (returnTypeTest (tableOf #[.classDef (cdef "Item" #[])]) (tp "m.Item") .result).map txt ==
  some "typeTest(result, #[m.Item])"
-- `MutableMapping[str, int]` is tested as its abstract class, with the schema of its items.
def mmap : SpecType := .ident .none (ident "typing.MutableMapping") #[tp "builtins.str", tp "builtins.int"]
#guard (paramTypeTest emptyTable mmap xs).map txt == some "typeTest(xs, #[collections.abc.MutableMapping])"
#guard (schema emptyTable mmap xs 0 8).map txt ==
  some "allItems(key.0, value.0 in xs: and(typeTest(key.0, #[builtins.str]), typeTest(value.0, #[builtins.int])))"

/-! ## Covered state of `OLD` (§12.4) -/

-- In a method of `Item`, an `OLD` may read the declared field `self.n`, which the arguments
-- reach, but not an undeclared attribute or a ghost that `@modifies` doesn't list.
def itemMethodCtx : FnCtx :=
  let t := tableOf #[.classDef { cdef "Item" #[] with fields := #[{ name := "n", type := tp "builtins.int" }] }]
  { table := t, module := "m", display := "Item.get", role := .post
    owner := t.classOf? (ident "m.Item")
    decl := { method "get" with args := { args := #[{ name := "self", type := tp "m.Item" }], kwonly := #[] } } }
def selfP : CExpr := .param { name := "self", pos := 0, noneDefault := false }
def oldRules (e : CExpr) : List String :=
  (((checkOldPart {} e .none).run itemMethodCtx).run {}).2.rejections.toList.map (·.rule)
#guard oldRules (.attr selfP "n") == []
#guard oldRules (.attr selfP "y") == ["old-uncovered"]
#guard oldRules (.ghost "m" "g") == ["old-uncovered"]
#guard oldRules (.arith "add" (.attr selfP "n") (.int 1)) == []

/-! ## Inherited `__init__` and `__getattr__` -/

-- A class whose model base declares `__init__` or `__getattr__` gets no synthesized one, so it
-- inherits the base's.
def funcNames (sigs : Array Signature) : Array String :=
  match translateModelSet #[input "m" sigs] with
  | .ok s => s.modules.flatMap fun m => m.raw.funcs.map (Strata.Dyn.Build.nameText ·.name)
  | .error _ => #[]
#guard (funcNames #[.classDef (cdef "B" #["__init__", "__getattr__"]), .classDef (cdef "C" #[] #["m.B"])]).filter
    (fun n => n.endsWith "__init__" || n.endsWith "__getattr__") ==
  #["m.B.__init__", "m.B.__getattr__", "m.__getattr__"]

/-! ## Numbered names -/

-- The value of a schema's binder is named with a numeric segment for its depth.
#guard binderName (schemaBinder 0 "item") == .num (.str .base "item") 0
#guard binderName (schemaBinder 12 "value") == .num (.str .base "value") 12
-- Any other binder is one segment.
#guard binderName "x" == .str .base "x"
#guard binderName "_" == .str .base "_"
#guard binderName "a.007" == .str .base "a.007"

-- The value that a `List[str]` parameter's schema binds is named `item`, then its depth 0, then
-- the builder's counter.
def withListParam : Array Signature :=
  #[.functionDecl { method "f" with
    args := { args := #[{ name := "xs", type := listOf (tp "builtins.str") }], kwonly := #[] } }]

def setValueNames (sigs : Array Signature) : Array Strata.Dyn.Name :=
  match translateModelSet #[input "m" sigs] with
  | .ok s => s.modules.flatMap fun m => m.raw.funcs.flatMap (·.names)
  | .error _ => #[]

#guard (setValueNames withListParam).contains (.num (.num (.str .base "item") 0) 0)

-- A class invariant's predicate is named `m.C.<invariant>.i`, with `i` a numeric segment.
def withInvariant : Array Signature :=
  #[.classDef { cdef "C" #[] with
    invariants := #[{ source := "lambda self: True", binder := "self"
                      formula := some (.boolLit true .none) }] }]

def setFuncNames (sigs : Array Signature) : Array Strata.Dyn.Name :=
  match translateModelSet #[input "m" sigs] with
  | .ok s => s.modules.flatMap fun m => m.raw.funcs.map (·.name)
  | .error _ => #[]

#guard (setFuncNames withInvariant).contains (.num (qualified "m" ["C", "<invariant>"]) 0)

-- So each module, printed and read back, names the same functions.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok s := translateModelSet #[input "m" withInvariant] | return false
  s.modules.allM fun m => do
    match ← Strata.Dyn.Module.read StrataPython.Dyn.Py.env m.format with
    | .error _ => return false
    | .ok back => return back.raw.funcs.map (·.name) == m.raw.funcs.map (·.name)

/-! ## Unbound binders -/

-- `checkExpr` gives a binder only inside its quantifier, and `result` only in a post-state
-- clause. A clause that reads either elsewhere makes the extern fail to build.
def externError (body : CExpr) : Option String :=
  match emitExtern (qualified "m" ["f"]) { requires := #[{ message := "c", body }] } {} with
  | .ok _ => none
  | .error e => some e
#guard externError (.bool true) == none
#guard (externError (.binder "x")).any (·.contains "internal: the binder 'x' is read where nothing binds it")
#guard (externError .result).any (·.contains "internal: result is read where nothing binds it")

end -- meta section

end StrataPython.PySpecTest
