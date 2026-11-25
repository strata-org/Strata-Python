/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
meta import StrataPython.Admission

/-! # Unit tests of the stub rule's walk over the PySpec model classes

`modelClassTable` says, for each name that a model module binds to a class, why a stub that
returns the class is open, or `none` when it is closed. Each test builds a small model set and
checks one kind of type, base, class variable, nested class or subclass. -/

namespace StrataPython.Admission.ModelOpennessTest

open StrataPython StrataPython.Specs StrataPython.Admission

/-- The type `module.name[args]`. -/
def ty (module name : String) (args : Array SpecType := #[]) : SpecType :=
  .ident .none { pythonModule := ModuleName.ofString! module, name } args

def int : SpecType := ty "builtins" "int"
def str : SpecType := ty "builtins" "str"

/-- The class `name` with the fields `fields`, the bases `bases` (full names), the class
variables `vars` and the nested classes `nested`. -/
def cls (name : String) (fields : Array (String × SpecType)) (bases : Array String := #[])
    (vars : Array (String × String) := #[]) (nested : Array ClassDef := #[]) : ClassDef :=
  { loc := .none, name, methods := #[], subclasses := nested,
    fields := fields.map fun (n, t) => { name := n, type := t },
    bases := bases.map fun b => (PythonIdent.ofString b).getD default,
    classVars := vars.map fun (n, v) => { name := n, value := v } }

/-- A type alias `name` with the definition `d`. -/
def alias (name : String) (d : SpecType) : Signature :=
  .typeDef { loc := .none, nameLoc := .none, name, definition := d }

/-- The stub rule's verdict on each class name of the model modules `mods`. -/
def tableOf (mods : Array (String × Array Signature)) : Std.HashMap (String × String) (Option String) :=
  match Model.buildTable (mods.map fun (m, sigs) => { module := ModuleName.ofString! m, version := none, sigs }) with
  | .ok t => modelClassTable t (modelOpenness t)
  | .error _ => {}

/-- The verdict on the class `name` of the one module `lib` with the signatures `sigs`: `some none`
when closed, `some (some why)` when open. -/
def verdict (sigs : Array Signature) (name : String) : Option (Option String) :=
  (tableOf #[("lib", sigs)])[("lib", name)]?

-- Scalars, `None`, literals and generics with arguments are closed.
#guard verdict #[.classDef (cls "K" #[("a", int), ("b", .noneType .none), ("c", .intLiteral .none 3),
  ("d", .stringLiteral .none "r"), ("e", ty "builtins" "dict" #[str, ty "builtins" "list" #[int]]),
  ("f", .union .none int str)])] "K" == some none

-- `Any`, `object`, a generic without arguments and a bare `TypedDict` are open.
#guard verdict #[.classDef (cls "K" #[("v", ty "typing" "Any")])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is Any")
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "object")])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is object")
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "list")])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is a generic without type arguments")
#guard verdict #[.classDef (cls "K" #[("v", ty "typing" "TypedDict")])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is typing.TypedDict, which the stub rule doesn't follow")

-- A TypedDict field is closed when the types of its declared values are, also with a key that may
-- be missing, as a TypedDict that a model function returns is: the trusted assumption about
-- element types covers the values, which the IR doesn't record.
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["a", "b"] #[int, str] #[true, true])])] "K" ==
  some none
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["a", "b"] #[int, str] #[true, false])])] "K" ==
  some none
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "list" #[.typedDict .none #["a"] #[int] #[true]])])] "K" ==
  some none
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["a", "b"] #[int, ty "typing" "Any"] #[true, false])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K, at the key b, is Any")
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["a", "b"] #[int, ty "typing" "Any"] #[true, true])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K, at the key b, is Any")
-- A TypedDict nested in a TypedDict names both keys.
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["inner"]
    #[.typedDict .none #["x"] #[ty "typing" "Any"] #[true]] #[true])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K, at the key inner, at the key x, is Any")

-- A lazy type, an iterator, a generator, an iterable or a dict view, is open at every depth: it
-- gives its elements later, when the trusted assumption about element types doesn't cover them.
#guard verdict #[.classDef (cls "K" #[("v", ty "typing" "Iterator" #[int])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is typing.Iterator, a lazy type, which gives its elements later")
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "list"
    #[ty "typing" "Generator" #[int, .noneType .none, .noneType .none]])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is typing.Generator, a lazy type, which gives its elements later")
#guard verdict #[.classDef (cls "K" #[("v", .typedDict .none #["a"] #[ty "typing" "Iterable" #[int]] #[true])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K, at the key a, is typing.Iterable, a lazy type, which gives its elements later")
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "dict" #[str, ty "collections.abc" "KeysView" #[str]])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is collections.abc.KeysView, a lazy type, which gives its elements later")
#guard verdict #[.classDef { cls "K" #[] with methods := #[{ (default : FunctionDecl) with
    name := "values", returnType := ty "builtins" "dict_values" #[int] }] }] "K" ==
  some (some "the model class lib.K, because the return type of lib.K.values is builtins.dict_values, a lazy type, which gives its elements later")

-- A type variable is a name that no model class or type alias declares, so it is open.
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "list" #[ty "lib" "T"])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is lib.T, which the stub rule doesn't follow")

-- A class object, `type[C]` or `typing.Type[C]`, is open: it reaches code where the rules don't
-- see which class it is.
#guard verdict #[.classDef (cls "P" #[("x", int)]), .classDef (cls "K" #[("v", ty "builtins" "type" #[ty "lib" "P"])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is a class object, builtins.type[...]")
#guard verdict #[.classDef (cls "P" #[("x", int)]), .classDef (cls "K" #[("v", ty "typing" "Type" #[ty "lib" "P"])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is a class object, typing.Type[...]")

-- An argument of a generic is followed, 15 levels deep at most: the IR states a field's type
-- arguments only that deep (`irFieldOpen`).
def nest : Nat → SpecType
  | 0 => int
  | d + 1 => ty "builtins" "list" #[nest d]
#guard verdict #[.classDef (cls "K" #[("v", nest 15)])] "K" == some none
#guard verdict #[.classDef (cls "K" #[("v", nest 16)])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K nests type arguments deeper than the 16 levels that the IR states")
#guard verdict #[.classDef (cls "K" #[("v", ty "builtins" "list" #[ty "builtins" "dict" #[str, ty "typing" "Any"]])])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is Any")

-- A type alias is followed once, however many fields share it.
def shared : SpecType := .unionArray .none #[nest 3, ty "builtins" "set" #[str]]
#guard verdict #[alias "T" shared, .classDef (cls "K"
  ((List.range 20).toArray.map fun i => (s!"f{i}", ty "lib" "T")))] "K" == some none
#guard verdict #[alias "T" (ty "typing" "Any"), .classDef (cls "K" #[("v", ty "lib" "T")])] "K" ==
  some (some "the model class lib.K, because the type alias lib.T is Any")

-- A name that the table doesn't declare as a class or an alias is open.
#guard verdict #[.classDef (cls "K" #[("v", ty "re" "Pattern")])] "K" ==
  some (some "the model class lib.K, because the field v of lib.K is re.Pattern, which the stub rule doesn't follow")

-- A field of a model class type is followed, and a recursive class ends.
#guard verdict #[.classDef (cls "A" #[("v", ty "typing" "Any")]), .classDef (cls "N" #[("a", ty "lib" "A")])] "N" ==
  some (some "the model class lib.N, because the field v of lib.A is Any")
#guard verdict #[.classDef (cls "R" #[("next", ty "lib" "R"), ("x", int)])] "R" == some none

-- A base: a model base is followed, in another model module too; any other base is open.
#guard (tableOf #[("lib2", #[.classDef (cls "X" #[("v", ty "builtins" "object")])]),
  ("lib", #[.classDef (cls "T" #[] #["lib2.X"])])])[("lib", "T")]? ==
  some (some "the model class lib.T, because the field v of lib2.X is object")
#guard verdict #[.classDef (cls "E" #[] #["builtins.Exception"])] "E" ==
  some (some "the model class lib.E, because lib.E has the base builtins.Exception")
#guard verdict #[.classDef (cls "O" #[] #["builtins.object"])] "O" == some none

-- A subclass: a value of class `C` may be an instance of `D(C)`.
#guard verdict #[.classDef (cls "C" #[("x", int)]), .classDef (cls "D" #[("v", ty "typing" "Any")] #["lib.C"])] "C" ==
  some (some "the model class lib.C, because the field v of lib.D is Any")

-- A class variable bound to a model class is followed; bound to anything else, it is open.
#guard verdict #[.classDef (cls "A" #[("v", ty "typing" "Any")]), .classDef (cls "C" #[] (vars := #[("K", "A")]))] "C" ==
  some (some "the model class lib.C, because the field v of lib.A is Any")
#guard verdict #[.classDef (cls "C" #[] (vars := #[("K", "make")]))] "C" ==
  some (some "the model class lib.C, because the class variable K of lib.C is make, which isn't a model class")

-- A nested class is followed.
#guard verdict #[.classDef (cls "Outer" #[("x", int)] (nested := #[cls "Inner" #[("v", ty "typing" "Any")]]))] "Outer" ==
  some (some "the model class lib.Outer, because the field v of lib.Outer.Inner is Any")

-- A method gives the value that it returns; `__init__` gives none, and a missing type is open.
def withMethods (ms : Array (String × SpecType)) : ClassDef :=
  { cls "K" #[] with methods := ms.map fun (n, t) => { (default : FunctionDecl) with name := n, returnType := t } }
#guard verdict #[.classDef (withMethods #[("get", int), ("__init__", default)])] "K" == some none
#guard verdict #[.classDef (withMethods #[("get", ty "typing" "Any")])] "K" ==
  some (some "the model class lib.K, because the return type of lib.K.get is Any")
#guard verdict #[.classDef (withMethods #[("get", default)])] "K" ==
  some (some "the model class lib.K, because the return type of lib.K.get is missing")

-- A name that another model module imports stands for the same class.
#guard (tableOf #[("lib", #[.classDef (cls "P" #[("x", int)])]),
  ("lib2", #[.externTypeDecl "Q" ((PythonIdent.ofString "lib.P").getD default)])])[("lib2", "Q")]? ==
  some none

-- The walk backwards from the open classes needs a round per open class. With fewer rounds, it
-- gives up, and every class is open, closed ones included.
def twoClasses : Model.Table :=
  let sigs := #[.classDef (cls "A" #[("v", ty "typing" "Any")]), .classDef (cls "B" #[("x", int)])]
  match Model.buildTable #[{ module := ModuleName.ofString! "lib", version := none, sigs }] with
  | .ok t => t
  | .error _ => {}
#guard (modelOpenness twoClasses)["lib.B"]? == some none
#guard (modelOpenness twoClasses (rounds? := some 1))["lib.B"]? == some none
#guard (modelOpenness twoClasses (rounds? := some 0))["lib.B"]? ==
  some (some "the walk of the model table didn't finish")
#guard (modelOpenness twoClasses (rounds? := some 0))["lib.A"]? == some (some "the field v of lib.A is Any")

end StrataPython.Admission.ModelOpennessTest
