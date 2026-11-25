/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Restrictions
public import StrataPython.Admission.Analysis
meta import StrataPython.Admission.Restrictions
meta import StrataPython.Admission.Analysis

/-! # Tests of the forms that the restrictions admit

The attribute builtins read as attribute accesses (REFL-1), the forms of `id` and `type` (EQHS-2,
CGEN-1), the places where a lazy builtin is consumed once (CMPR-4), and the worlds of a class's
bases (SHAPE-7). The admitted builtins that PyLate v0 doesn't model make its reader refuse a module
that uses them, so no analysis-based rule is checked there.
-/

namespace StrataPython.Admission.AdmittedFormsTest

open StrataPython.Admission
open StrataPython (expr)
open StrataDDM (SourceRange)

/-- The range from byte `a` to byte `b`. -/
private def rng (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

private def nm (x : String) (a : Nat := 0) : expr SourceRange :=
  .Name (rng a (a + x.length)) ⟨rng a (a + x.length), x⟩ (.Load (rng a a))

private def str (s : String) : expr SourceRange :=
  .Constant (rng 0 0) (.ConString (rng 0 0) ⟨rng 0 0, s⟩) ⟨rng 0 0, none⟩

/-- A call of the name `f`, starting at byte `a`. -/
private def call (f : String) (args : Array (expr SourceRange)) (a : Nat := 0)
    (kws : Array (StrataPython.keyword SourceRange) := #[]) : expr SourceRange :=
  .Call (rng a (a + 20)) (nm f a) ⟨rng a a, args⟩ ⟨rng a a, kws⟩

/-! ## The attribute builtins (REFL-1) -/

#guard isAttributeName "x" && isAttributeName "_x1" && isAttributeName "__x"
#guard !isAttributeName "a-b" && !isAttributeName "class" && !isAttributeName "None" &&
  !isAttributeName "1x" && !isAttributeName "" && !isAttributeName "é"
#guard (attrCall? (call "getattr" #[nm "o", str "a"])).map (·.name) == some (some "a")
#guard (attrCall? (call "hasattr" #[nm "o", str "a"])).map (·.kind) == some .read
#guard (attrCall? (call "getattr" #[nm "o", str "a", nm "d"])).map (·.kind) == some .readOrDefault
#guard (attrCall? (call "delattr" #[nm "o", str "a"])).map (·.kind) == some .delete
-- A starred name argument makes the name computed.
#guard (attrCall? (call "getattr" #[nm "o", .Starred (rng 0 0) (nm "xs") (.Load (rng 0 0))])).map
  (·.name) == some none
-- Later arguments don't change the name: a starred or a keyword argument after it leaves the
-- number of arguments unknown, and `getattr` with an unknown number of arguments reads as strictly
-- as `getattr(o, "a")`. A wrong number of arguments keeps the name too.
#guard (attrCall? (call "getattr" #[nm "o", str "a", .Starred (rng 0 0) (nm "xs") (.Load (rng 0 0))])).map
  (fun ac => (ac.name, ac.kind, ac.arity)) == some (some "a", .read, none)
#guard (attrCall? (call "getattr" #[nm "o", str "a"]
  (kws := #[.mk_keyword (rng 0 0) ⟨rng 0 0, none⟩ (nm "d")]))).map
  (fun ac => (ac.name, ac.kind, ac.arity)) == some (some "a", .read, none)
#guard (attrCall? (call "getattr" #[nm "o", str "a", nm "d"])).map (·.arity) == some (some 3)
#guard (attrCall? (call "setattr" #[nm "o", str "a"])).map (fun ac => (ac.name, ac.arity)) ==
  some (some "a", some 2)
#guard (attrCall? (call "len" #[nm "o"])).isNone
-- `setattr(o, "a", v)` stands for the write `o.a = v`, with the call's range.
#guard match attrAccessNode? (call "setattr" #[nm "o", str "a", nm "v"] (a := 7)) with
  | some (.expr (.Attribute r (.Name _ o _) a (.Store _))) =>
    o.val == "o" && a.val == "a" && r.start.byteIdx == 7 && r.stop.byteIdx == 27
  | _ => false
#guard match attrAccessNode? (call "delattr" #[nm "o", str "a"]) with
  | some (.expr (.Attribute _ _ _ (.Del _))) => true
  | _ => false
#guard (attrAccessNode? (call "getattr" #[nm "o", str "a-b"])).isNone
#guard (attrAccessNode? (call "getattr" #[nm "o", nm "n"])).isNone

/-! ## `id` and `type` (EQHS-2, CGEN-1) -/

private def compare (l : expr SourceRange) (ops : Array (StrataPython.cmpop SourceRange))
    (rs : Array (expr SourceRange)) : AstWalk.Node SourceRange :=
  .expr (.Compare (rng 0 100) l ⟨rng 0 0, ops⟩ ⟨rng 0 0, rs⟩)

private def eq : StrataPython.cmpop SourceRange := .Eq (rng 0 0)
private def lt : StrataPython.cmpop SourceRange := .Lt (rng 0 0)

-- `id(a) == id(b) != id(c)`: each `id` is admitted.
#guard (identityForms #[compare (call "id" #[nm "a"] 1) #[eq, .NotEq (rng 0 0)]
  #[call "id" #[nm "b"] 11, call "id" #[nm "c"] 21]]).1.toList.mergeSort == [1, 11, 21]
-- `x == id(b)`: `id`'s other side isn't an `id`.
#guard (identityForms #[compare (nm "x") #[eq] #[call "id" #[nm "b"] 11]]).1.isEmpty
-- `C < type(x) == D`: `type` is next to `<`.
#guard (identityForms #[compare (nm "C") #[lt, eq] #[call "type" #[nm "x"] 11, nm "D"]]).2.isEmpty
#guard (identityForms #[compare (call "type" #[nm "x"] 1) #[eq] #[nm "C"]]).2.toList == [1]
-- `print(id(a), sep=id(b))`: only the positional argument.
#guard (identityForms #[.expr (call "print" #[call "id" #[nm "a"] 6] 0
  (kws := #[.mk_keyword (rng 0 0) ⟨rng 0 0, some ⟨rng 0 0, "sep"⟩⟩ (call "id" #[nm "b"] 30)]))]).1.toList == [6]

/-! ## Lazy builtins (CMPR-4) -/

-- `sorted(zip(a, b), key=k)` and `sum(map(f, xs), 0)` consume the iterator once; `min(zip(a, b),
-- zip(c, d))` compares the two iterators, and `enumerate(zip(a, b))` isn't an eager builtin.
#guard (lazyConsumedCallees #[.expr (call "sorted" #[call "zip" #[nm "a", nm "b"] 7] 0
  (kws := #[.mk_keyword (rng 0 0) ⟨rng 0 0, some ⟨rng 0 0, "key"⟩⟩ (nm "k")]))]).toList == [7]
#guard (lazyConsumedCallees #[.expr (call "sum" #[call "map" #[nm "f", nm "xs"] 4, nm "z"])]).toList == [4]
#guard (lazyConsumedCallees #[.expr (call "min" #[call "zip" #[nm "a"] 4, call "zip" #[nm "c"] 30])]).isEmpty
#guard (lazyConsumedCallees #[.expr (call "enumerate" #[call "zip" #[nm "a"] 10])]).isEmpty

/-! ## Class worlds (SHAPE-7) -/

-- The C3 merge of a class's bases' MROs and its bases (`Dyn.Sem.C3.merge`), which `classWorld`
-- reads.
#guard (StrataPython.Dyn.Sem.C3.merge [["m:B", "m:A", "builtins.object"], ["m:A", "builtins.object"],
  ["m:B", "m:A"]] []).toOption == some ["m:B", "m:A", "builtins.object"]
-- `class C(A, B)` with `B(A)`: `A` must come before `B` and after it.
#guard (StrataPython.Dyn.Sem.C3.merge [["m:A", "builtins.object"], ["m:B", "m:A", "builtins.object"],
  ["m:A", "m:B"]] []).toOption == none
#guard exceptionMro "KeyError" == ["builtins.KeyError", "builtins.LookupError", "builtins.Exception",
  "builtins.BaseException", "builtins.object"]
#guard exceptionMro "FrozenInstanceError" == ["dataclasses.FrozenInstanceError",
  "builtins.AttributeError", "builtins.Exception", "builtins.BaseException", "builtins.object"]
#guard builtinExceptions.all fun e => (exceptionMro e).getLast? == some "builtins.object"
-- The rules' exception classes are PyLate v0's, with the same bases.
#guard (PyLateV0.builtinExcParent.map (·.1)).all fun e =>
  exceptionParent e == (PyLateV0.builtinExcParent.find? (·.1 == e)).map (·.2)
#guard builtinExceptions.all fun e => e == "BaseException" || (exceptionParent e).isSome

/-- The classes that the base `b`, the only base of a class, stands for. -/
private def world (b : BaseRef) : List ClassWorld := let ws := baseWorlds {} b; mroEntries ws ws

/-- The one world of the base `b`. -/
private def base (b : BaseRef) : BaseWorld := (baseWorlds {} b).headD default

/-- The names of the classes that the bases `bs` of a class stand for, and their order. -/
private def entries (bs : List BaseRef) : List String :=
  (mroEntries (bs.map base) (bs.map base)).map (·.mro.headD "")

#guard match classWorld "m:E" false (world (.builtin "StopIteration") ++ world (.builtin "SystemExit")) with
  | .error why => why == "the instance layouts of its bases conflict"
  | .ok _ => false
#guard (classWorld "m:E" false (world (.builtin "OSError") ++ world (.builtin "UnicodeError"))) matches .ok _
#guard (classWorld "m:E" false (world (.builtin "KeyError") ++ world (.builtin "StopIteration"))) matches .ok _
#guard match classWorld "m:E" false (world (.builtin "KeyError") ++ world (.builtin "KeyError")) with
  | .error why => why == "two of its bases are the same class"
  | .ok _ => false
#guard match classWorld "m:T" false (world (.member "typing" "TypedDict") ++ world (.builtin "Exception")) with
  | .error why => why == "it is a TypedDict with a base that is neither a TypedDict nor Generic"
  | .ok _ => false
-- A class with a base whose layout the rules don't model has an MRO, and its layout is left to a
-- later stage.
#guard match classWorld "m:C" false (world (.builtin "int") ++ world (.builtin "str")) with
  | .ok w => w.mro == ["m:C", "builtins.int", "builtins.str", "builtins.object"] && w.solidMro == none
  | .error _ => false
#guard match classWorld "m:C" false (world (.builtin "list") ++ world (.builtin "list")) with
  | .error why => why == "two of its bases are the same class"
  | .ok _ => false
-- `class C(A, X)` with `X(A, int)`: `A` must come before `X` and after it.
#guard match classWorld "m:A" false [] with
  | .ok a => match classWorld "m:X" false (a :: world (.builtin "int")) with
    | .ok x => match classWorld "m:C" false [a, x] with
      | .error why => why == "its bases have no consistent MRO"
      | .ok _ => false
    | .error _ => false
  | .error _ => false
-- A TypedDict may have `Generic` as a base, and no other class that isn't a TypedDict.
#guard match classWorld "m:G" false (world (.member "typing" "TypedDict") ++ world (.member "typing" "Generic")) with
  | .ok w => w.mro == ["m:G", "typing.Generic", "builtins.dict", "builtins.object"]
  | .error _ => false
#guard (classWorld "m:G" false (world (.member "typing" "TypedDict") ++ world (.builtin "int"))) matches .error _
-- The candidates of a base give one world each.
#guard (baseWorlds {} (.oneOf [.builtin "KeyError", .builtin "object", .builtin "KeyError"])).length == 2
-- A typing alias stands for its origin, unless the origin is a base too, and then `Generic`,
-- unless a later base is generic, as CPython 3.12's `__mro_entries__` gives them.
#guard entries [.member "typing" "List"] == ["builtins.list", "typing.Generic"]
#guard entries [.member "typing" "List", .builtin "list"] == ["typing.Generic", "builtins.list"]
#guard entries [.builtin "list", .member "typing" "List"] == ["builtins.list", "typing.Generic"]
#guard entries [.member "typing" "List", .member "typing" "Dict"] ==
  ["builtins.list", "builtins.dict", "typing.Generic"]
#guard entries [.member "typing" "Tuple", .builtin "int"] == ["builtins.tuple", "typing.Generic", "builtins.int"]
-- `class C(Dict[str, int], D)` with `D(dict)`: `dict` must come before `D` and after it.
#guard match classWorld "m:D" false (world (.builtin "dict")) with
  | .ok d => match classWorld "m:C" false (mroEntries [base (.member "typing" "Dict"), .cls d] [base (.member "typing" "Dict"), .cls d]) with
    | .error why => why == "its bases have no consistent MRO"
    | .ok _ => false
  | .error _ => false

-- The docs' status section names `TimeoutError` as a builtin exception class that PyLate v0
-- doesn't model, and `eval` as a builtin that a by-design rule rejects.
#guard !builtinExceptions.contains "TimeoutError" && allBuiltinsSet.contains "TimeoutError"
#guard builtinDenied "eval" == some .dynamicCode

/-! ## PyLate v0's refusals -/

-- Each admitted builtin that PyLate v0 doesn't model is one that its reader refuses: a banned
-- one, or one outside its known names, which `unmodelled-builtin` refuses.
#guard admittedBuiltins.all fun b =>
  pyLateBuiltins.contains b || ["property", "super"].contains b || PyLateV0.bannedNames.contains b ||
    !PyLateV0.modelledNames.contains b

end StrataPython.Admission.AdmittedFormsTest
