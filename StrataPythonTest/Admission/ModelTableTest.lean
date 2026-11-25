/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
meta import StrataPython.Admission

/-! # Unit tests of the table of PySpec model classes

What each model class defines, its MRO, and which operations its instances admit, on small model
sets of one module `m`. No case has a program class whose base is a model class: the admission
pass rejects every such class. -/

namespace StrataPython.Admission.ModelTableTest

open StrataPython.Specs
open StrataPython.Admission.Model
open StrataDDM (SourceRange)

/-- A method `n` of a class. -/
def method (n : String) : FunctionDecl := { (default : FunctionDecl) with name := n }

/-- The class `n` of module `m`, with the methods `ms` and the bases `bs` (full names). -/
def cdef (n : String) (ms : Array String) (bs : Array String := #[]) : ClassDef :=
  { loc := .none, name := n, methods := ms.map method,
    bases := bs.map fun b => (StrataPython.PythonIdent.ofString b).getD default }

/-- What the classes of the module `m` with the signatures `sigs` define. -/
def infoOf (sigs : Array Signature) : AdmissionInfo :=
  match buildTable #[{ module := StrataPython.ModuleName.ofString! "m", version := none, sigs }] with
  | .ok t => admissionInfo t
  | .error _ => {}

/-- The class `n` of module `m`. -/
def mdl (n : String) : ClassNode := .model "m" #[n]

-- `Base` defines `__len__`, `__eq__` and `__hash__`; `Sub(Base)` defines `size`, `__eq__` and the
-- class variable `K`.
def adm : AdmissionInfo :=
  infoOf #[.classDef (cdef "Base" #["__len__", "__eq__", "__hash__"]),
    .classDef { cdef "Sub" #["size", "__eq__"] #["m.Base"] with
      classVars := #[{ name := "K", value := "Base" }] }]
def subMro : Array ClassNode := (adm.mroOf (mdl "Sub")).getD #[]

#guard subMro == #[mdl "Sub", mdl "Base", objectNode]

-- A name of a model class dict along the MRO is defined; `type`'s data descriptors and what only
-- `object` gives are not.
#guard adm.classDefines (mdl "Sub") "size" && adm.classDefines (mdl "Sub") "K"
#guard adm.classDefines (mdl "Sub") "__len__" && adm.classDefines (mdl "Sub") "__init__"
#guard !adm.classDefines (mdl "Sub") "from_config"
#guard !adm.classDefines (mdl "Sub") "__name__" && !adm.classDefines (mdl "Sub") "__module__"
#guard !adm.classDefines (mdl "Sub") "__subclasses__"
-- The synthesized `__getattr__` is not defined.
#guard !adm.classDefines (mdl "Sub") "__getattr__"

-- The first special method that CPython looks up must be the model's.
#guard adm.admitsOperation subMro .len
-- `bool` looks up `__bool__` first; `Base` defines only `__len__`.
#guard !adm.admitsOperation subMro .truth
#guard adm.admitsOperation subMro (.compare .eq .left)
#guard !adm.admitsOperation subMro (.compare .ne .left)
-- `Sub` defines `__eq__` and not `__hash__`, so its `__hash__` is None, though `Base`'s isn't.
#guard !adm.admitsOperation subMro .hash && !adm.admitsOperation subMro .hashKey
#guard adm.admitsOperation ((adm.mroOf (mdl "Base")).getD #[]) .hash
-- `str` needs `__str__`; `__setattr__` comes from `object`.
#guard !adm.admitsOperation subMro .str && !adm.admitsOperation subMro .setAttr
-- `with` needs both of its methods; an operation without methods is never admitted.
#guard !adm.admitsOperation subMro .with
#guard !adm.admitsOperation subMro .formatPercent
#guard !adm.admitsOperation subMro (.inplace .divmod)

-- `Sub2(Base)` overloads `__len__`, which `Base` defines plainly: the lookup stops at `Sub2`, and
-- `len` is not admitted.
def ovl (n : String) : FunctionDecl := { method n with isOverload := true }
def overloadInfo : AdmissionInfo := infoOf #[.classDef (cdef "Base" #["__len__"]),
  .classDef { cdef "Sub2" #[] #["m.Base"] with methods := #[ovl "__len__", ovl "__len__"] }]
#guard !overloadInfo.admitsOperation ((overloadInfo.mroOf (mdl "Sub2")).getD #[]) .len
#guard overloadInfo.admitsOperation ((overloadInfo.mroOf (mdl "Base")).getD #[]) .len

-- `D(B, C)` with `B(A)` and `C(A)`: the MRO is `D, B, C, A, object`.
def diamond : AdmissionInfo := infoOf #[.classDef (cdef "A" #[]), .classDef (cdef "B" #[] #["m.A"]),
  .classDef (cdef "C" #["g"] #["m.A"]), .classDef (cdef "D" #[] #["m.B", "m.C"])]
#guard diamond.mroOf (mdl "D") == some #[mdl "D", mdl "B", mdl "C", mdl "A", objectNode]
#guard diamond.classDefines (mdl "D") "g"

-- `X(A, B)`, `Y(B, A)` and `Z(X, Y)`: CPython can't order `Z`'s bases, so nothing is defined.
def crossed : AdmissionInfo := infoOf #[.classDef (cdef "A" #["__len__"]),
  .classDef (cdef "B" #["__len__"]), .classDef (cdef "X" #[] #["m.A", "m.B"]),
  .classDef (cdef "Y" #[] #["m.B", "m.A"]), .classDef (cdef "Z" #[] #["m.X", "m.Y"])]
#guard crossed.mroOf (mdl "Z") == none
#guard !crossed.classDefines (mdl "Z") "__len__"

-- `Y(X, W, ValueError)` with `X(Exception)`, where `W` defines `__len__`: the standard-library
-- classes have their real bases, so the MRO is CPython's, `Y, X, W, ValueError, Exception,
-- BaseException, object`, and the lookup finds `W.__len__` before any standard-library class.
def exc (n : String) : ClassNode := .std s!"builtins.{n}"
def stdBased : AdmissionInfo := infoOf #[.classDef (cdef "X" #[] #["builtins.Exception"]),
  .classDef (cdef "W" #["__len__"]), .classDef (cdef "Y" #[] #["m.X", "m.W", "builtins.ValueError"])]
#guard stdBased.mroOf (mdl "Y") ==
  some #[mdl "Y", mdl "X", mdl "W", exc "ValueError", exc "Exception", exc "BaseException", objectNode]
#guard stdBased.admitsOperation ((stdBased.mroOf (mdl "Y")).getD #[]) .len

-- `Z(Y, V)` with `Y(X, W, OSError)` and `V(Exception)`, where `V` defines `errno`: CPython's MRO
-- puts `OSError` before `V`, so `Z.errno` is `OSError`'s, not `V`'s, and the model doesn't
-- define it.
def throughStd : AdmissionInfo := infoOf #[.classDef (cdef "X" #[] #["builtins.Exception"]),
  .classDef (cdef "W" #[]), .classDef (cdef "Y" #[] #["m.X", "m.W", "builtins.OSError"]),
  .classDef (cdef "V" #["errno"] #["builtins.Exception"]), .classDef (cdef "Z" #[] #["m.Y", "m.V"])]
#guard throughStd.mroOf (mdl "Z") == some #[mdl "Z", mdl "Y", mdl "X", mdl "W", exc "OSError",
  mdl "V", exc "Exception", exc "BaseException", objectNode]
#guard !throughStd.classDefines (mdl "Z") "errno"

-- A standard-library base that the pass doesn't know gives no MRO, so nothing is defined.
def unknownStd : AdmissionInfo := infoOf #[.classDef (cdef "K" #["__len__"] #["somewhere.Base"])]
#guard unknownStd.mroOf (mdl "K") == none
#guard !unknownStd.classDefines (mdl "K") "__len__"

-- `D(C)` declares the fields `fetch` and `__len__`, which `C` defines as methods. A field may have
-- a value in `D`'s body (`fetch: int = 0`), which hides `C`'s method, so the lookup stops at `D`.
def shadowed : AdmissionInfo := infoOf #[.classDef (cdef "C" #["fetch", "__len__"]),
  .classDef { cdef "D" #[] #["m.C"] with
    fields := #[{ name := "fetch", type := default }, { name := "__len__", type := default }] }]
#guard !shadowed.classDefines (mdl "D") "fetch" && shadowed.classDefines (mdl "C") "fetch"
#guard !shadowed.admitsOperation ((shadowed.mroOf (mdl "D")).getD #[]) .len
#guard shadowed.admitsOperation ((shadowed.mroOf (mdl "C")).getD #[]) .len

-- The operations that the pass never checks on a fresh instance, which `model-special-methods`
-- covers: `ModelNodeOperationsTest` checks that `nodeOperations` gives every other one.
#guard Operation.all.filter (!·.checkedByPass) ==
  [.ltElement, .gtElement, .sumElement, .index, .floor, .ceil, .trunc] ++ HookAbc.all.map .isAbc ++
    BinOp.all.map .inplace

-- `M(dict, Base)`: `dict` comes before `Base`, so `dict`'s `__len__` and `keys` hide `Base`'s.
def overDict : AdmissionInfo := infoOf #[.classDef (cdef "Base" #["__len__", "keys"]),
  .classDef (cdef "M" #[] #["builtins.dict", "m.Base"])]
def mMro : Array ClassNode := (overDict.mroOf (mdl "M")).getD #[]
#guard mMro == #[mdl "M", .std "builtins.dict", mdl "Base", objectNode]
#guard !overDict.admitsOperation mMro .len && !overDict.classDefines (mdl "M") "keys"

-- A nested class `Outer.Inner` is a model class of its own, and a name of `Outer`.
def nested : AdmissionInfo := infoOf #[.classDef { cdef "Outer" #[] with
  subclasses := #[cdef "Inner" #["ping"]] }]
#guard nested.classes.contains ("m", #["Outer", "Inner"])
#guard nested.classDefines (.model "m" #["Outer", "Inner"]) "ping"
#guard nested.classDefines (mdl "Outer") "Inner"

-- Two inputs with one module name can't make a table.
#guard (buildTable #[{ module := StrataPython.ModuleName.ofString! "m", version := none, sigs := #[] },
  { module := StrataPython.ModuleName.ofString! "m", version := none, sigs := #[] }]).toOption.isNone

/-- The model module `m` with the signatures `sigs`. -/
def input (m : String) (sigs : Array Signature) : ModelInput :=
  { module := StrataPython.ModuleName.ofString! m, version := none, sigs }

/-- The rule IDs of the errors with which `buildTable` rejects `inputs`. -/
def errorRules (inputs : Array ModelInput) : Array String :=
  match buildTable inputs with
  | .ok _ => #[]
  | .error es => es.map (·.rule)

/-- `m.n` as a PySpec name. -/
def ident (m n : String) : StrataPython.PythonIdent :=
  { pythonModule := StrataPython.ModuleName.ofString! m, name := n }

-- `a` imports from `b`, and `b` from `a`: both modules are in an import cycle.
#guard errorRules #[input "a" #[.externTypeDecl "X" (ident "b" "Y")],
  input "b" #[.externTypeDecl "Y" (ident "a" "X")]] == #["import-cycle", "import-cycle"]
-- The nested class `Outer.Inner` and a top-level class `Inner` share the flattened name `m.Inner`.
#guard errorRules #[input "m" #[.classDef { cdef "Outer" #[] with subclasses := #[cdef "Inner" #[]] },
  .classDef (cdef "Inner" #[])]] == #["ambiguous-nested-class"]

-- `b.R` imports `a.C`, and `c.S` imports `b.R`: `resolve` follows both imports to the class.
def reexports : Table :=
  match buildTable #[input "a" #[.classDef (cdef "C" #["f"])],
    input "b" #[.externTypeDecl "R" (ident "a" "C")],
    input "c" #[.externTypeDecl "S" (ident "b" "R")]] with
  | .ok t => t
  | .error _ => {}
#guard (reexports.classOf? (ident "c" "S")).map (·.fullName) == some "a.C"
#guard (reexports.classOf? (ident "b" "R")).map (·.fullName) == some "a.C"
#guard (reexports.classOf? (ident "b" "missing")).isNone

-- An import of `c.S` is a chain of three imports, to `c.S`, `b.R` and `a.C`. With less fuel than
-- that, the chain fails closed.
#guard (Models.ofTable reexports).entryRefFuel 2 (.imported (ident "c" "S")) == .ambiguous
#guard (Models.ofTable reexports).entryRefFuel 3 (.imported (ident "c" "S")) == .cls "a" #["C"]
#guard (Models.ofTable reexports).entryRef (.imported (ident "c" "S")) == .cls "a" #["C"]

-- The names of a model module are its functions, classes, type aliases and imports, but not its
-- ghosts; its classes list their bases.
def mixed : Table :=
  match buildTable #[input "a" #[.classDef (cdef "C" #[])],
    input "m" #[.classDef (cdef "K" #[] #["builtins.Exception", "a.C"]),
      .functionDecl { (default : FunctionDecl) with name := "f" },
      .typeDef { loc := .none, nameLoc := .none, name := "T", definition := default },
      .ghostDecl { name := "g", loc := .none }, .externTypeDecl "R" (ident "a" "C")]] with
  | .ok t => t
  | .error _ => {}
#guard ((specNames mixed).lookup "m").map (·.mergeSort) == some ["K", "R", "T", "f"]
#guard specClassList mixed == [("a", "C", []), ("m", "K", ["Exception", "a.C"])]

-- The modules that the imports connect to a module of `start`, following each import in both
-- directions. Here `q` is in `start`: `p` imports `q`, `q` imports `r`, and `s` imports `r` too,
-- so a list in `r` that `q` fills may reach `s`. `t` and `u` connect only to each other.
#guard (connectedTo (Std.HashMap.ofList [("p", ["q"]), ("q", ["r"]), ("r", []), ("s", ["r"]),
  ("t", ["u"]), ("u", [])]) (Std.HashSet.ofList ["q"])).toList.mergeSort == ["p", "q", "r", "s"]

-- The analysis-based rule `model-special-methods` is unchecked for a module that a model value may
-- reach, with the reason that `check` gives, and checked for any other module, on a run that
-- PyLate v0 finished.
def ran : PyLateRun := .ran [] [] [] [] {}
#guard (analysisVerdict "m" ran (modelReach := some "why")).2.1.any fun u =>
  u.rule == .modelSpecialMethods && u.reason == "why"
#guard ((analysisVerdict "m" ran (modelReach := none)).2.2.map (·.rule)).contains .modelSpecialMethods
-- A module that reaches no model gets it as checked, whatever the run, also
-- when PyLate v0 refuses the module or assumes something. (`check` lists it as unchecked when
-- another program module imports the module, and, when the program uses PySpec models, gives
-- `modelReach` to a module with code that outside code may call with a model value, such as a root
-- function with a parameter that PyLate v0 assumes exactly of its class (`param-exact-class`).)
#guard (analysisVerdict "m" (.refused ["import"]) (modelReach := none)).2.2.any
  (·.rule == .modelSpecialMethods)
#guard !((analysisVerdict "m" (.refused ["import"]) (modelReach := none)).2.1.map (·.rule)).contains .modelSpecialMethods
#guard (analysisVerdict "m" (.ran [{ kind := "dispatch-any", range := .none, detail := "" }] [] [] [] {})
  (modelReach := none)).2.2.any (·.rule == .modelSpecialMethods)
-- `model-callbacks` is decided the same way.
#guard (analysisVerdict "m" ran (modelReach := some "why")).2.1.any fun u =>
  u.rule == .modelCallbacks && u.reason == "why"
#guard ((analysisVerdict "m" ran (modelReach := none)).2.2.map (·.rule)).contains .modelCallbacks
#guard !((analysisVerdict "m" (.refused ["import"]) (modelReach := none)).2.1.map (·.rule)).contains .modelCallbacks

-- Only `None`, `bool`, a `Literal` of `True`, `False` and `None`, and a `|` of these hold no model
-- value. `bool` must be the builtin, and `Literal` typing's: here `m` imports `Literal` from typing,
-- and `n` binds `bool`.
private def ex (n : String) : StrataPython.expr SourceRange :=
  .Name SourceRange.none ⟨SourceRange.none, n⟩ (.Load SourceRange.none)
private def cnst (c : StrataPython.constant SourceRange) : StrataPython.expr SourceRange :=
  .Constant SourceRange.none c ⟨SourceRange.none, none⟩
private def orE (a b : StrataPython.expr SourceRange) : StrataPython.expr SourceRange :=
  .BinOp SourceRange.none a (.BitOr SourceRange.none) b
private def literal (vs : Array (StrataPython.expr SourceRange)) : StrataPython.expr SourceRange :=
  .Subscript SourceRange.none (ex "Literal") (.Tuple SourceRange.none ⟨SourceRange.none, vs⟩
    (.Load SourceRange.none)) (.Load SourceRange.none)
private def env : TypingEnv :=
  { typingEnv (programInfo #[]) with
    named := Std.HashMap.ofList [(("m", "Literal"), "Literal")]
    bindings := Std.HashMap.ofList [("n", Std.HashMap.ofList [("bool", #[{ name := "bool", range := .none }])])] }
/-- Whether `mayHoldModelValue` finds that `e`, evaluated at the top level of module `m`, may hold a
model value. -/
private def may (m : String) (e : StrataPython.expr SourceRange) : Bool :=
  mayHoldModelValue env m e
#guard !may "m" (cnst (.ConNone SourceRange.none))
#guard !may "m" (ex "bool")
#guard !may "m" (orE (ex "bool") (cnst (.ConNone SourceRange.none)))
#guard !may "m"
  (literal #[cnst (.ConTrue SourceRange.none), cnst (.ConFalse SourceRange.none), cnst (.ConNone SourceRange.none)])
#guard may "m" (ex "object") && may "m" (ex "int")
#guard may "m" (orE (ex "bool") (ex "int"))
#guard may "m" (cnst (.ConString SourceRange.none ⟨SourceRange.none, "bool"⟩))
#guard may "m" (literal #[cnst (.ConPos SourceRange.none ⟨SourceRange.none, 1⟩)])
#guard may "m" (literal #[])
-- `n` binds `bool`, and `k` doesn't bind `Literal` to typing's.
#guard may "n" (ex "bool")
#guard may "k" (literal #[cnst (.ConTrue SourceRange.none)])

-- A module that a model value may reach gets no fact besides `py.admission`, even from a run that
-- would give facts. `py.admission` lists the model modules, also when there are none, and the
-- trusted assumptions about PySpec models only when they are given.
#guard (factsOf "" #[] false ran #[] #[]).module.size == 2
#guard ((factsOf "" #[] false ran #[] #[] (modelValues := true)).module.map (reprStr ·.1)) ==
  #[reprStr (StrataPython.Dyn.Facts.key ["admission"])]
#guard reprStr (admissionAttr #[] #[]) == reprStr ((StrataPython.Dyn.Facts.key ["admission"],
  .record #[(Strata.Dyn.Name.base.str "checked", .list #[]),
    (Strata.Dyn.Name.base.str "unchecked", .list #[]),
    (Strata.Dyn.Name.base.str "models", .list #[])]) : Strata.Dyn.Attr)
#guard reprStr (admissionAttr #[] #[] (modelTrustKinds.map (·.1)) ["lib", "lib.sub"]) ==
  reprStr ((StrataPython.Dyn.Facts.key ["admission"], .record #[
    (Strata.Dyn.Name.base.str "checked", .list #[]), (Strata.Dyn.Name.base.str "unchecked", .list #[]),
    (Strata.Dyn.Name.base.str "models", .list #[.const (.str "lib"), .const (.str "lib.sub")]),
    (Strata.Dyn.Name.base.str "trustingModels", .list #[
      .const (.str "library-runs-no-program-code"), .const (.str "faithful-models"),
      .const (.str "library-finalizers"), .const (.str "model-element-types")])]) : Strata.Dyn.Attr)

-- The exception hierarchy of the syntactic rules (`exceptionParent`) agrees with `stdBases`, which
-- `ModelMroTest` checks against CPython 3.12: each admitted exception class other than
-- `BaseException` has one base there, its parent.
#guard builtinExceptions.all fun e => e == "BaseException" ||
  (stdBases[s!"builtins.{e}"]?).map (·.toList) == (exceptionParent e).map ([s!"builtins.{·}"])

end StrataPython.Admission.ModelTableTest
