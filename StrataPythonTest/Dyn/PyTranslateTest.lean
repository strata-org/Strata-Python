/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.DDM
public import StrataDyn.WF
public import StrataPython.Dyn.Translate
public import StrataPython.Dyn.Canonical
import all StrataPython.Dyn.Translate
import all StrataPython.Dyn.Scope
import StrataDyn.Env.WF
-- The translator and the checker both run as compiled code below.
meta import StrataDyn.DDM
meta import StrataDyn.WF
meta import StrataPython.Dyn.Translate
meta import StrataPython.Dyn.Canonical
meta import StrataPythonTest.Dyn.TestUtil

set_option autoImplicit false

/-!
# The translator's output is well formed

Python ASTs written by hand, so these run without Python.  `StrataPythonTestExtra/
DynTranslateTest.lean` checks the corpus.

    x = 1
    def f(a):
        while a < x:
            a = a + 1
        return a
    f(2)
    g = 1j
-/

namespace StrataPython.Dyn.PyTranslateTest

open Strata.Dyn
open StrataPython.Dyn.PyTranslate
open StrataPython (stmt expr)
open StrataDDM (SourceRange)

private def none' : SourceRange := .none

private def load (s : String) : expr SourceRange := .Name none' ⟨none', s⟩ (.Load none')

private def store (s : String) : expr SourceRange := .Name none' ⟨none', s⟩ (.Store none')

private def int (n : Nat) : expr SourceRange :=
  .Constant none' (.ConPos none' ⟨none', n⟩) ⟨none', none⟩

private def assign (x : String) (e : expr SourceRange) : stmt SourceRange :=
  .Assign none' ⟨none', #[store x]⟩ e ⟨none', none⟩

private def fDef : stmt SourceRange :=
  let a : StrataPython.arg SourceRange := .mk_arg none' ⟨none', "a"⟩ ⟨none', none⟩ ⟨none', none⟩
  let args : StrataPython.arguments SourceRange :=
    .mk_arguments none' ⟨none', #[]⟩ ⟨none', #[a]⟩ ⟨none', none⟩ ⟨none', #[]⟩ ⟨none', #[]⟩
      ⟨none', none⟩ ⟨none', #[]⟩
  let test := .Compare none' (load "a") ⟨none', #[.Lt none']⟩ ⟨none', #[load "x"]⟩
  let loop := .While none' test ⟨none', #[assign "a" (.BinOp none' (load "a") (.Add none')
    (int 1))]⟩ ⟨none', #[]⟩
  .FunctionDef none' ⟨none', "f"⟩ args ⟨none', #[loop, .Return none' ⟨none', some (load "a")⟩]⟩
    ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', none⟩ ⟨none', #[]⟩

private def call : stmt SourceRange :=
  .Expr none' (.Call none' (load "f") ⟨none', #[int 2]⟩ ⟨none', #[]⟩)

private def complexLit : stmt SourceRange :=
  assign "g" (.Constant none' (.ConComplex none' ⟨none', "0.0"⟩ ⟨none', "1.0"⟩) ⟨none', none⟩)

private def supported : Result := translate "m" #[assign "x" (int 1), fDef, call]

private def withComplex : Result := translate "m" #[assign "x" (int 1), fDef, call, complexLit]

#guard (StrataPython.Dyn.TestUtil.dottedNames supported.module.raw).isEmpty

#guard supported.ok

-- The module body, then `f`.
#guard supported.module.raw.funcs.map (nameText ·.name) = #["m.<module>", "m.f"]

/-- Bytes `a` to `b`. -/
private def rangeAt (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

/-- The integer literal `n` at `r`. -/
private def intAt (r : SourceRange) (n : Nat) : expr SourceRange :=
  .Constant r (.ConPos r ⟨r, n⟩) ⟨r, none⟩

/-- `x = 1` at bytes 0 to 5, then `y = 2` at 6 to 11. -/
private def ranged : Result := translate "m"
  #[.Assign (rangeAt 0 5) ⟨none', #[store "x"]⟩ (intAt (rangeAt 4 5) 1) ⟨none', none⟩,
    .Assign (rangeAt 6 11) ⟨none', #[store "y"]⟩ (intAt (rangeAt 10 11) 2) ⟨none', none⟩]

/-- The ranges of `fn`'s applications. -/
private def ranges (fn : Func Py.env Info) : Array SourceRange :=
  fn.blocks.flatMap fun b => b.instrs.filterMap fun | .apply i .. => some i.range | _ => none

-- The module and its body span both statements.  Each literal's instruction carries the
-- literal's range, and each store its statement's.  The rest (setting `__name__` and
-- `__doc__`, returning `None`) carries the body's range.
#guard ranged.module.raw.info.range == rangeAt 0 11
#guard ranged.module.raw.funcs.map (·.info.range) == #[rangeAt 0 11]
#guard ((ranged.module.raw.funcs[0]?.map ranges).getD #[]).filter (· != rangeAt 0 11) ==
  #[rangeAt 4 5, rangeAt 0 5, rangeAt 0 5, rangeAt 10 11, rangeAt 6 11, rangeAt 6 11]

/-! ## Each loop's head carries its loop statement's range

A later stage finds the loop records of a source loop through the source range of its head block,
which the canonicalization pass keeps. -/

/-- `while a: pass` at bytes 20 to 40, then `for i in a: if i: pass` at 41 to 60, in a function.
The `if` ends the `for` head block under its own range, so the head block keeps the `for`'s range
only because it was started with it. -/
private def loops : Result :=
  let a : StrataPython.arg SourceRange := .mk_arg none' ⟨none', "a"⟩ ⟨none', none⟩ ⟨none', none⟩
  let args : StrataPython.arguments SourceRange :=
    .mk_arguments none' ⟨none', #[]⟩ ⟨none', #[a]⟩ ⟨none', none⟩ ⟨none', #[]⟩ ⟨none', #[]⟩
      ⟨none', none⟩ ⟨none', #[]⟩
  let w := .While (rangeAt 20 40) (load "a") ⟨none', #[.Pass none']⟩ ⟨none', #[]⟩
  let f := .For (rangeAt 41 60) (store "i") (load "a")
    ⟨none', #[.If (rangeAt 50 59) (load "i") ⟨none', #[.Pass none']⟩ ⟨none', #[]⟩]⟩ ⟨none', #[]⟩
    ⟨none', none⟩
  translate "m" #[.FunctionDef (rangeAt 0 60) ⟨none', "f"⟩ args ⟨none', #[w, f]⟩ ⟨none', #[]⟩
    ⟨none', none⟩ ⟨none', none⟩ ⟨none', #[]⟩]

/-- The range of the head block of each loop that `fn`'s `py.loops` attribute records. -/
private def headRanges (fn : Func Py.env Info) : List SourceRange :=
  ((PyCanonical.records? fn.info).getD []).filterMap fun r =>
    (fn.blocks.find? (·.label == r.head)).map (·.info.range)

#guard loops.ok
#guard ((loops.module.raw.funcs.find? (nameText ·.name == "m.f")).map headRanges) ==
  some [rangeAt 20 40, rangeAt 41 60]
-- The canonicalization pass keeps them.
#guard (match PyCanonical.runModule loops.module with
  | .ok cm => (cm.canonical.module.raw.funcs.find? (nameText ·.name == "m.f")).map headRanges
  | .error _ => none) == some [rangeAt 20 40, rangeAt 41 60]

-- A rejected complex literal is a diagnostic.
#guard withComplex.diagnostics.map (·.message) = #["complex literal is not supported"]

/-- `a, b += 1`, which CPython's parser rejects, built by hand: the translator reports an
internal error rather than dropping the statement. -/
private def augTuple : Result := translate "m" #[.AugAssign none'
  (.Tuple none' ⟨none', #[store "a", store "b"]⟩ (.Store none')) (.Add none') (int 1)]

#guard augTuple.diagnostics.map (·.message) = #["a target CPython rejects"]

#guard augTuple.diagnostics.all (·.kind == .internal)

/-- `[1 for …]` with no `for` clause, which CPython's parser never produces, built by hand: an
internal error. -/
private def noGenerator : Result :=
  translate "m" #[assign "x" (.ListComp none' (int 1) ⟨none', #[]⟩)]

#guard noGenerator.diagnostics.map (·.message) = #["list comprehension without a generator"]
#guard noGenerator.diagnostics.all (·.kind == .internal)

/-! ## Comprehensions in a class body that use `__classdict__`

CPython 3.12's compiler fails on these programs, so no `.py` test can bring them, but an Ion AST
can.  In each, a comprehension in a class body reads `__classdict__`, or a function in it does.
CPython inlines the comprehension, so `__classdict__` is free in the class body.  The comprehension
is rejected, also in code that never runs. -/

/-- `lambda ps: body` at bytes `n` to `n + 1`. -/
private def lambdaAt (n : Nat) (ps : Array String) (body : expr SourceRange) : expr SourceRange :=
  let arg (p : String) : StrataPython.arg SourceRange :=
    .mk_arg none' ⟨none', p⟩ ⟨none', none⟩ ⟨none', none⟩
  .Lambda (rangeAt n (n + 1)) (.mk_arguments none' ⟨none', #[]⟩ ⟨none', ps.map arg⟩ ⟨none', none⟩
    ⟨none', #[]⟩ ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', #[]⟩) body

/-- `for _ in ()`. -/
private def overEmpty : comprehension SourceRange :=
  .mk_comprehension none' (store "_") (.Tuple none' ⟨none', #[]⟩ (.Load none')) ⟨none', #[]⟩
    (.IntPos none' ⟨none', 0⟩)

/-- `[elt for _ in ()]` at bytes `n` to `n + 1`. -/
private def compAt (n : Nat) (elt : expr SourceRange) : expr SourceRange :=
  .ListComp (rangeAt n (n + 1)) elt ⟨none', #[overEmpty]⟩

/-- `return v`. -/
private def ret (v : expr SourceRange) : stmt SourceRange := .Return none' ⟨none', some v⟩

/-- `class name:` with `body` at bytes `n` to `n + 1`, and no bases, keywords, decorators or type
parameters.  The translator finds a statement's scope by its range, so sibling scopes need
distinct ranges. -/
private def classOf (n : Nat) (name : String) (body : Array (stmt SourceRange)) :
    stmt SourceRange :=
  .ClassDef (rangeAt n (n + 1)) ⟨none', name⟩ ⟨none', #[]⟩ ⟨none', #[]⟩ ⟨none', body⟩ ⟨none', #[]⟩ ⟨none', #[]⟩

/-- `def name():` with `body` at bytes `n` to `n + 1`. -/
private def funcOf (n : Nat) (name : String) (body : Array (stmt SourceRange)) :
    stmt SourceRange :=
  let args : StrataPython.arguments SourceRange :=
    .mk_arguments none' ⟨none', #[]⟩ ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', #[]⟩ ⟨none', #[]⟩
      ⟨none', none⟩ ⟨none', #[]⟩
  .FunctionDef (rangeAt n (n + 1)) ⟨none', name⟩ args ⟨none', body⟩ ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', none⟩
    ⟨none', #[]⟩

/-- The diagnostics' messages of translating `stmts` as the module `m`. -/
private def messagesOf (stmts : Array (stmt SourceRange)) : Array String :=
  (translate "m" stmts).diagnostics.map (·.message)

/-- The translator's rejection of a comprehension in a class body that reads `__classdict__`
without binding it. -/
private def classdictRejection : String :=
  "a comprehension in a class body that reads __classdict__ without binding it is not supported"

/-- The diagnostics of translating `stmts` as the module `m`, with their ranges. -/
private def rejectionsOf (stmts : Array (stmt SourceRange)) : Array (String × SourceRange) :=
  (translate "m" stmts).diagnostics.map fun d => (d.message, d.range)

/-- `def m(): return __classdict__` at bytes `n` to `n + 1`. -/
private def readsClassdict (n : Nat) : stmt SourceRange := funcOf n "m" #[ret (load "__classdict__")]

-- `class A: xs = [__classdict__ for _ in ()]`, without and with a method that reads
-- `__classdict__`.
#guard rejectionsOf #[classOf 0 "A" #[assign "xs" (compAt 10 (load "__classdict__"))]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[classOf 0 "A" #[assign "xs" (compAt 10 (load "__classdict__")),
    readsClassdict 11]] == #[(classdictRejection, rangeAt 10 11)]

-- `class A: fs = [(lambda: __classdict__) for _ in ()]`, without and with the method.
#guard rejectionsOf #[classOf 0 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__classdict__")))]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[classOf 0 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__classdict__"))),
    readsClassdict 12]] == #[(classdictRejection, rangeAt 10 11)]

-- `class A: xs = [list(__classdict__ for _ in ()) for _ in ()]`: the comprehension is rejected,
-- not the generator expression in it.
#guard rejectionsOf #[classOf 0 "A" #[assign "xs" (compAt 10 (.Call none' (load "list")
    ⟨none', #[.GeneratorExp (rangeAt 11 12) (load "__classdict__") ⟨none', #[overEmpty]⟩]⟩
    ⟨none', #[]⟩))]] == #[(classdictRejection, rangeAt 10 11)]

-- A class in a function that has no `__classdict__`: the comprehension, and a lambda in a
-- comprehension beside a method that reads `__classdict__`.
#guard rejectionsOf #[funcOf 0 "f" #[classOf 1 "A" #[assign "xs" (compAt 10 (load "__classdict__"))]]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[funcOf 0 "f" #[classOf 1 "A"
    #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__classdict__"))), readsClassdict 12]]] ==
  #[(classdictRejection, rangeAt 10 11)]

-- `class G: global __classdict__; xs = [__classdict__ for _ in ()]`, which CPython 3.12 compiles
-- into code that crashes: the comprehension is rejected.
#guard rejectionsOf #[classOf 0 "G" #[.Global none' ⟨none', #[⟨none', "__classdict__"⟩]⟩,
    assign "xs" (compAt 10 (load "__classdict__"))]] == #[(classdictRejection, rangeAt 10 11)]

-- A comprehension in a class `C` in a class `A` whose body reads the `__classdict__` of the
-- function around it: `A` has no cell, and the comprehension is rejected.
#guard rejectionsOf #[funcOf 0 "f" #[assign "__classdict__" (int 1),
    classOf 1 "A" #[assign "a" (load "__classdict__"),
      classOf 2 "C" #[assign "xs" (compAt 10 (load "__classdict__"))]]]] ==
  #[(classdictRejection, rangeAt 10 11)]

-- A class that binds `__classdict__` and reads it in a comprehension, in a function whose
-- `__classdict__` is a cell: the class captures that cell, and the comprehension is rejected.
#guard rejectionsOf #[funcOf 0 "f" #[assign "__classdict__" (int 1),
    funcOf 1 "g" #[ret (load "__classdict__")],
    classOf 2 "A" #[assign "__classdict__" (int 2), assign "ys" (compAt 10 (load "__classdict__"))]]] ==
  #[(classdictRejection, rangeAt 10 11)]

-- The same comprehension in code that never runs, which the translator doesn't lower: after the
-- `break` of `while x: break` in a class body, in a class with no cell around it and in one in a
-- function whose `__classdict__` is a cell, and in a class after that function's `return 1`.
#guard rejectionsOf #[classOf 0 "A" #[.While none' (load "x") ⟨none', #[.Break none',
    assign "xs" (compAt 10 (load "__classdict__"))]⟩ ⟨none', #[]⟩]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[funcOf 0 "f" #[assign "__classdict__" (int 1),
    funcOf 1 "g" #[ret (load "__classdict__")],
    classOf 2 "A" #[.While none' (load "x") ⟨none', #[.Break none',
      assign "ys" (compAt 10 (load "__classdict__"))]⟩ ⟨none', #[]⟩]]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[funcOf 0 "f" #[assign "__classdict__" (int 1),
    funcOf 1 "g" #[ret (load "__classdict__")], ret (int 1),
    classOf 2 "A" #[assign "ys" (compAt 10 (load "__classdict__"))]]] ==
  #[(classdictRejection, rangeAt 10 11)]

-- `class A: xs = [[__classdict__ for _ in ()] for _ in ()]`, where it runs and after a `break`:
-- only the outer comprehension is rejected.
#guard rejectionsOf #[classOf 0 "A" #[assign "xs" (compAt 10 (compAt 11 (load "__classdict__")))]] ==
  #[(classdictRejection, rangeAt 10 11)]
#guard rejectionsOf #[classOf 0 "A" #[.While none' (load "x") ⟨none', #[.Break none',
    assign "xs" (compAt 10 (compAt 11 (load "__classdict__")))]⟩ ⟨none', #[]⟩]] ==
  #[(classdictRejection, rangeAt 10 11)]

/-! ## Functions in a class body's comprehension that use `__class__`, in a class without its cell

CPython 3.12's compiler fails on these programs, since the class has no `__class__` cell for
the function to capture: only that function uses `__class__` or `super()`.  The translator rejects
the function. -/

/-- `super().f()`. -/
private def superF : expr SourceRange :=
  .Call none' (.Attribute none' (.Call none' (load "super") ⟨none', #[]⟩ ⟨none', #[]⟩) ⟨none', "f"⟩
    (.Load none')) ⟨none', #[]⟩ ⟨none', #[]⟩

/-- The translator's rejection of a function that finds no `__class__` cell. -/
private def classCellRejection : String :=
  "a function in a class body's comprehension that uses __class__ or super() when the class has no \
  __class__ cell is not supported"

-- `class A: fs = [(lambda: __class__) for _ in ()]`.
#guard messagesOf #[classOf 0 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__class__")))]] ==
  #[classCellRejection]

-- `lambda: super`, whose `super` makes CPython's compiler give the lambda a free `__class__`.
#guard messagesOf #[classOf 0 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "super")))]] ==
  #[classCellRejection]

-- `lambda s: super().f()`.
#guard messagesOf #[classOf 0 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #["s"] superF))]] ==
  #[classCellRejection]

-- The lambda in a comprehension in a comprehension: `[[(lambda: __class__) for _ in ()] for _ in ()]`.
#guard messagesOf #[classOf 0 "A"
    #[assign "xs" (compAt 10 (compAt 11 (lambdaAt 12 #[] (load "__class__"))))]] ==
  #[classCellRejection]

-- The class `A` in a function `m` in a class `B`, with and without a read of `m`'s `__class__` in
-- `A`'s body: the lambda doesn't capture `m`'s `__class__`, which `A`'s body captures.  With the
-- read, `A`'s body has its own `__class__`, so the scope pass also rejects the comprehension.
#guard messagesOf #[classOf 0 "B" #[funcOf 1 "m" #[classOf 2 "A"
    #[assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__class__")))]]]] == #[classCellRejection]
#guard messagesOf #[classOf 0 "B" #[funcOf 1 "m" #[classOf 2 "A"
    #[assign "c" (load "__class__"), assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__class__")))]]]] ==
  #["reading '__class__' in a class-body comprehension whose class body has its own '__class__' " ++
      "is not supported", classCellRejection]

-- The same lambda in code that never runs, which the translator doesn't lower: after the `break`
-- of `while x: break` in `class A`'s body, and in a class `A` after `return 1` in `def f()`.  The
-- scope pass rejects the lambda there.
#guard messagesOf #[classOf 0 "A" #[.While none' (load "x") ⟨none', #[.Break none',
    assign "fs" (compAt 10 (lambdaAt 11 #[] (load "__class__")))]⟩ ⟨none', #[]⟩]] ==
  #[classCellRejection]
#guard messagesOf #[funcOf 0 "f" #[.Return none' ⟨none', some (int 1)⟩,
    classOf 1 "A" #[assign "fs" (compAt 10 (lambdaAt 11 #[] superF))]]] == #[classCellRejection]

/-! ## The argument-binding prologue

    def f(a, b=2, /, x=3, *rest, y, z=5, **kw):
        return a

The `def` evaluates the defaults into the `__defaults__` tuple `(2, 3)` and the `__kwdefaults__`
dict `{'z': 5}`, which `py.mkClosureWithDefaults` keeps on the function object.  The prologue's
`bindArgsWithDefaults` binds `args` and `kwargs` to the parameters from them, as CPython does, and
each parameter, `rest` and `kw` is taken from its result with `tupleGet`. -/

/-- The parameter `s`, without an annotation. -/
private def param (s : String) : StrataPython.arg SourceRange :=
  .mk_arg none' ⟨none', s⟩ ⟨none', none⟩ ⟨none', none⟩

private def bindingDef : stmt SourceRange :=
  let args : StrataPython.arguments SourceRange :=
    .mk_arguments none' ⟨none', #[param "a", param "b"]⟩ ⟨none', #[param "x"]⟩
      ⟨none', some (param "rest")⟩ ⟨none', #[param "y", param "z"]⟩
      ⟨none', #[.missing_expr none', .some_expr none' (int 5)]⟩ ⟨none', some (param "kw")⟩
      ⟨none', #[int 2, int 3]⟩
  .FunctionDef none' ⟨none', "f"⟩ args ⟨none', #[.Return none' ⟨none', some (load "a")⟩]⟩
    ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', none⟩ ⟨none', #[]⟩

private def binding : Result := translate "m" #[bindingDef]

#guard binding.ok

/--
info: module m {
  func @|m.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      jump ^start.0()
    start.0():
      %globals.0 : py.Value = py.moduleDict("m")
      %str.0 : py.Value = py.strLit("m")
      %str.1 : py.Value = py.strLit("__name__")
      %store.0 : base.Unit = py.setItem(%globals.0, %str.1, %str.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %str.2 : py.Value = py.strLit("__doc__")
      %store.1 : base.Unit = py.setItem(%globals.0, %str.2, %none.0) ^propagate.0()
      %int.0 : py.Value = py.intLit(2)
      %int.1 : py.Value = py.intLit(3)
      %int.2 : py.Value = py.intLit(5)
      %str.3 : py.Value = py.strLit("z")
      %defaults.0 : py.Value = py.mkTuple(%int.0, %int.1)
      %kwdefaults.0 : py.Value = py.mkKwargs(%str.3, %int.2)
      %clo.0 : py.Value = py.mkClosureWithDefaults[[]](@m.f, "f", "m", %defaults.0, %kwdefaults.0)
      %str.4 : py.Value = py.strLit("f")
      %store.2 : base.Unit = py.setItem(%globals.0, %str.4, %clo.0) ^propagate.0()
      %none.1 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.1)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @m.f(%defaults.0 : py.Value, %kwdefaults.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%defaults.0 : py.Value, %kwdefaults.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %a.0 : py.Value = py.undef("a")
      %a.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%a.0)
      %b.0 : py.Value = py.undef("b")
      %b.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%b.0)
      %x.0 : py.Value = py.undef("x")
      %x.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%x.0)
      %y.0 : py.Value = py.undef("y")
      %y.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%y.0)
      %z.0 : py.Value = py.undef("z")
      %z.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%z.0)
      %rest.0 : py.Value = py.undef("rest")
      %rest.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%rest.0)
      %kw.0 : py.Value = py.undef("kw")
      %kw.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%kw.0)
      %bound.0 : py.Value = py.bindArgsWithDefaults(%args.0, %kwargs.0, %defaults.0, %kwdefaults.0, "f", 2, 3, true, true, "a", "b", "x", "y", "z") ^propagate.0()
      %a.1 : py.Value = py.tupleGet(%bound.0, 0)
      %set.0 : base.Unit = base.refSet[py.Value](%a.cell.0, %a.1)
      %b.1 : py.Value = py.tupleGet(%bound.0, 1)
      %set.1 : base.Unit = base.refSet[py.Value](%b.cell.0, %b.1)
      %x.1 : py.Value = py.tupleGet(%bound.0, 2)
      %set.2 : base.Unit = base.refSet[py.Value](%x.cell.0, %x.1)
      %y.1 : py.Value = py.tupleGet(%bound.0, 3)
      %set.3 : base.Unit = base.refSet[py.Value](%y.cell.0, %y.1)
      %z.1 : py.Value = py.tupleGet(%bound.0, 4)
      %set.4 : base.Unit = base.refSet[py.Value](%z.cell.0, %z.1)
      %rest.1 : py.Value = py.tupleGet(%bound.0, 5)
      %set.5 : base.Unit = base.refSet[py.Value](%rest.cell.0, %rest.1)
      %kw.1 : py.Value = py.tupleGet(%bound.0, 6)
      %set.6 : base.Unit = base.refSet[py.Value](%kw.cell.0, %kw.1)
      jump ^start.0()
    start.0():
      %a.2 : py.Value = base.refGet[py.Value](%a.cell.0)
      %a.3 : py.Value = py.requireDefined(%a.2, "a", "UnboundLocalError", "cannot access local variable 'a' where it is not associated with a value") ^propagate.0()
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%a.3)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}
-/
#guard_msgs in
#eval IO.println (toString binding.module)

/-! ## A function whose build fails is a stub

Each failure is an internal error, and the function is replaced by its stub, so the module
is still checked. -/

private def fName : Name := .str (.str .base "m") "f"
private def gName : Name := .str (.str .base "m") "g"

/-- Build `name`, taking one value, with `body`. -/
private def built (name : Name) (body : PyBuild.PyM Info Unit) :
    {fn : Func Py.env Info // fn.WF} × Array String :=
  let (f, st) := builtFunc name #[(.str .base "a", Py.Value)] none' fun _ => do
    body
    return ({} : TState)
  (f, st.diagnostics.map fun d => s!"{d.kind.text}: {d.message}")

/-- A body that closes its block twice, a misuse. -/
private def misused : PyBuild.PyM Info Unit := do
  (Build.unreachable : BuildM Py.env Info Unit)
  (Build.unreachable : BuildM Py.env Info Unit)

/-- A body that returns a `Bool`, so the function is not well formed. -/
private def wrongResult : PyBuild.PyM Info Unit := do
  (do Build.Raw.ret (← Build.emitConst (.str .base "r") (.bool true)) :
    BuildM Py.env Info Unit)

/-- A body that refers to `m.g` and returns `None`. -/
private def callsG : PyBuild.PyM Info Unit := do
  let _ ← (PyBuild.emitFunc gName #[Py.Value] : PyBuild.PyM Info ValId)
  PyBuild.emitReturnNone

private def printed (r : {fn : Func Py.env Info // fn.WF} × Array String) : IO Unit := do
  for d in r.2 do IO.println d
  IO.println (r.1.val.format .full)

/-- info: internal error: m.g: a block finished with no block open
module m.g {
  func @m.g(%a.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : py.Value):
      unreachable
  }
} -/
#guard_msgs in
#eval printed (built gName misused)

/-- info: internal error: m.g is not well formed
module m.g {
  func @m.g(%a.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : py.Value):
      unreachable
  }
} -/
#guard_msgs in
#eval printed (built gName wrongResult)

/-- A body that branches on `True` to `l` and `r`, both of which jump to `j`.  `l` defines a
`None`, and `j` returns it if `outside`, where it is out of scope, as `r` also enters `j`;
otherwise `j` returns a `None` of its own. -/
private def joins (outside : Bool) : PyBuild.PyM Info Unit := do
  let c ← (Build.emitConst (.str .base "c") (.bool true) : BuildM Py.env Info ValId)
  let l ← (Build.Raw.freshLabel "l" : BuildM Py.env Info Label)
  let r ← (Build.Raw.freshLabel "r" : BuildM Py.env Info Label)
  let j ← (Build.Raw.freshLabel "j" : BuildM Py.env Info Label)
  (Build.finishBlock (.branch {} c (Build.Raw.goto l) (Build.Raw.goto r)) :
    BuildM Py.env Info Unit)
  (Build.Raw.startBlock l : BuildM Py.env Info Unit)
  let v ← PyBuild.noneLit
  (Build.finishBlock (.jump {} (Build.Raw.goto j)) : BuildM Py.env Info Unit)
  (Build.Raw.startBlock r : BuildM Py.env Info Unit)
  (Build.finishBlock (.jump {} (Build.Raw.goto j)) : BuildM Py.env Info Unit)
  (Build.Raw.startBlock j : BuildM Py.env Info Unit)
  if outside then PyBuild.emitReturn v else PyBuild.emitReturnNone

-- A use out of scope is an internal error that says why.
/-- info: internal error: m.g is not well formed: `%none.0` (defined in `l.0`) is used in `j.0`, reachable via `entry.0 → r.0 → j.0` without it -/
#guard_msgs in
#eval show IO Unit from for d in (built gName (joins true)).2 do IO.println d

-- Its twin builds.
#guard (built gName (joins false)).2.isEmpty

-- A body without a failure is kept as built.
#guard (built gName PyBuild.emitReturnNone).2.isEmpty
#guard (built gName PyBuild.emitReturnNone).1.val.blocks.size == 1

-- A caller of a stub gives a checked module, with no further diagnostic.
#guard (assemble (.str .base "m") #[(built fName callsG).1, (built gName wrongResult).1]
  none').2.isEmpty
#guard (assemble (.str .base "m") #[(built fName callsG).1, (built gName wrongResult).1]
  none').1.raw.funcs.map (nameText ·.name) = #["m.f", "m.g"]

-- A function named twice is an internal error, and the first is kept.
#guard (assemble (.str .base "m") #[(built gName PyBuild.emitReturnNone).1,
  (built gName wrongResult).1] none').2.map (·.message) = #["m.g is emitted twice"]
#guard (assemble (.str .base "m") #[(built gName PyBuild.emitReturnNone).1,
  (built gName wrongResult).1] none').1.raw.funcs.map (·.blocks.size) = #[1]

-- A reference to a function the module lacks is an internal error, and the module is empty.
#guard (assemble (.str .base "m") #[(built fName callsG).1] none').2.map (·.message) =
  #["m references a function it does not define: m.f"]
#guard (assemble (.str .base "m") #[(built fName callsG).1] none').1.raw.funcs.isEmpty

/-- The context of a module made of `fDef`, and the job that emits `f`. -/
private def fCtx : Ctx :=
  let table := PyScope.analyze #[fDef]
  { table, module := "m", moduleName := .str .base "m", scope := 0, cur := table.scopes[0]! }

private def fJob : FuncJob :=
  match fDef with
  | .FunctionDef _ _ args ⟨_, body⟩ .. =>
    { name := (Name.base.str "m").str "f", scope := 1, cur := fCtx.table.scopes[1]!,
      args := some args, body, range := none', stub := none }
  | _ => { name := .base, scope := 1, cur := fCtx.table.scopes[1]!, args := none, body := #[],
           range := none', stub := none }

/-- `f` queued twice: emitted once, and the second job is an internal error. -/
private def queuedTwice :=
  emitQueued fCtx {} (by simp) { pending := #[fJob, fJob] } 0 #[]

#guard queuedTwice.1.map (nameText ·.val.name) = #["m.f"]
#guard queuedTwice.2.diagnostics.map (·.message) = #["m.f is queued twice"]

/-- A job for a scope the table lacks is an internal error, and is skipped. -/
private def noScope :=
  emitQueued fCtx {} (by simp) { pending := #[{ fJob with scope := 99 }] } 0 #[]

#guard noScope.1.isEmpty
#guard noScope.2.diagnostics.map (·.message) = #["m.f has no scope in the table"]

private def noArgs : StrataPython.arguments SourceRange :=
  .mk_arguments none' ⟨none', #[]⟩ ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', #[]⟩ ⟨none', #[]⟩
    ⟨none', none⟩ ⟨none', #[]⟩

private def mkDef (n : String) (body : Array (stmt SourceRange)) : stmt SourceRange :=
  .FunctionDef none' ⟨none', n⟩ noArgs ⟨none', body⟩ ⟨none', #[]⟩ ⟨none', none⟩ ⟨none', none⟩
    ⟨none', #[]⟩

/-- Two `def`s at the same range share one scope (`childScope?` finds a child by its range),
which no parsed program has.  The second is queued twice, so the translation fails visibly:
it is not `g` translated with `f`'s scope. -/
private def sameRange : Result := translate "m" #[
  mkDef "f" #[assign "x" (load "y"), .Return none' ⟨none', some (load "x")⟩],
  mkDef "g" #[.Return none' ⟨none', some (load "x")⟩]]

#guard sameRange.diagnostics.map (·.message) =
  #["m.f.1 is queued twice", "m references a function it does not define: m.<module>"]
#guard sameRange.module.raw.funcs.isEmpty

/-! ## Float literals -/

/-- Every string of up to `n` characters from `alphabet`. -/
private def stringsUpTo (alphabet : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => "" :: (alphabet.flatMap fun c => (stringsUpTo alphabet n).map (c.toString ++ ·))

-- `decodeScientific` reads what Lean's `Syntax.decodeScientificLitVal?` reads: every string
-- of up to 5 characters from these, and the forms CPython's `str` gives a float.
#guard (stringsUpTo ['0', '7', '.', 'e', 'E', '+', '-', '_', 'x'] 5).length = 66430
#guard (stringsUpTo ['0', '7', '.', 'e', 'E', '+', '-', '_', 'x'] 5).all fun s =>
  decodeScientific s == Lean.Syntax.decodeScientificLitVal? s
#guard ["1.5", "3.14", "1e+16", "1.5e-07", "1234567890.0987654321", "inf", "nan"].all fun s =>
  decodeScientific s == Lean.Syntax.decodeScientificLitVal? s

#guard decodeScientific "1.5e-07" = some (15, true, 8)
#guard decodeScientific "1e+16" = some (1, false, 16)
#guard decodeScientific "inf" = none
-- The bits CPython gives `2.5`: `struct.unpack("<Q", struct.pack("<d", 2.5))`.
#guard (parseFloat? "2.5").map Float.toBits = some 0x4004000000000000
-- Literals that need exact rounding.  The bits are CPython's.
-- 22.22177891178025 is very close to the midpoint between two Floats.
#guard (parseFloat? "22.22177891178025").map Float.toBits = some 0x403638C680B509E5
-- A positive exponent.
#guard (parseFloat? "4.313120861556003e+189").map Float.toBits = some 0x674EFA33F63E1FE1
-- A tie, which rounds to the even neighbour.
#guard (parseFloat? "9007199254740993.0").map Float.toBits = some 0x4340000000000000
-- The largest subnormal.
#guard (parseFloat? "2.2250738585072011e-308").map Float.toBits = some 0x000FFFFFFFFFFFFF
-- Just above half the smallest subnormal, so it rounds up to it.
#guard (parseFloat? "2.4703282292062328e-324").map Float.toBits = some 0x1
-- Just below half the smallest subnormal, so it rounds down to zero.
#guard (parseFloat? "2.4703282292062327e-324").map Float.toBits = some 0x0

/-! ## A scope table that lacks a scope or a parent -/

open StrataPython.Dyn.PyScope (Scope Table)

/-- An inlined comprehension, with no parent, where `x` is free. -/
private def orphanScope : Scope where
  kind := .inlinedComprehension
  name := "<listcomp>"
  qualname := ""
  parent := none
  children := #[]
  params := #[]
  symbols := #[{ name := "x", scope := .free, uses := default }]
  range := .none
  privateName := none
  needsClassCell := false
  needsClassDict := false

/-- A table whose only scope is `orphanScope`. -/
private def orphanTable : Table :=
  { scopes := #[orphanScope], imports := #[], diagnostics := #[], ordered := by
      simp [PyScope.Ordered, orphanScope]
    scopes_ne := by decide }

-- A missing start scope, a scope id out of range, and a comprehension without a parent: each
-- is a bug, and gives `.missing`, not `.global`.
#guard enclosingHold orphanTable "x" none matches .missing
#guard enclosingHold orphanTable "x" (some 1) matches .missing
#guard enclosingHold orphanTable "x" (some 0) matches .missing

/-- A comprehension whose inner comprehension adds to the outer one's accumulator: well
formed, but it breaks rule S1 of `CompShape.check`. -/
private def outerAcc : PyBuild.PyM Info Unit := do
  let xs ← PyBuild.emitTotal (.str .base "xs") Py.mkList.ref #[]
  let r ← PyBuild.listComp xs fun out _ =>
    PyBuild.compAppend out (PyBuild.listComp xs fun _ y => PyBuild.compAppend out (pure y))
  PyBuild.emitReturn r

-- It is an internal error, and the function is its stub.
/-- info: internal error: in m.g: py.compAppend adds to an accumulator that is not its comprehension's (S1)
module m.g {
  func @m.g(%a.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%a.0 : py.Value):
      unreachable
  }
} -/
#guard_msgs in
#eval printed (built gName outerAcc)

-- `'lit' % (items)` as CPython 3.12's AST optimizer rewrites it into an f-string, as its bytecode
-- shows (the literals, and each field's conversion and spec), with as many items as the number given.
#guard printfPlan "%s %s" 2 == some (#["", " ", ""], #[('s', ""), ('s', "")])
#guard printfPlan "%s" 1 == some (#["", ""], #[('s', "")])
#guard printfPlan "a%%b%s" 1 == some (#["a%b", ""], #[('s', "")])
#guard printfPlan "%5s" 1 == some (#["", ""], #[('s', ">5")])
#guard printfPlan "%12s" 1 == some (#["", ""], #[('s', ">12")])
#guard printfPlan "%-5s" 1 == some (#["", ""], #[('s', "5")])
#guard printfPlan "%05s" 1 == some (#["", ""], #[('s', ">5")])
#guard printfPlan "%+s" 1 == some (#["", ""], #[('s', "")])
#guard printfPlan "%#r" 1 == some (#["", ""], #[('r', "")])
#guard printfPlan "%.s" 1 == some (#["", ""], #[('s', ".0")])
#guard printfPlan "%.2a" 1 == some (#["", ""], #[('a', ".2")])
#guard printfPlan "%5.3s" 1 == some (#["", ""], #[('s', ">5.3")])
#guard printfPlan "%-+ #0r" 1 == some (#["", ""], #[('r', "")])
#guard printfPlan "%10.10s" 1 == some (#["", ""], #[('s', ">10.10")])
#guard printfPlan "%0s" 1 == some (#["", ""], #[('s', "")])
#guard printfPlan "%s%%" 1 == some (#["", "%"], #[('s', "")])
#guard printfPlan "%%%s" 1 == some (#["%", ""], #[('s', "")])
#guard printfPlan "a%%b%-5s|%05.2r" 2 == some (#["a%b", "|", ""], #[('s', "5"), ('r', ">5.2")])
-- And the formats it keeps as a `%`.
#guard printfPlan "%s" 2 == none
#guard printfPlan "%s %s" 1 == none
#guard printfPlan "%" 1 == none
#guard printfPlan "%123s" 1 == none
#guard printfPlan "%.123s" 1 == none
#guard printfPlan "%d" 1 == none
#guard printfPlan "%(a)s" 1 == none
#guard printfPlan "%*s" 1 == none
#guard printfPlan "%s%" 1 == none
#guard printfPlan "%." 1 == none
#guard printfPlan "%1." 1 == none

/-! ### A program module named `pyhard` (§6.11)

The translator rejects it, whatever it contains, as a defensive check: if PyHard's `pyhard`
weren't loaded first, CPython could import it in its place. A main script, translated as
`__main__`, is rejected by its file name. -/

/-- The diagnostics' messages of translating `x = 1` as the module `name`. -/
private def namedMessages (name : String) : Array String :=
  (translate name #[assign "x" (int 1)]).diagnostics.map (·.message)

#guard namedMessages "pyhard" == #["a program module named pyhard is not supported"]
#guard namedMessages "pyhard.sub" == #["a program module named pyhard is not supported"]
#guard namedMessages "pkg.pyhard" == #["a program module named pyhard is not supported"]
#guard namedMessages "pyhardly" == #[]
#guard namedMessages "m" == #[]
#guard StrataPython.Dyn.PyMarkers.mainFileProblem? "pyhard.py" == some
  "a main script named pyhard.py is not supported: without PyHard's pyhard loaded first, CPython would import the script in its place"
#guard (StrataPython.Dyn.PyMarkers.mainFileProblem? "dir/pyhard.py").isSome
#guard (StrataPython.Dyn.PyMarkers.mainFileProblem? "pyhard.py.ion").isSome
#guard (StrataPython.Dyn.PyMarkers.mainFileProblem? "main.py").isNone
#guard (StrataPython.Dyn.PyMarkers.mainFileProblem? "pyhardly.py").isNone

end StrataPython.Dyn.PyTranslateTest
