/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Scope
meta import StrataPython.Dyn.Scope

set_option autoImplicit false

/-!
# The scope pass on hand-built ASTs

Programs written as ASTs, without Python.  `StrataPythonTestExtra/PyScopeTest.lean` runs
the pass on parsed `.py` files and compares it with CPython's `symtable`.
-/

namespace StrataPython.Dyn.PyScopeTest

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments comprehension)
open StrataPython.Dyn.PyScope

private meta def ann {α : Type} (a : α) : Ann α SourceRange := ⟨.none, a⟩

private meta def load (x : String) : expr SourceRange := .Name .none (ann x) (.Load .none)

private meta def store (x : String) : expr SourceRange := .Name .none (ann x) (.Store .none)

private meta def noArgs : arguments SourceRange :=
  .mk_arguments .none (ann #[]) (ann #[]) (ann none) (ann #[]) (ann #[]) (ann none) (ann #[])

/-- `def name(): body`. -/
private meta def defn (name : String) (body : Array (stmt SourceRange)) : stmt SourceRange :=
  .FunctionDef .none (ann name) noArgs (ann body) (ann #[]) (ann none) (ann none) (ann #[])

/-- `x = e`. -/
private meta def assign (x : String) (e : expr SourceRange) : stmt SourceRange :=
  .Assign .none (ann #[store x]) e (ann none)

/-- `return e`. -/
private meta def ret (e : expr SourceRange) : stmt SourceRange := .Return .none (ann (some e))

/-- `for target in iter`, as a comprehension clause. -/
private meta def clause (target : String) (iter : expr SourceRange) :
    comprehension SourceRange :=
  .mk_comprehension .none (store target) iter (ann #[]) (.IntPos .none (ann 0))

/-- `[elt for target in iter]`. -/
private meta def listComp (elt : expr SourceRange) (target : String)
    (iter : expr SourceRange) : expr SourceRange :=
  .ListComp .none elt (ann #[clause target iter])

/-- `(elt for target in iter)`. -/
private meta def genExp (elt : expr SourceRange) (target : String)
    (iter : expr SourceRange) : expr SourceRange :=
  .GeneratorExp .none elt (ann #[clause target iter])

/-- `lambda: body`. -/
private meta def lam (body : expr SourceRange) : expr SourceRange := .Lambda .none noArgs body

private meta def run (stmts : Array (stmt SourceRange)) : IO Unit :=
  IO.print (analyze stmts).format

-- A closure: `x` is a cell of `f` and free in `g`; `y` is global implicit.
/--
info: module
  f: local (assigned)
  function f
    x: cell (assigned)
    y: global implicit (referenced)
    g: local (assigned, referenced)
    function f.<locals>.g
      x: free (referenced)
-/
#guard_msgs in
#eval run #[defn "f" #[assign "x" (load "y"), defn "g" #[ret (load "x")], ret (load "g")]]

-- `nonlocal x` with no enclosing binding is a compile-time error.
/--
info: module
  f: local (assigned)
  function f
    x: free (assigned, referenced, nonlocal)
diagnostics:
  syntax error at ?: no binding for nonlocal 'x' found
-/
#guard_msgs in
#eval run #[defn "f" #[.Nonlocal .none (ann #[ann "x"]), assign "x" (load "x")]]

-- `global x` makes the write go to the module, which records the declaration.
/--
info: module
  f: local (assigned)
  x: global explicit (declared_global)
  function f
    x: global explicit (assigned, declared_global)
    f: global implicit (referenced)
-/
#guard_msgs in
#eval run #[defn "f" #[.Global .none (ann #[ann "x"]), assign "x" (load "f")]]

-- `import a.b.c` binds `a`; `from a.b import x as y` binds `y` to `a.b.x`.
/--
info: module
  import a: module a (loads a.b.c)
  import y: member x of a.b
  a: local (imported)
  y: local (imported)
-/
#guard_msgs in
#eval run #[.Import .none (ann #[.mk_alias .none (ann "a.b.c") (ann none)]),
            .ImportFrom .none (ann (some (ann "a.b")))
              (ann #[.mk_alias .none (ann "x") (ann (some (ann "y")))]) (ann none)]

-- A list comprehension is inlined: its iteration variable `x` is listed in `f`, apart from
-- `f`'s own `x`; its read of `k` leaves `k` a local, with `f`'s flags.  The generator
-- expression is a scope of its own, and its read of `j` makes `j` a cell.
/--
info: module
  f: local (assigned)
  function f
    x: local (assigned, referenced)
    xs: global implicit (referenced)
    k: local (assigned)
    j: cell (assigned)
    a: local (assigned)
    b: local (assigned)
    inlined comprehension f.<locals>.<listcomp>
      params: .0
      .0: local (parameter)
      x: local (assigned, comp_iter)
      k: free (referenced)
    generator expression f.<locals>.<genexpr>
      params: .0
      .0: local (parameter)
      x: local (assigned, comp_iter)
      j: free (referenced)
-/
#guard_msgs in
#eval run #[defn "f" #[assign "x" (load "xs"), assign "k" (load "x"), assign "j" (load "x"),
  assign "a" (listComp (load "k") "x" (load "xs")),
  assign "b" (genExp (load "j") "x" (load "xs"))]]

-- A lambda capturing the iteration variable makes it a cell of the comprehension, and of
-- `f`, flagged `comp_cell`.
/--
info: module
  f: local (assigned)
  function f
    xs: global implicit (referenced)
    x: cell (assigned, comp_iter, comp_cell)
    inlined comprehension f.<locals>.<listcomp>
      params: .0
      .0: local (parameter)
      x: cell (assigned, comp_iter)
      lambda f.<locals>.<lambda>
        x: free (referenced)
-/
#guard_msgs in
#eval run #[defn "f" #[ret (listComp (lam (load "x")) "x" (load "xs"))]]

-- `regionLocals` lists an inlined comprehension's iteration variables.
#guard
  let t := analyze #[assign "a" (listComp (load "y") "x" (load "xs"))]
  t.scopes.map (·.regionLocals) == #[#[], #["x"]]

-- Mangling applies to `__x` inside a class, except dunder names.
#guard mangle (some "_C") "__x" == "_C__x"
#guard mangle (some "C") "__init__" == "__init__"
#guard mangle (some "__") "__x" == "__x"
#guard mangle none "__x" == "__x"

/-- The source range from byte `a` to byte `b`. -/
private meta def span (a b : Nat) : SourceRange := { start := ⟨a⟩, stop := ⟨b⟩ }

/-- The name `x`, deleted, at `r`. -/
private meta def delName (r : SourceRange) (x : String) : expr SourceRange :=
  .Name r (ann x) (.Del .none)

/-- `o.x`, stored, at `r`. -/
private meta def attrStore (r : SourceRange) (o x : String) : expr SourceRange :=
  .Attribute r (load o) (ann x) (.Store .none)

-- `debugBindings` finds the bindings of `__debug__` that CPython 3.12's compiler refuses, but not
-- `del x.__debug__` or `import a.__debug__`, which it accepts. The corpus programs
-- `e29_debug_binding` and `p55_debug_binding_accepted`, and the admission test
-- `r20_syntax_errors`, cover the other forms through the parser.
#guard (debugBindings #[.Delete .none
  (ann #[.Attribute .none (load "x") (ann "__debug__") (.Del .none)])]).isEmpty
#guard (debugBindings #[.Import .none (ann #[.mk_alias .none (ann "a.__debug__") (ann none)])]).isEmpty
-- Each binding is reported at its own node: the alias, the attribute, the name.
#guard debugBindings #[.Import (span 0 20)
  (ann #[.mk_alias (span 7 18) (ann "__debug__.x") (ann none)])] == #[(span 7 18, false)]
#guard debugBindings #[.Assign (span 0 20) (ann #[attrStore (span 0 11) "x" "__debug__"])
  (load "v") (ann none)] == #[(span 0 11, false)]
-- CPython 3.12 compiles `x.__debug__ += v`: it doesn't check an augmented assignment's attribute
-- target. `__debug__ += v` is refused.
#guard (debugBindings #[.AugAssign .none (attrStore .none "x" "__debug__") (.Add .none)
  (load "v")]).isEmpty
#guard debugBindings #[.AugAssign (span 0 14) (.Name (span 0 9) (ann "__debug__") (.Store .none))
  (.Add .none) (load "v")] == #[(span 0 9, false)]
-- With no positions, the augmented target in `y.__debug__ += v` doesn't hide the store in
-- `x.__debug__ = v` after it.
#guard debugBindings #[.AugAssign .none (attrStore .none "y" "__debug__") (.Add .none) (load "v"),
  .Assign .none (ann #[attrStore .none "x" "__debug__"]) (load "v") (ann none)] ==
  #[(.none, false)]
-- A deletion, also in a tuple: `del a, (b, __debug__)`.
#guard debugBindings #[.Delete (span 0 22) (ann #[delName (span 4 5) "a",
  .Tuple (span 7 22) (ann #[delName (span 8 9) "b", delName (span 11 20) "__debug__"]) (.Del .none)])] ==
  #[(span 11 20, true)]

/-- `__debug__: f(__debug__=v)`. -/
private meta def debugTargetAndKw : stmt SourceRange :=
  .AnnAssign (span 0 27) (.Name (span 0 9) (ann "__debug__") (.Store .none))
    (.Call (span 11 27) (load "f") (ann #[])
      (ann #[.mk_keyword (span 13 26) (ann (some (ann "__debug__"))) (load "v")]))
    (ann none) (.IntPos .none (ann 1))

-- In a function body, nothing inside an annotated assignment's annotation binds, since the compiler
-- doesn't compile it, but the target still does. In a module, both bind.
#guard debugBindings #[defn "f" #[debugTargetAndKw]] == #[(span 0 9, false)]
#guard debugBindings #[debugTargetAndKw] == #[(span 0 9, false), (span 13 26, false)]

/-- `__debug__ = v`, with the name at `k` to `k + 9`. -/
private meta def debugStoreAt (k : Nat) : stmt SourceRange :=
  .Assign .none (ann #[.Name (span k (k + 9)) (ann "__debug__") (.Store .none)]) (load "v")
    (ann none)

/-- `x: dict(__debug__=v)`, with the keyword at `k` to `k + 11`. -/
private meta def debugKwAnnAt (k : Nat) : stmt SourceRange :=
  .AnnAssign .none (store "x")
    (.Call .none (load "dict") (ann #[])
      (ann #[.mk_keyword (span k (k + 11)) (ann (some (ann "__debug__"))) (load "v")]))
    (ann none) (.IntPos .none (ann 1))

/-- Each statement list of a compound statement, each holding `s (100 * k)` for its own `k`, from 0
to 18 in order: the body and `else` of `for`, `async for`, `while` and `if`, the body of `with` and
`async with`, a `match` case, and the body, handler, `else` and `finally` of `try` and of
`try`/`except*`. -/
private meta def inEveryList (s : Nat → stmt SourceRange) : Array (stmt SourceRange) :=
  let b (k : Nat) : Ann (Array (stmt SourceRange)) SourceRange := ann #[s (100 * k)]
  let h (k : Nat) := ann #[excepthandler.ExceptHandler .none (ann none) (ann none) (b k)]
  let w := ann #[withitem.mk_withitem .none (load "v") (ann none)]
  #[.For .none (store "i") (load "v") (b 0) (b 1) (ann none),
    .AsyncFor .none (store "i") (load "v") (b 2) (b 3) (ann none),
    .While .none (load "v") (b 4) (b 5),
    .If .none (load "v") (b 6) (b 7),
    .With .none w (b 8) (ann none),
    .AsyncWith .none w (b 9) (ann none),
    .Match .none (load "v")
      (ann #[.mk_match_case .none (.MatchAs .none (ann none) (ann none)) (ann none) (b 10)]),
    .Try .none (b 11) (h 12) (b 13) (b 14),
    .TryStar .none (b 15) (h 16) (b 17) (b 18)]

/-- `async def f(): body`. -/
private meta def asyncDefn (name : String) (body : Array (stmt SourceRange)) : stmt SourceRange :=
  .AsyncFunctionDef .none (ann name) noArgs (ann body) (ann #[]) (ann none) (ann none) (ann #[])

-- Each statement list is walked: a binding in each is reported at its own place, also in a
-- function. An annotation in each is compiled in a module, but not in a function or an async one.
#guard (debugBindings (inEveryList debugStoreAt)).map (·.1) ==
  (Array.range 19).map fun k => span (100 * k) (100 * k + 9)
#guard (debugBindings #[defn "f" (inEveryList debugStoreAt)]).map (·.1) ==
  (Array.range 19).map fun k => span (100 * k) (100 * k + 9)
#guard (debugBindings (inEveryList debugKwAnnAt)).map (·.1) ==
  (Array.range 19).map fun k => span (100 * k) (100 * k + 11)
#guard (debugBindings #[defn "f" (inEveryList debugKwAnnAt)]).isEmpty
#guard (debugBindings #[asyncDefn "f" (inEveryList debugKwAnnAt)]).isEmpty
-- Without annotations, `compiledNodes` walks as many nodes as `AstWalk.nodes`, in a module, a
-- function and a class.
#guard [inEveryList debugStoreAt, #[defn "f" (inEveryList debugStoreAt)],
    #[.ClassDef .none (ann "C") (ann #[]) (ann #[]) (ann (inEveryList debugStoreAt)) (ann #[])
      (ann #[])]].all fun xs => (compiledNodes false xs).size == (StrataPython.AstWalk.nodes xs).size

-- `analyze` reports each as CPython's compiler does, among the compiler's other errors by its start:
-- `__debug__ = v; break` and `break; del __debug__`.
#guard (analyze #[.Assign (span 0 13) (ann #[.Name (span 0 9) (ann "__debug__") (.Store .none)])
    (load "v") (ann none), .Break (span 14 19)]).syntaxErrors.map (fun d => (d.message, d.range)) ==
  #[("cannot assign to __debug__", span 0 9), ("'break' outside loop", span 14 19)]
#guard (analyze #[.Break (span 0 5), .Delete (span 6 19) (ann #[delName (span 10 19) "__debug__"])]
    ).syntaxErrors.map (fun d => (d.message, d.range)) ==
  #[("'break' outside loop", span 0 5), ("cannot delete __debug__", span 10 19)]

/-- `y: (lambda __debug__: x)`, whose annotation is at 4 to 23. -/
private meta def debugLambdaAnn : stmt SourceRange :=
  .AnnAssign (span 0 24) (.Name (span 0 1) (ann "y") (.Store .none))
    (.Lambda (span 4 23) (.mk_arguments .none (ann #[])
        (ann #[.mk_arg (span 11 20) (ann "__debug__") (ann none) (ann none)])
        (ann none) (ann #[]) (ann #[]) (ann none) (ann #[]))
      (load "x"))
    (ann none) (.IntPos .none (ann 1))

-- The compiler refuses a lambda's parameter `__debug__` in an annotated assignment's annotation at
-- module level, but not in a function body, where it doesn't compile the annotation.
#guard (analyze #[debugLambdaAnn]).syntaxErrors.map (·.message) == #["cannot assign to __debug__"]
#guard (analyze #[defn "f" #[debugLambdaAnn]]).syntaxErrors.map (·.message) == #[]

/-- `y: dict(__debug__=v, k=v, k=v)`, whose annotation is at 3 to 30. -/
private meta def debugKwAnn : stmt SourceRange :=
  .AnnAssign (span 0 30) (.Name (span 0 1) (ann "y") (.Store .none))
    (.Call (span 3 30) (load "dict") (ann #[])
      (ann #[.mk_keyword (span 8 19) (ann (some (ann "__debug__"))) (load "v"),
        .mk_keyword (span 21 24) (ann (some (ann "k"))) (load "v"),
        .mk_keyword (span 26 29) (ann (some (ann "k"))) (load "v")]))
    (ann none) (.IntPos .none (ann 1))

/-- `def g(a: dict(__debug__=v)) -> dict(__debug__=v, k=v, k=v): return a`, after a blank line,
whose annotations are at 41 to 58 and at 63 to 90. -/
private meta def debugKwDef : stmt SourceRange :=
  .FunctionDef (span 32 100) (ann "g")
    (.mk_arguments .none (ann #[])
      (ann #[.mk_arg (span 38 58) (ann "a") (ann (some (.Call (span 41 58) (load "dict") (ann #[])
        (ann #[.mk_keyword (span 46 57) (ann (some (ann "__debug__"))) (load "v")])))) (ann none)])
      (ann none) (ann #[]) (ann #[]) (ann none) (ann #[]))
    (ann #[ret (load "a")]) (ann #[])
    (ann (some (.Call (span 63 90) (load "dict") (ann #[])
      (ann #[.mk_keyword (span 68 79) (ann (some (ann "__debug__"))) (load "v"),
        .mk_keyword (span 81 84) (ann (some (ann "k"))) (load "v"),
        .mk_keyword (span 86 89) (ann (some (ann "k"))) (load "v")]))))
    (ann none) (ann #[])

/-- `from __future__ import annotations`. -/
private meta def futureAnnotations : stmt SourceRange :=
  .ImportFrom .none (ann (some (ann "__future__")))
    (ann #[.mk_alias .none (ann "annotations") (ann none)]) (ann none)

-- The compiler refuses these keywords in a module's annotations and in a function's parameter and
-- return annotations, but compiles no annotation under `from __future__ import annotations`.
#guard (analyze #[debugKwAnn, debugKwDef]).syntaxErrors.map (fun d => (d.message, d.range)) ==
  #[("cannot assign to __debug__", span 8 19), ("keyword argument repeated: k", span 26 29),
    ("cannot assign to __debug__", span 46 57), ("cannot assign to __debug__", span 68 79),
    ("keyword argument repeated: k", span 86 89)]
#guard (analyze #[futureAnnotations, debugKwAnn, debugKwDef, defn "f" #[debugLambdaAnn]]
  ).syntaxErrors.map (·.message) == #[]

/-- `"""doc"""`, a docstring. -/
private meta def docstring : stmt SourceRange :=
  .Expr .none (.Constant .none (.ConString .none (ann "doc")) (ann none))

/-- `from __future__ import division`. -/
private meta def futureDivision : stmt SourceRange :=
  .ImportFrom .none (ann (some (ann "__future__")))
    (ann #[.mk_alias .none (ann "division") (ann none)]) (ann none)

-- As in CPython 3.12, only `from __future__ import annotations` in the `from __future__` imports
-- that open the module, after an optional docstring, leaves the annotations uncompiled. A later
-- one, which CPython refuses, changes nothing: the keywords in the module's, the class's, the
-- parameter's and the return annotations are still refused.
#guard (analyze #[docstring, futureDivision, futureAnnotations, debugKwAnn, debugKwDef]
  ).syntaxErrors.map (·.message) == #[]
#guard (analyze #[debugKwAnn, debugKwDef, .Raise .none (ann none) (ann none), futureAnnotations]
  ).syntaxErrors.map (fun d => (d.message, d.range)) ==
  #[("cannot assign to __debug__", span 8 19), ("keyword argument repeated: k", span 26 29),
    ("cannot assign to __debug__", span 46 57), ("cannot assign to __debug__", span 68 79),
    ("keyword argument repeated: k", span 86 89)]
#guard (analyze #[.ClassDef .none (ann "C") (ann #[]) (ann #[]) (ann #[debugKwAnn]) (ann #[])
    (ann #[]), futureAnnotations]).syntaxErrors.map (·.message) ==
  #["cannot assign to __debug__", "keyword argument repeated: k"]
#guard (analyze #[docstring, docstring, futureAnnotations, debugKwAnn]).syntaxErrors.map
    (·.message) == #["cannot assign to __debug__", "keyword argument repeated: k"]
-- A known difference from CPython: it refuses `x = v` then `from __future__ import division`
-- ("from __future__ imports must occur at the beginning of the file"), but the scope pass reports
-- nothing.
#guard (analyze #[assign "x" (load "v"), futureDivision]).syntaxErrors.isEmpty

/-- `dict(__debug__=v)`, with the keyword at `k` to `k + 11`. -/
private meta def debugKwCallAt (k : Nat) : expr SourceRange :=
  .Call .none (load "dict") (ann #[])
    (ann #[.mk_keyword (span k (k + 11)) (ann (some (ann "__debug__"))) (load "v")])

/-- `def g(a: A = D, *, b=K) -> R: pass`, where `A`, `K`, `D` and `R` are `debugKwCallAt` 0, 100, 200
and 300. -/
private meta def debugKwDefaults : stmt SourceRange :=
  .FunctionDef .none (ann "g")
    (.mk_arguments .none (ann #[])
      (ann #[.mk_arg .none (ann "a") (ann (some (debugKwCallAt 0))) (ann none)]) (ann none)
      (ann #[.mk_arg .none (ann "b") (ann none) (ann none)])
      (ann #[.some_expr .none (debugKwCallAt 100)]) (ann none) (ann #[debugKwCallAt 200]))
    (ann #[.Pass .none]) (ann #[]) (ann (some (debugKwCallAt 300))) (ann none) (ann #[])

-- The compiler compiles a parameter's defaults, also under `from __future__ import annotations`,
-- where it compiles no annotation.
#guard (debugBindings #[debugKwDefaults]).map (·.1) ==
  #[span 0 11, span 100 111, span 200 211, span 300 311]
#guard (debugBindings #[futureAnnotations, debugKwDefaults]).map (·.1) ==
  #[span 100 111, span 200 211]

/-- `@D` `def g(): pass`; `@E` `class C(B, metaclass=M): pass`; a `match` with `case _ if G: pass`;
and a `try` with `except T: pass`, where `D`, `E`, `B`, `M`, `G` and `T` are `debugKwCallAt` 0,
100, 200, 300, 400 and 500. -/
private meta def debugKwDecorated : Array (stmt SourceRange) :=
  #[.FunctionDef .none (ann "g") noArgs (ann #[.Pass .none]) (ann #[debugKwCallAt 0]) (ann none)
      (ann none) (ann #[]),
    .ClassDef .none (ann "C") (ann #[debugKwCallAt 200])
      (ann #[.mk_keyword .none (ann (some (ann "metaclass"))) (debugKwCallAt 300)])
      (ann #[.Pass .none]) (ann #[debugKwCallAt 100]) (ann #[]),
    .Match .none (load "v") (ann #[.mk_match_case .none (.MatchAs .none (ann none) (ann none))
      (ann (some (debugKwCallAt 400))) (ann #[.Pass .none])]),
    .Try .none (ann #[.Pass .none])
      (ann #[.ExceptHandler .none (ann (some (debugKwCallAt 500))) (ann none) (ann #[.Pass .none])])
      (ann #[]) (ann #[])]

-- The compiler compiles decorators, bases, class keywords, a case's guard and an `except` clause's
-- type, in a module and in a function, also under `from __future__ import annotations`.
#guard [debugKwDecorated, #[defn "f" debugKwDecorated], #[futureAnnotations] ++ debugKwDecorated
    ].all fun xs => (debugBindings xs).map (·.1) ==
  #[span 0 11, span 100 111, span 200 211, span 300 311, span 400 411, span 500 511]

/-- `"""doc"""`, a docstring that the exporter writes as its exact code points. -/
private meta def docstringCp : stmt SourceRange :=
  .Expr .none (.Constant .none (.ConStringCp .none (ann ⟨.cp, #[100, 111, 99]⟩)) (ann none))

-- Such a docstring may open the module before `from __future__ import annotations` too, but a
-- second docstring ends that opening, so the import after it changes nothing.
#guard (analyze #[docstringCp, futureAnnotations, debugKwAnn]).syntaxErrors.isEmpty
#guard (analyze #[docstringCp, docstringCp, futureAnnotations, debugKwAnn]).syntaxErrors.map
    (·.message) == #["cannot assign to __debug__", "keyword argument repeated: k"]

/-- `x: dict(__debug__=v)`, whose call has no range, as from an exporter that gives that node no
location, while its keyword is at 9 to 20. -/
private meta def debugKwNoCallRange : stmt SourceRange :=
  .AnnAssign (span 0 21) (.Name (span 0 1) (ann "x") (.Store .none))
    (.Call .none (load "dict") (ann #[])
      (ann #[.mk_keyword (span 9 20) (ann (some (ann "__debug__"))) (load "v")]))
    (ann none) (.IntPos .none (ann 1))

-- Which annotation the compiler compiles doesn't depend on the ranges: the keyword is refused in an
-- annotation at module level, but not in a function body, although the call has no range.
#guard (analyze #[debugKwNoCallRange]).syntaxErrors.map (fun d => (d.message, d.range)) ==
  #[("cannot assign to __debug__", span 9 20)]
#guard (analyze #[defn "f" #[debugKwNoCallRange]]).syntaxErrors.map (·.message) == #[]

/-- `x: f() = (__debug__ := v)`, with the annotation at 3 to 30, and the value at 5 to 20, inside the
annotation's range. -/
private meta def debugWalrusInAnnRange : stmt SourceRange :=
  .AnnAssign (span 0 30) (.Name (span 0 1) (ann "x") (.Store .none))
    (.Call (span 3 30) (.Name (span 3 4) (ann "f") (.Load .none)) (ann #[]) (ann #[]))
    (ann (some (.NamedExpr (span 5 20) (.Name (span 5 14) (ann "__debug__") (.Store .none))
      (load "v"))))
    (.IntPos .none (ann 1))

-- The value of an annotated assignment in a function is compiled, even where its range lies inside
-- the annotation's.
#guard (analyze #[defn "f" #[debugWalrusInAnnRange]]).syntaxErrors.map
    (fun d => (d.message, d.range)) ==
  #[("cannot assign to __debug__", span 5 14)]

/-- `__debug__: dict(__debug__=v)`, with no ranges at all. -/
private meta def debugAnnNoRanges : stmt SourceRange :=
  .AnnAssign .none (store "__debug__")
    (.Call .none (load "dict") (ann #[])
      (ann #[.mk_keyword .none (ann (some (ann "__debug__"))) (load "v")]))
    (ann none) (.IntPos .none (ann 1))

-- With no ranges, the target is refused everywhere, and the keyword only at module level.
#guard (analyze #[debugAnnNoRanges]).syntaxErrors.map (·.message) ==
  #["cannot assign to __debug__", "cannot assign to __debug__"]
#guard (analyze #[defn "f" #[debugAnnNoRanges]]).syntaxErrors.map (·.message) ==
  #["cannot assign to __debug__"]
-- The compiler compiles an annotated assignment's annotation in a class body inside a function, but
-- not in a method's body.
#guard (analyze #[defn "f" #[.ClassDef .none (ann "C") (ann #[]) (ann #[])
    (ann #[debugKwAnn]) (ann #[]) (ann #[])]]).syntaxErrors.map (·.message) ==
  #["cannot assign to __debug__", "keyword argument repeated: k"]
#guard (analyze #[.ClassDef .none (ann "C") (ann #[]) (ann #[]) (ann #[defn "f" #[debugKwAnn]])
    (ann #[]) (ann #[])]).syntaxErrors.map (·.message) == #[]

-- A known difference from CPython: it makes no code object for a lambda in an annotation that its
-- compiler doesn't compile, so its line is `qualnames: f`, but `symtableFormat` lists the lambda.
#guard ((analyze #[defn "f" #[debugLambdaAnn]]).symtableFormat.splitOn "\n").contains
  "qualnames: f, f.<locals>.<lambda>"


/-- The integer literal `n`. -/
private meta def int (n : Nat) : expr SourceRange :=
  .Constant .none (.ConPos .none (ann n)) (ann none)

/-- `x: ann = 0`, an annotated assignment of a simple name. -/
private meta def annAssign (x : String) (a : expr SourceRange) : stmt SourceRange :=
  .AnnAssign .none (store x) a (ann (some (int 0))) (.IntPos .none (ann 1))

/-- Each scope of `stmts` by its `__qualname__`, and whether it is a coroutine. -/
private meta def coroutines (stmts : Array (stmt SourceRange)) : List (String × Bool) :=
  (analyze stmts).scopes.toList.map fun sc => (sc.qualname, sc.coroutine.isSome)

-- An `await` in an annotation of a function body makes the function a coroutine, as in CPython
-- 3.12, when it runs in the function's frame: in the first iterable of a generator expression,
-- `def f(): x: (z for z in await y) = 0`, but not elsewhere in it,
-- `def f(): x: (await z for z in y) = 0`, and in a lambda's default,
-- `def f(): x: (lambda a=await y: a) = 0`.
#guard coroutines #[defn "f" #[annAssign "x" (genExp (load "z") "z" (.Await .none (load "y")))]] ==
  [("", false), ("f", true), ("f.<locals>.<genexpr>", false)]
#guard coroutines #[defn "f" #[annAssign "x" (genExp (.Await .none (load "z")) "z" (load "y"))]] ==
  [("", false), ("f", false), ("f.<locals>.<genexpr>", false)]
#guard coroutines #[defn "f" #[annAssign "x" (.Lambda .none
    (.mk_arguments .none (ann #[]) (ann #[.mk_arg .none (ann "a") (ann none) (ann none)]) (ann none)
      (ann #[]) (ann #[]) (ann none) (ann #[.Await .none (load "y")]))
    (load "a"))]] ==
  [("", false), ("f", true), ("f.<locals>.<lambda>", false)]

-- CPython never compiles the annotation of a function body, so a compiler-only error in it is no
-- error there, and the scope pass reports none either: a repeated keyword,
-- `def f(): x: g(k=1, k=2) = 0`, ...
/--
info: module
  f: local (assigned)
  function f
    x: local (assigned, annotated)
    g: global implicit (referenced)
-/
#guard_msgs in
#eval run #[defn "f" #[annAssign "x" (.Call .none (load "g") (ann #[])
  (ann #[.mk_keyword .none (ann (some (ann "k"))) (int 1),
         .mk_keyword .none (ann (some (ann "k"))) (int 2)]))]]

-- ... and two starred targets in a comprehension, `def f(): x: [a for (*a, *b) in c] = 0`.
/--
info: module
  f: local (assigned)
  function f
    x: local (assigned, annotated)
    c: global implicit (referenced)
    a: local (assigned, referenced, comp_iter)
    b: local (assigned, comp_iter)
    inlined comprehension f.<locals>.<listcomp>
      params: .0
      .0: local (parameter)
      a: local (assigned, referenced, comp_iter)
      b: local (assigned, comp_iter)
-/
#guard_msgs in
#eval run #[defn "f" #[annAssign "x" (.ListComp .none (load "a") (ann #[
  .mk_comprehension .none
    (.Tuple .none (ann #[.Starred .none (store "a") (.Store .none),
                         .Starred .none (store "b") (.Store .none)]) (.Store .none))
    (load "c") (ann #[]) (.IntPos .none (ann 0))]))]]

-- Known differences from CPython 3.12, pinned: CPython compiles the dead code after a `return`,
-- so an `await`, an `async for`, an `async with` or an async comprehension there is a syntax
-- error ("... outside async function"), but the scope pass reports nothing. First
-- `def h(): return 1; await z()`:
/--
info: module
  h: local (assigned)
  function h
    z: global implicit (referenced)
-/
#guard_msgs in
#eval run #[defn "h" #[ret (int 1), .Expr .none (.Await .none (.Call .none (load "z") (ann #[]) (ann #[])))]]


-- `def g(): return 1; async for y in z: pass`:
/--
info: module
  g: local (assigned)
  function g
    y: local (assigned)
    z: global implicit (referenced)
-/
#guard_msgs in
#eval run #[defn "g" #[ret (int 1),
  .AsyncFor .none (store "y") (load "z") (ann #[.Pass .none]) (ann #[]) (ann none)]]

-- `def k(): return 1; async with z: pass`:
/--
info: module
  k: local (assigned)
  function k
    z: global implicit (referenced)
-/
#guard_msgs in
#eval run #[defn "k" #[ret (int 1),
  .AsyncWith .none (ann #[.mk_withitem .none (load "z") (ann none)]) (ann #[.Pass .none]) (ann none)]]

-- `def m(): return 1; return [y async for y in z]`:
/--
info: module
  m: local (assigned)
  function m
    z: global implicit (referenced)
    y: local (assigned, referenced, comp_iter)
    inlined comprehension m.<locals>.<listcomp>
      params: .0
      .0: local (parameter)
      y: local (assigned, referenced, comp_iter)
-/
#guard_msgs in
#eval run #[defn "m" #[ret (int 1), ret (.ListComp .none (load "y")
  (ann #[.mk_comprehension .none (store "y") (load "z") (ann #[]) (.IntPos .none (ann 1))]))]]

end StrataPython.Dyn.PyScopeTest
