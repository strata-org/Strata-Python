<!-- This file is "PyHard input restrictions, v2" of 2026-10-29, with "Mantle" renamed "Dyn"
and its internal links and references left out.
Its "Implemented today" and "Status" columns describe PyLate's POMAD v2 work, not the
admission pass. The admission pass's own status for each restriction is the generated section
"Admission pass" at the end. -->

# PyHard input restrictions, v2

**2026-10-29. Status: draft for review.** This catalog supersedes an earlier restrictions review and applies the review comments made on it. Each restriction has a category ID; the **old #** column links it to that review.

Baseline: POMAD v2, with the homogeneous cell model assumed implemented. Annotation rules R1 to R7, which ANNO-1 names, and the evidence behind them are not part of this catalog.

## 1. Reading the tables

Each restriction row has an ID, its old number, and seven fields.

- **Restriction**: the condition the input program must satisfy, in plain words.
- **If allowed**: what goes wrong if PyHard admits the construct.
- **Why**: the kind of obstacle.

  - **runtime code generation**: In Python every function and class object is effectively created at runtime (a `class` statement runs its body and calls `__build_class__`), but for an admitted program we want the instructions and members of those objects to be explicitly readable in the program's source text. This tag marks constructs that instead compute them from runtime data: a dynamically computed string that gets passed to `exec` or `compile`, a namespace dict passed to three-argument `type()`, a metaclass that rewrites the namespace, or a `__code__` object assigned at runtime. Analyzing such a program would me evaluating and representing, inside the analysis, code or class definitions that exists only at runtime in the original python program and are not visible in the source text passed to the verification engine, which we cannot do for now.
  - **unbounded dispatch**: this tag is for constructs such that the defunctionalization cannot be performed because the callables, classes, or attribute names that a callsite can reach are not a finite set known before execution and present in program text, so no finite dispatch table exists. We cannot 100% protect against this.
  - **no abstract interpretation model**: this tag is for constructs for which the abstract interpreter has no usefully precise or no sound abstract value and transition model. 
  - **no well-defined semantics**: this tag is for constructs where the semantics depends on memory addresses returned by `id(...)`, undocumented value interning behavior, hash order, the Python version, or any other another undocumented CPython choice (this is similar to implementation-defined or undefined behavior). 
  - **breaks collection modeling assumptions**: since we want to offer tractable verification, we impose restrictions on programs that ensure that collections and comprehensions (list, set and dict) can be efficiently modeled all the way down to SMT. For instance, we assume that equality and hash agree, or that a comprehension iteratee expression has no side effects on the source collection it is ranging over. So we use this tag for python construct that break these restrictions in a way that would prevent us from using these efficient collection encodings, and would force us to use more general but much less tractable encodings.
- **Checked on**: the level where the information that decides the check exists, in the target pipeline (the Python→Dyn translator on the AST, then Pylate on the Dyn CFG).

  - **Python AST**: the syntax tree, with CPython's scope resolution.
  - **Dyn CFG**: the translator's output.
  - **AbsInt result**: the result of abstract interpretation (value sets, receiver types, write footprints, aliasing, float flags).
  - **Verifier obligation**: the condition is not decided at admission; it is a proof obligation, and the run fails if it is not proved.
- **Implemented today**: the component that enforces the restriction in the current code, with its rule name: Pylate's AST checker (violation names from `Pylate/Syntax/Check.lean` and `Pylate/Syntax/ClassTable.lean`), the Dyn translator, or none. This doc states the target; Pylate is being moved from the Python AST to the Dyn CFG, so this column records where each check lives during the transition.
- **Status**, for what is implemented today (Pylate on the POMAD v2 branch, `c7df72e`):

  - **DONE**: enforced as stated.
  - **DONE-STRICT**: a stricter condition is enforced; the stated relaxation is not implemented.
  - **TODO**: not enforced, or only partly.
- **Notes**: the remaining gaps, and differences in the Dyn translator or on mainline.

Rule names are Pylate violation names, checked on the POMAD branch at `c7df72e` on 2026-10-28.

## 2. What the restrictions buy us

The restrictions are conditions we check on the **input** program, to ensure that sound defunctionalization of the program can be performed. Our goal is that the defunctionalized program has the properties below, established by the lowering and the abstract interpretation pass before it gets translated to Strata Core.

| # | property of the defunctionalized program | established by | status |
| --- | --- | --- | --- |
| P1 | every function value is a function object with code explicitly present in source text, created at one `def` or `lambda` site, together with its capture cell objects | lowering (`mkClosure` over captured cells) | DONE |
| P2 | every callable reachable at any call site comes from a definition site in the program, or from an external callable described by a contract (Smithy, OpenAPI, Calyx, or a stub) | restrictions CGEN-10, CGEN-4, CGEN-5, CGEN-8 | TODO; CGEN-10 is partly enforced |
| P3 | each dispatch table is computed by sound abstract interpretation over the admitted program, not at admission | POMAD | DONE (POMAD v2) |
| P4 | every dispatch table ends in an `assert false` arm, so a missed case is a failed obligation, never a missing behavior | lowering of dispatch sites | DONE |
| P5 | the control flow graph is reducible (this is a requirement of unstructured Strata.Core)  | by construction: Python's structured control flow cannot produce an irreducible graph (formerly D6.1) | DONE |
| P6 | a construct the lowering cannot translate becomes `py.unsupported`, and the run fails | translator (`Translate.lean:86`, formerly D6.2) | DONE |

### 2.1 Error modes for machine-raised exceptions

The verifier runs in one of three error modes. A mode decides, for each exception the interpreter can raise, whether the raise is fatal (a proof obligation with no continuation) or an ordinary control-flow edge. A verdict is therefore a verdict under a mode: "proved under strict" and "proved under full Python semantics" are different claims.

**Sources of a raise.** An explicit `raise` in user code is always an edge of the control flow graph. A machine-raised exception is one that an interpreter operation or a builtin raises (`d[k]`, `x.f`, `a / b`, `next(it)`, `int(s)`); its treatment depends on its category and the mode. The same exception type is therefore treated differently depending on where it is raised.

| category | exceptions |
| --- | --- |
| dispatch | `TypeError`, `AttributeError`, `NameError`, `UnboundLocalError` |
| key | `KeyError` |
| index | `IndexError` |
| arith | `ZeroDivisionError`, `OverflowError` |
| value | `ValueError` |
| exhaustion | `StopIteration` |
| frozen | `FrozenInstanceError` |
| resource | `RecursionError`, `MemoryError` |

Each category is mapped to one of two policies:

- **abort**: the raise must not happen. Each site emits a proof obligation that the raise is impossible, and the analysis continues on the non-raising states only.
- **model**: the raise is an edge. It is routed to the matching handler or the function's exit, and joined at the merge points like any other edge.

| mode | abort | model | admits |
| --- | --- | --- | --- |
| strict | all eight | none | programs in which no machine raise can happen |
| EAFP | dispatch, index, arith, exhaustion, frozen, resource | key, value | the "easier to ask forgiveness than permission" style: a partial operation inside `try`/`except` with no precondition check |
| full Python semantics | none | all eight | every Python execution |

**The mode decides the pruning.** Under abort, the raising successor of a site carries an obligation and no state. The abstract interpreter and the symbolic executor continue only on the non-raising state, and a handler that only aborted categories reach is dead code. The pruning is sound: an unproved obligation fails the run, so no behavior is hidden. It is also what keeps the control flow graph small. Every modeled category adds an edge at each site that can raise it, and the edges meet at handlers, `done(k)` and the postamble, where they add joins. In the canonical-gallery measurements every category was modeled, so they are full-semantics numbers; the strict numbers have not been measured.

**Points the modes must settle** (class relations checked on CPython 3.13):

1. A handler matches by class, and the categories overlap in the class hierarchy: `FrozenInstanceError` subclasses `AttributeError`, `UnboundLocalError` subclasses `NameError`, `KeyError` and `IndexError` subclass `LookupError`, and `RecursionError` subclasses `RuntimeError`. The policy is chosen by the category of the raise site; whether the raise reaches `except AttributeError:` is then decided by the class.
2. `StopIteration` raised by the iteration protocol of a `for` loop or a comprehension is the loop's exit, an edge in every mode. The exhaustion category covers explicit `next()` calls only.
3. Some machine-raised exceptions are in no category: `RuntimeError` (a dict or set changing size during iteration, CMPR-3), `LookupError` raised directly, and `NotImplementedError`. Subclasses such as `UnicodeDecodeError` (a `ValueError`) need a rule: by class, or by the operation that raises them.
4. A bare `raise` that re-raises a machine exception, and a `raise` inside an external contract or stub, need a source: user code or machine.
5. Under strict, a program written in the EAFP style fails verification (its obligations are false); it is not rejected at admission. None of the restrictions in §3 depends on the mode.

## 3. Input Restrictions

Each restriction ID is a category prefix and a number. The **old #** column gives the restriction's number in that earlier review; `–` marks a restriction added in this version.

### 3.1 Code generation and class creation (CGEN)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CGEN-1 | D1.1 | every class is created by a `class` statement: no programmatic class creation (three-argument `type()`, `types.new_class`) and no metaclass programming | the set of classes, their MROs, and their members are computed at runtime, so no dispatch table can enumerate them | runtime code generation, unbounded dispatch | Python AST | Pylate AST checker (`banned-builtin` for `type`, `import`, `metaclass-keyword`) | DONE |  |
| CGEN-2 | – | a `class` statement appears only at module top level | a `class` statement inside a function or a loop creates a new class object each time it runs, and POMAD has no class recency to tell those classes apart (POMAD v2) | no abstract interpretation model | Python AST | Pylate AST checker (`nested-class`) | DONE | Row D1.1 of that earlier review calls nested classes admitted; that is out of date |
| CGEN-3 | D1.2 | no `metaclass=` keyword | a metaclass can rewrite the namespace and the bases, and define `mro()` and `__call__` | runtime code generation, unbounded dispatch | Python AST | Pylate AST checker (`metaclass-keyword`) | DONE | the Dyn translator passes keywords to `__build_class__` |
| CGEN-4 | D2.1 | no runtime code generation: no `eval`, `exec`, `compile`, `types.FunctionType`, `types.CodeType`; no assignment to `__code__`, `__defaults__`, `__closure__`, `__globals__`, or a function's `__dict__` | the new code exists only at runtime; analyzing it means evaluating, inside the analysis, the code the program builds | runtime code generation | Python AST | Pylate AST checker (`banned-builtin`, `shape-store`) | DONE |  |
| CGEN-5 | D2.2 | function decorators are limited to `@property` and its setter, `@classmethod`, and `@staticmethod` | a decorator can return any object in place of the function, so the call site no longer reaches a known label | unbounded dispatch | Python AST | Pylate AST checker (`function-decorator`, `@property` only) | DONE-STRICT | TODO: `@classmethod`, `@staticmethod` |
| CGEN-6 | D2.5 | no generator functions (`yield`, `yield from`) | a generator is a frame that its consumers suspend and resume. The analysis would need the frame encoding of §5 (CGEN-6 row), and a generator aliased by several variables and stepped from each is outside that encoding | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`); Dyn translator | DONE | Out of the fragment for now: no code action in the corpus defines a generator. The encoding is designed (§5) and prototyped in the last of the 15 examples of the PyHard proof workbench demo |
| CGEN-7 | – | no coroutines: no `async def`, `await`, `async for`, `async with`, or async comprehension | a coroutine is a generator: CPython runs it on the same suspendable frame, and `await` delegates like `yield from`. It needs the frame encoding of CGEN-6, and in addition a model of the event loop, which decides how coroutines interleave | no abstract interpretation model | Python AST | Pylate AST checker (`async-construct`) | DONE | Out of the fragment for now (decision of 2026-10-29). This rests on a measured bytecode-level comparison with generators, and on run examples. When lifted, it is lifted together with CGEN-6, and needs a model of the event loop (which suspended task resumes next, and with which reply). CMPR-5 still applies: the corpus preprocessing rewrites `asyncio.gather` into a sequential `for` loop before admission, so no coroutine reaches Pylate |
| CGEN-8 | D4.5 | no class decorator other than `@dataclass` with known arguments | a decorator can replace the class or rewrite its namespace | unbounded dispatch | Python AST | Pylate AST checker (`class-decorator`) | DONE | TODO: list the other decorators that can be modeled |
| CGEN-9 | D1.3 | an `import` is admitted only if the imported module's code is itself admitted and analyzed, or the module has a contract; no dynamic imports (`importlib`, `__import__`) | a module's top-level code runs when it is first imported, with arbitrary effects; unanalyzed code at that point is code the analysis never sees | unbounded dispatch, no abstract interpretation model | Python AST, plus admission of the imported module | Pylate AST checker (`import`, `import-star`) | DONE-STRICT | every import is rejected except `from dataclasses import dataclass` and an allowlist of `typing` names. This also rejects `from __future__ import annotations` (see ANNO-1) |
| CGEN-10 | D1.4 | a callable with no body has a contract that fixes its possible return types and its write footprint, with no `Any`; a callable with a body gets its return types from static analysis | an unconstrained return value can have any type, so every dispatch site it reaches has an unbounded table | unbounded dispatch | Python AST (contract signatures) | Pylate AST checker, partly (`stub-without-return-annotation`) | TODO | `any-in-contract` is not implemented |

### 3.2 Reflection and selectors (REFL)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| REFL-1 | D3.1 | `getattr`, `hasattr`, `setattr`, `delattr` take a name that is a literal, or that abstract interpretation proves belongs to a finite set of literals | an attribute name computed at runtime is an unbounded selector: the dispatch table at that site cannot be finite, and a write with an unknown name breaks the declared shape (A6) | unbounded dispatch | AI result (Python AST for the literal case) | Pylate AST checker (`banned-builtin`, all four functions) | DONE-STRICT | TODO: the value-set relaxation |
| REFL-2 | D3.3 | no reflective namespace access: no `vars`, `__dict__`, `globals()`, `locals()`, `sys.modules`; no reads or writes of a module's attributes | names become data: any binding can change behind the analysis, including the bindings dispatch depends on | unbounded dispatch, no abstract interpretation model | Python AST | Pylate AST checker (`banned-builtin`, `import`) | DONE |  |
| REFL-3 | D4.7 | no shadowing or rebinding of builtin names, and no writes to `builtins` or `__builtins__` | every call to a builtin could reach an unknown callee | unbounded dispatch | Python AST | Pylate AST checker (`shadowed-builtin`); Dyn translator, partly | DONE | the translator rejects only writes to `__builtins__` |

### 3.3 Bindings and scopes (BIND)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| BIND-1 | – | no `global` or `nonlocal` statement | Pylate's analysis does not model a write to a module slot or to an outer function's binding, so a later read would miss it | no abstract interpretation model | Python AST | Pylate AST checker (`global-stmt`, `nonlocal-stmt`) | DONE | the translator supports both (§5, D5.1 and D5.2) |
| BIND-2 | – | no assignment expression (`:=`) | a binding inside an expression; the lowering has no expression-level write | no abstract interpretation model | Python AST | Pylate AST checker (`walrus`) | DONE |  |
| BIND-3 | – | a `lambda` has plain parameters only: no defaults, no collectors, no keyword-only parameters | lambda defaults are evaluated at definition and stored on the function cell, which the lowering does not do for nested callables | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`) | DONE |  |

### 3.4 Class shape and dispatch (SHAPE)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SHAPE-1 | D4.1 | a class's members are fixed by its declaration; an instance's attributes are fixed by its fully initialized state after `__init__` | the methods of a class can change while the program runs, so a dispatch table computed at one point is wrong at another, and class objects become heap cells the analysis must track as mutable | unbounded dispatch, no abstract interpretation model | AI result (the receiver is a class) | Pylate AST checker (`shape-store`) | DONE | `C.m = f` also aborts in the analysis |
| SHAPE-2 | – | a class body holds only methods, annotated fields without defaults, `__slots__` as a literal tuple or list of strings, and a docstring | a class attribute or a class-level default is a value stored on the class object and shared by its instances; the analysis models instance fields only | no abstract interpretation model | Python AST | Pylate AST checker (`class-body-stmt`) | DONE | §5 lists class attributes as modeled (D2.3); one of the two is wrong and must be settled |
| SHAPE-3 | D4.2 | no writes to `__class__`, `__bases__`, `__mro__` | an object's class or a class's MRO changes under existing dispatch tables, and a stored key's equality and hash can change under its container (A3) | unbounded dispatch, breaks collection modelling assumptions | Python AST | Pylate AST checker (`shape-store`) | DONE |  |
| SHAPE-4 | D4.3 | no override of `__getattr__`, `__getattribute__`, `__setattr__`, `__delattr__`, `__new__` | attribute syntax stops meaning field access: every read or write may run arbitrary code, and `__new__` may return an instance of another class | unbounded dispatch, no abstract interpretation model | Python AST | Pylate AST checker (`hook-override`) | DONE |  |
| SHAPE-5 | D4.4 | no override of `__instancecheck__` or `__subclasscheck__` | `isinstance` runs user code, so narrowing by `isinstance` is unsound | no abstract interpretation model | Python AST | Pylate AST checker, through CGEN-3 | DONE | `isinstance` looks these methods up on the metaclass, and metaclasses are rejected. No rule of its own |
| SHAPE-6 | D4.9 | no in-place operator methods (`__iadd__` and the others) in user classes | `x += y` on such an object runs user code that may mutate `x` in place or return a new object; the analysis has no model of the augmented-assignment protocol | no abstract interpretation model | Python AST | Pylate AST checker (`reflected-dunder`) | DONE | moved back from §4, which listed it as supported; the translator lowers the protocol (`py.iAdd`), the analysis does not (§5) |
| SHAPE-7 | D4.6 | a class's bases have at most 4 possible MROs (POMAD v2 MRO worlds); `class C(*bs)` is rejected | the set of possible class graphs is not bounded | no abstract interpretation model | Python AST (form), AI result (number of worlds) | Pylate AST checker (`mro-candidates-exceed-k`) | DONE |  |
| SHAPE-8 | D4.8 | `super()` only in its zero-argument, immediately called form | `super(C, s)` starts the MRO walk at a class given at runtime, a dynamic MRO walk the analysis cannot fully model yet | no abstract interpretation model | Python AST | Pylate AST checker (`super-form`) | DONE | the translator lowers `super(C, s)` as a plain call |

### 3.5 Equality, hashing, identity (EQHS)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| EQHS-1 | D7.1 | no user `__eq__`, `__ne__`, or `__hash__`; among dataclasses, only frozen ones | a user equality may be inconsistent with its hash, unstable, effectful, or nonterminating; the extensional set and dict encoding (A1 to A4) is then unsound, and a sound model needs an operational hash table with user callbacks | breaks collection modelling assumptions | Python AST | Pylate AST checker, partly (`unfrozen-dataclass`, `hash-eq-contract`) | TODO | `hash-eq-contract` only rejects `__eq__` without `__hash__` and the reverse, so `Pylate/corpus/syntax/gt_eq_and_hash.py` is admitted |
| EQHS-2 | D7.3 | `id(...)` is admitted only as an argument of `print`, or as an operand of `==` and `!=` against another `id(...)` | `id` returns the address of the object. If a program's output or control flow depends on an address, a verdict requires reproducing CPython's allocator. Two objects with disjoint lifetimes share an id in 994 of 1,000 measured trials | no well-defined semantics | Python AST | Pylate AST checker (`banned-builtin` bans `id`) | DONE-STRICT | TODO: the relaxation, with the id model of §5 (D7.4) |
| EQHS-3 | D5.4 | `is` only against `None`, `True`, `False` | on integers and strings, `is` depends on CPython's interning (`1000 is 1000` is `True` in one code object, `c is int("1000")` is `False`). Between references, POMAD v2 erases the identity of bound-method objects, so `o.m is o.m` would be decided wrongly | no well-defined semantics, no abstract interpretation model | Python AST | Pylate AST checker (`identity-comparison`) | DONE | TODO: relax to references that abstract interpretation proves are neither scalars nor bound methods |
| EQHS-4 | C5 | a dict key or set element that may be a float NaN is rejected | `nan != nan` breaks the structural equality the encoding assumes (A1): CPython finds a NaN key by identity only | breaks collection modelling assumptions | AI result (the float's NaN flag) | none | TODO |  |

### 3.6 Comprehensions (CMPR)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| CMPR-1 | C1 | a comprehension has one `for` clause over a name target, and lowers to Dyn's high-level `forEach` form: a source, an iteratee expression, and optional filters | a comprehension in another shape has no contract in the comprehension encoding | breaks collection modelling assumptions | Python AST, Dyn CFG | Pylate AST checker (`multi-generator-comprehension`, `unsupported-node` for a non-name target) | DONE |  |
| CMPR-2 | C2 | the iteratee and the filters of a comprehension have no side effects and capture no cells, for now: no writes, no walrus, no calls with a non-empty write footprint | the pointwise contract describes a state the program does not have; measured as a false proof. The state-history encoding that handles effects is not implemented | breaks collection modelling assumptions | AI result (write footprint), Python AST (walrus) | Pylate AST checker, partly (`walrus`) | TODO | the walrus part is enforced, because BIND-2 rejects every assignment expression; the write-footprint part is not |
| CMPR-3 | C3 | no mutation of a dict or set while iterating over it, and no structural change to a comprehension's source | CPython raises `RuntimeError` for a dict or set, and a list iterator follows the changing length, so the source schedule the encoding assumes does not exist | breaks collection modelling assumptions | AI result, or a verifier obligation when the mutated object may be the source through an alias | none | TODO | `RuntimeError` is in no error category (§2.1) |
| CMPR-4 | C4 | a generator expression is admitted only as the argument of an eager builtin (`list`, `tuple`, `set`, `dict`, `sum`, `min`, `max`, `sorted`, `any`, `all`, `str.join`), where it is consumed once | elsewhere its laziness is observable (examples below) and needs the generator model CGEN-6 excludes | no abstract interpretation model | Python AST | Pylate AST checker (`genexp-position`); Dyn translator (rejects every genexp) | DONE | the sole argument of `list`, `tuple`, `set`, `sum`, `min`, `max`, `sorted`, `any`, `all`, or `str.join` is rewritten to a comprehension, every other genexp is rejected. `dict` is not in Pylate's list |
| CMPR-5 | C6 | `asyncio.gather` is admitted only when every call it dispatches is pure and the calls do not interfere: their write footprints are disjoint, no call reads a cell another call writes, and no call reads or writes an outer cell. Admitted calls are `call_boto3` and other callables whose contract declares an empty write footprint | the gather desugaring rewrites `asyncio.gather(f(x) for x in xs)` to a `for` loop over the branches; a `for` loop runs the branches sequentially and in order, while CPython's `asyncio.gather` runs them concurrently and leaves the interleaving to the scheduler. Modeling them as a loop is sound only when every interleaving yields the same final state, which is exactly the no-interference condition. 1,693 call sites across 1,382 corpus programs pass `return_exceptions=True`, and the desugaring assumes this disjointness in all of them without checking it (blocker A1) | breaks collection modelling assumptions, no abstract interpretation model | AI result (write and read footprints of each dispatched call), Python AST (`return_exceptions=True`) | none | TODO | the corpus preprocessing rewrites `asyncio.gather` into a sequential `for` loop without checking the condition |

Why CMPR-4 needs eager, single consumption (measured, identical on CPython 3.13.5 and 3.14.7):

| program | result | why it matters |
| --- | --- | --- |
| `sum(f(x) for x in [1, 2, 3])` | `6`; `f` ran on 1, 2, 3 | consumed once by an eager builtin: the same as the comprehension, so admitted |
| `g = (f(x) for x in [1, 2, 3]); list(g); list(g)` | `[1, 2, 3]`, then `[]` | a stored generator is exhausted by its first consumer |
| `any(f(x) > 1 for x in [1, 2, 3, 4])` | `True`; `f` ran on 1 and 2 only | `any` and `all` stop early, so the later elements' effects never happen |
| `src = [1, 2]; g = (x for x in src); src.append(3); list(g)` | `[1, 2, 3]` | the source is read when consumed, not when the generator is created |
| `g = (y for x in [1] for y in bad())` | no error at creation; `ValueError` at the first `next(g)` | only the outermost iterable is evaluated at creation; the rest is deferred |

`zip`, `enumerate`, `map`, `filter`, and `reversed` return lazy iterators too, so their admission (§5) falls under the same condition: consumed once, by a `for` or an eager builtin.

### 3.7 Collection operations (COLL)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| COLL-1 | – | no slices (`a[i:j]`) | the slice protocol is not lowered | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`) | DONE |  |
| COLL-2 | – | no `**mapping` inside a dict literal | the merge of a mapping of unknown keys into a literal is not lowered | no abstract interpretation model | Python AST | Pylate AST checker (`starred-arg`) | DONE |  |

### 3.8 Unpacking (UNPK)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| UNPK-1 | U1 | a starred assignment target (`a, *b = e`, `for a, *b in ...`) unpacks only a builtin container (tuple, list, dict, set, string, range), never an arbitrary iterator | a starred target consumes its iterator to exhaustion (measured: `first, *rest = gen(4)` consumed all 4 items), a loop over unknown data that needs either a loop invariant or an iterator model. Over a builtin container it is a slice | no abstract interpretation model | AI result (the source's possible types) | Pylate AST checker (`starred-arg`, every starred target) | DONE-STRICT | the remaining iterators would be those of builtin containers and of the lazy builtins (D1.5), which CMPR-4 restricts to single consumption. No Pylate rule was found for iteration through `__getitem__` alone; to check |

### 3.9 Pattern matching (PATMAT)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PATMAT-1 | – | no `match` statement | structural pattern matching runs `__match_args__`, `__eq__`, and `isinstance` checks the analysis does not model | no abstract interpretation model | Python AST | Pylate AST checker (`match-stmt`) | DONE |  |

### 3.10 Annotations (ANNO)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ANNO-1 | D1.6 | every annotation evaluates to the same value at declaration (3.13), at first read (3.14), and on every later evaluation; enforced by the two-pass check R1 to R7 | an annotation's value, its effects, and its errors then depend on the Python version and on when the program first reads it (the differences are measured) | no well-defined semantics | Python AST | Pylate AST checker and Dyn translator, partly (both reject `from __future__ import annotations`) | TODO | R1 to R7 are not implemented. The Dyn frontend accepts `x: Undefined`, which R2 rejects |
| ANNO-2 | – | no PEP 695 type parameters (`def f[T]`, `class C[T]`) and no `type` aliases | their values are evaluated lazily, on first access, so they raise the same timing and version questions as 3.14 annotations (ANNO-1) | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`) | DONE |  |

### 3.11 Value domains (VALS)

| # | old # | restriction | if allowed | why | checked on | implemented today | status | notes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| VALS-1 | – | no `bytes`, `complex`, or `Ellipsis` constants outside stub bodies | the analysis has no abstract domain for these values | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`, `constOf`) | DONE |  |
| VALS-2 | – | no template strings (PEP 750) | a t-string builds a `Template` object that holds its interpolated values; the analysis has no model of it | no abstract interpretation model | Python AST | Pylate AST checker (`unsupported-node`) | DONE |  |

## 4. Earlier restrictions that we can discard

These restrictions can be discarded

| # | former restriction | decision |
| --- | --- | --- |
| D3.2 | non-literal attribute names only for data reads and writes in dynamic mode | dropped |
| D3.4 | no `*args` at call sites | supported (call-site splicing is admitted on the POMAD branch) |
| D3.5 | parameter kinds in user functions limited to positional-or-keyword | supported on the POMAD branch: `lowerParams` admits every kind and `compileUserCallRule` keeps it. Mainline still compiles positional-only parameters as positional-or-keyword, the soundness bug this row recorded (`v(1, x=2)` is bound as `x = 2` where CPython raises `TypeError`) |
| D5.1 | `nonlocal` as a write to a capture cell | supported (an admission, not a restriction) |
| D5.2 | `global` writes rejected | supported |
| D5.3 | writes to mutable default arguments rejected under `strict` | supported |
| S1, S4 | `with`; `raise ... from ...`, `except*`, and `raise` of an arbitrary expression | supported (decision of 2026-10-29). Pylate at `c7df72e` still rejects them (`with-stmt`, `unsupported-node`) |
| D6.1 | irreducible control flow graphs | not a restriction: Python's syntax cannot produce one (§2, P5) |
| D6.2 | `unsupported(name)` rejected | a property of the lowered program (§2, P6) |
| D7.2 | special methods invoked by builtins must be pure | replaced by CMPR-2 for comprehensions; other special methods are analyzed as ordinary calls (POMAD v2) |
| former C2 | effectful comprehension bodies use the fold or state-history encoding | now the relaxation path of CMPR-2 |

## 5. Admitted, with the modeling still to do

These constructs are not restricted. Each needs its model before programs using it verify.

| # | construct | modeling to do | status |
| --- | --- | --- | --- |
| D1.5 | `frozenset`, `bytearray`, `zip`, `enumerate`, `map`, `filter`, `reversed` | their equality and hash: `frozenset` is hashable (key sort K, normalized with `set`); `bytearray` is unhashable (value sort V); `zip`, `enumerate`, `map`, `filter`, `reversed` are lazy iterators, consumed once (CMPR-4). POMAD v2 reports wrong answers on all of them today | TODO |
| D2.3 | lambdas and nested functions; class methods and class attributes | function objects with capture cell objects (P1) | DONE (POMAD v2) |
| CGEN-6 | generator functions | `yield` is a call-shaped instruction with an on-raise successor, `%x = py.yield(%v) ^err(%e)`. Resumed by `next()` or `send(x)`, it falls through with the sent value; resumed by `throw(e)` or `close()` (which throws `GeneratorExit`), it leaves by `^err` with the exception, so a `finally` around a `yield` reaches `fin(k)` through the ordinary completion machinery. The generator's exit block applies Python's boundary rules: `Return v` becomes `Raise StopIteration(v)`, a `StopIteration` raised inside the body becomes `RuntimeError`, and a `yield` reached while closing is an error. On the consumer side, `next`, `send`, `throw`, and `close` are ordinary calls whose completions follow from how the generator step completed; a `for` loop that exits early closes the iterator at `done(k)` and discards any exception `close` raises. For verification the body is cut at each `yield` into step functions over a frame, a value holding the resume point and the locals live across a `yield`; one step runs from a resume point to the next `yield` or to the exit. In Lean the consumer holds the frame as an ordinary value. In SMT the steps become Horn clauses with one invariant per resume point (Spacer inferred the invariant in the prototype); well-formedness requires an invariant in front of every `yield`. Excluded even then: one generator aliased by several variables and stepped from each | TODO (designed and prototyped, not implemented) |
| D2.4 | callables stored in local bindings | a call site dispatches over the function objects the binding may hold | DONE (homogeneous function cells) |
| D3.4 | `*args` and `**kwargs` at call sites | an abstract `CallInput`: the positional arguments as an abstract tuple (length interval, exact end positions, middle summary) and the keywords as an abstract dict (literal keys marked must or may, a summary, an open bit). Binding as in §5.1 | DONE coarse: the POMAD branch binds an exact-size or closed-key source exactly, and otherwise marks every remaining parameter as maybe supplied, with arity as an obligation and a `TypeError` outcome. TODO: the abstract `CallInput` |
| D3.5 | all parameter kinds in user functions: positional-only, keyword-only, `*args`, `**kwargs` | keep each parameter's kind through Pylate's `Param` and compile it as such (`compileUserCallRule`); store each default's definition-time value on the function cell (POMAD v2) instead of widening an omitted default to `any`; bind as in §5.1 | DONE for the kinds on the POMAD branch; TODO: port to mainline, and check how defaults are stored |
| U2 | tuple assignment and unpacking: `a, b = e`, `a, *b, c = e`, nested targets, `for k, v in ...` | as in §5.2 | TODO; Dyn has `py.unpackEx v before after`, and POMAD binds exactly when the positions fall inside the window |
| SHAPE-7 | uncertain bases and MROs | POMAD v2 MRO worlds | DONE |
| SHAPE-6 | in-place operator methods (`__iadd__`, ...) | the augmented-assignment protocol (`py.iAdd` and friends in the translator); lifts restriction SHAPE-6 | TODO in the analysis |
| D7.4 | `id(...)` beyond EQHS-2 | each object's id is a nondeterministic integer, fixed for that object once observed, and distinct from the ids of the other objects alive at the same time; objects with disjoint lifetimes may share one. The hash of an identity-hashed object, the iteration order of a set of such objects, and the default `repr` are unconstrained. This matches every CPython behavior measured. Distinctness needs liveness; without it the model drops distinctness, which stays sound but leaves `id(a) != id(b)` unprovable. Lifts restriction EQHS-2 | TODO |
| D5.1, D5.2, D5.3 | `nonlocal`, `global` writes, mutable defaults | a capture cell; a module slot; one shared cell per `def` site; lifts restriction BIND-1 | DONE in the translator; TODO in Pylate, which rejects `nonlocal` and `global` (BIND-1) |

### 5.1 Call binding without loop invariants

CPython binds arguments in `initialize_locals` (in CPython's `Python/ceval.c`), which loops over the positional arguments, over the keyword names, over the parameter names for each keyword, and over the defaults. With a fixed call shape every bound is known, and Pylate's `Signature.bind` (`Pylate/RuleLang/Plan.lean`) unrolls them. A splat (`f(*xs, **d)`) makes the argument count and the keyword set symbolic, but the callee's parameter list stays finite: `n` positional parameters, `m` keyword-only parameters, optionally `*rest` and `**kw`. The binder therefore iterates over the parameters and queries the abstract arguments, one step per parameter:

| step | abstract operation | cases |
| --- | --- | --- |
| positional parameter `i` | `i < len(args)`? then `args[i]`; otherwise keyword `p_i`, then the default | decided by the length interval, or both kept |
| `*rest` | `args[n:]`, a slice: an abstract tuple of length `len - n` | no iteration |
| too many positional arguments (no `*rest`) | `len(args) > n` | a `TypeError` outcome when possible |
| keyword-only parameter `p` | `"p" in kwargs` | must, may, or absent, from the literal-key domain |
| an argument given both positionally and by keyword | `i < len(args)` and `"p_i" in kwargs` | a `TypeError` outcome when possible |
| `**kw` | `kwargs` minus the named parameters | a set difference on literal keys; the summary carries over |
| an unexpected keyword (no `**kw`) | a key outside the parameter names | definite when every key is literal, possible otherwise |
| a missing required argument | supplied neither positionally nor by keyword, and no default | a `TypeError` outcome |

A `TypeError` outcome is an edge when the mode models the dispatch category, and an obligation otherwise (§2.1). The length test splits a call into at most `n + 2` cases per target (`len = 0, ..., n` and `len > n`), bounded by the signature, never by the data. Measured on CPython 3.13.5 and 3.14.7: for `def f(a, b, *rest, k=0)`, `f(*xs, k=9)` raises `TypeError` (missing `b`) for `xs = [1]`, and returns `(1, 2, (), 9)` for `[1, 2]` and `(1, 2, (3, 4), 9)` for `[1, 2, 3, 4]`. On the SMT side the same structure is an if-then-else on `Seq_len` plus `Seq_extract` for `*rest`, with no quantifier.

Precision is lost, soundly, in three places: a parameter that falls on a middle position gets the summary value; an open key set makes "unexpected keyword" possible instead of definite; an imprecise length keeps several cases alive.

### 5.2 Parameter unpacking without loop invariants

CPython's `UNPACK_SEQUENCE n` takes a fast path for exact tuples and lists and otherwise calls `next()` at most `n + 1` times before checking the count, so its loop is bounded by the number of targets. A `ValueError` outcome below is an edge or an obligation according to the mode (§2.1). Measured: `x, y = <5 items>` consumed 3 items and raised "too many values to unpack (expected 2)"; `x, y, z = <2 items>` consumed 2 and raised "not enough values to unpack (expected 3, got 2)".

| form | abstract treatment | loop? |
| --- | --- | --- |
| `a, b = e`, `e` a tuple or list | `len(e) == 2`: bind `e[0]` and `e[1]`; otherwise a `ValueError` outcome | no |
| the same from an iterator | `n + 1` abstract `next()` steps, unrolled, with their effects in order | bounded by `n + 1` |
| `a, *b, c = e`, `e` a tuple or list | `len >= 2`: `a = e[0]`, `c = e[-1]`, `b = list(e[1:-1])`; otherwise a `ValueError` outcome | no |
| `first, *rest = <iterator>` | consumes the whole iterator | unbounded: restricted by UNPK-1 |
| a set source | the targets receive the set's iteration order, which is unspecified | no; the values are nondeterministic (D7.4) |
| `a, b = b, a` | evaluate the whole right-hand side, then assign | no |
| `i, a[i] = 1, 5` | targets are assigned left to right after the right-hand side is evaluated, so `a[i]` uses the new `i` (measured: `a == [0, 5]`) | no; the lowering evaluates target subscripts at assignment time |


## Admission pass

The admission pass (`StrataPython/Admission.lean`, docs/PythonToDyn.md §11) checks these
restrictions on the input program. For each restriction of §3, the table gives how far the pass
enforces it and the pass's rules that do it. It is generated from `restrictionStatus` and each
rule's `enforces` list; the test `StrataPythonTestExtra/AdmissionDocsTest.lean` keeps it equal to
them, and checks that every ID of §3 has a row.

<!-- admission pass status: generated, do not edit -->
| Restriction | Status | Rules | Note |
|---|---|---|---|
| CGEN-1 | stricter | `dynamic-code`, `metaclass` | outside annotations, `type` is admitted only as `type(x)` with one argument, as an operand of `==` or `!=`. Any other use of `type` there, e.g. `t = type(x)`, `type(x) is A` or `isinstance(c, type)`, is rejected (`dynamic-code`) |
| CGEN-2 | enforced | `nested-class` |  |
| CGEN-3 | enforced | `metaclass` |  |
| CGEN-4 | enforced syntactically; the analysis part is checked later | `dynamic-code`, `rigid-shapes`, `computed-attribute-name` | except for an attribute name that the program computes, e.g. `setattr(o, n, v)`, which `computed-attribute-name` covers and nothing checks yet |
| CGEN-5 | enforced | `unmodelled-builtin`, `function-decorator` | `@classmethod` and `@staticmethod` are admitted as a method's only decorator, as `@property` is. A module-level `@staticmethod` and `staticmethod(f)` as a value are rejected: the restriction is about methods, and names them with `@property`'s setter |
| CGEN-6 | enforced | `generator` |  |
| CGEN-7 | enforced | `coroutine` |  |
| CGEN-8 | enforced | `class-decorator` | `slots=False` and `weakref_slot=False` are known arguments. `slots=True` is none: `@dataclass` then returns a new class, in which `super()` raises TypeError in CPython 3.12, and the restriction's reason excludes a decorator that replaces the class |
| CGEN-9 | stricter | `dynamic-import`, `unmodelled-module`, `unmodelled-member` | a module of the program is analysed, and a library module needs a contract, a PySpec model. A library module without a model, e.g. `json`, `time`, `logging`, `datetime` or `botocore`, is rejected: the pass doesn't analyse its code. The members of `typing` and `dataclasses` that PyLate v0 models, e.g. `typing.List` and `dataclasses.dataclass`, are the exception: the pass's allowlist admits them without a model. Stricter than the row: of CPython's modules, the pass reads a model only of `sys` and `json`, and admits of `sys` the members that read a fact about the interpreter and of `json` `loads`, `dumps` and `JSONDecodeError`. It drops the model of any other CPython module, so `typing` and `dataclasses` keep the members that PyLate v0 models: `typing.TypeAlias` and `typing.Sequence` are rejected, also when a model describes them |
| CGEN-10 | enforced syntactically; the analysis part is checked later | `stub-contract`, `stub-forward-reference`, `model-contract`, `model-callbacks`, `first-write-after-init`, `model-special-methods` | the syntactic part is enforced: a value that the program gets from a stub or from the PySpec models has a closed type, i.e. everything that it can hold, through fields, method returns, class variables, nested classes and subclasses, has a type that the rules follow to its end, with no `Any`, `object`, lazy type such as an iterator, generic without type arguments, TypedDict, missing annotation, field without an annotation, or name that they don't follow. For a value that a PySpec model gives, the element types count as declared, by the trusted assumption `model-element-types` of docs/PythonToDyn.md §6.10: when a model function or method returns a value, or the library stores one in a model field, each part that the library made, at any depth, is at that moment an instance of the type declared at its position (by `isinstance`, so subclasses are allowed, but a library subclass of a builtin type overrides none of the members that the rules admit on it), with the return test's promotions: a `float` may be an `int`, a `complex` a `float` or an `int`, a `bytes` a `bytearray` or a `memoryview`, and a `Literal` any value of its class, except where the type is `Any`, a type variable or a lazy type; a part that the program wrote keeps the type that the program gave it. A TypedDict in a PySpec model is the exception to the rule about TypedDicts: it is closed in its declared keys when the types of their values are closed, by the same assumption, which says that it has every required key, that each declared key's value has its declared type, and that keys that it doesn't declare may be present, with values of any type. Every TypedDict in a program's stub stays open. stub-contract checks the program's stubs, and model-contract checks each call of a model function, method or class and each read of a declared field of a caught model exception, so `lib.A()` is rejected exactly when `def f() -> lib.A: ...` is. A stub's write footprint is not the pass's: POMAD v2 havocs what the arguments reach. A later stage checks the rest. The rules see only the fields that a program class's methods write, so first-write-after-init checks the other writes, in every module. The analysis-based rule model-special-methods covers a read of a name that a model class doesn't declare but another type or class has, e.g. `f().split`, which `str` has (a read of a name that no type and no class has, e.g. `f().conn`, is rejected: unmodelled-member), every later read of what a model value holds, e.g. `c.xs[0]`, an operation on a model TypedDict that may see a key that it doesn't declare, and the other values of a caught model exception, e.g. `e.args`, a field such as `e.code`, a method's result such as `e.get()`, and `e` passed on, also when `except Exception as x` catches it; nothing checks it yet, so a later stage must |
| REFL-1 | enforced syntactically; the analysis part is checked later | `computed-name`, `computed-attribute-name` | a literal name is checked as the access that the call makes: `getattr(o, "a")` and `hasattr(o, "a")` as the read `o.a`, and `setattr(o, "a", v)` as the write `o.a = v`, so the rules for `o.a` apply, except that a module as `o` is a module used as a value (`module-value`), e.g. `getattr(lib, "sub")`. The pass is stricter on two kinds of literal names, which it rejects: one that attribute syntax can't spell, e.g. `"a-b"`, and a private name `"__x"` inside a class, which CPython doesn't rename. `delattr` is rejected as not yet, since the Python semantics has no body for it, and with any name, as `del o.a` is. A computed name is the analysis-based rule computed-attribute-name, which PyLate v0 never checks, and a `setattr` with one in a method makes its class open for CGEN-10. The other three builtins are admitted only as callees. Stricter than the row: in a program that writes or reads an attribute by a computed name, a plain read and a `getattr(o, "n")` of a literal name that no type and no program class has are rejected, since its AttributeError, which PyLate v0 models, may not happen there |
| REFL-2 | deliberately looser on one form, and stricter | `dynamic-code`, `introspection`, `rigid-shapes`, `unmodelled-builtin`, `unmodelled-dunder`, `computed-attribute-name` | the pass is looser on one form: a plain read of another module's attribute, e.g. `m.x`, is admitted: a program reads another module's constants and functions this way. It is stricter on dunders: the admitted dunder attributes and methods are those of PyLate v0's dispatch list, so e.g. `__length_hint__` and `__post_init__` are rejected, and `__init_subclass__` and `__set_name__` are rejected for soundness (SHAPE-6). `vars`, `globals`, `locals`, `__dict__`, `sys.modules` and writes to another module's attributes are rejected, except through an attribute name that the program computes, e.g. `getattr(o, n)`, which `computed-attribute-name` covers and nothing checks yet. Stricter than the row on members: a read of a builtin method or data attribute is admitted only if the list of builtins (`Admission/Builtins.lean`) holds it at every owner that the receiver may have, e.g. `x.hex()` on a value whose type the syntax doesn't show is rejected, since it may read `float.hex`; `K.mro`, a read `K.n` that no class of `K`'s MRO binds, an attribute of a program function, and a call of a builtin data attribute, e.g. `(1).real()`, are rejected; and a builtin, or a member of `sys` or `json`, whose admitted forms are only some of CPython's, e.g. `min`, `iter` or `json.loads`, is rejected other than as a callee |
| REFL-3 | partly enforced | `builtins-module`, `rebinding` | a class body may bind a builtin's name that it doesn't read outside its methods' bodies, e.g. a method `format`; every other binding of a builtin's name is rejected |
| BIND-1 | enforced | `global-nonlocal` |  |
| BIND-2 | enforced | `walrus` |  |
| BIND-3 | enforced | `lambda-parameters` |  |
| SHAPE-1 | enforced syntactically; the analysis part is checked later | `rigid-shapes`, `first-write-after-init`, `class-member-write`, `instance-kind-change` | the syntactic rules decide writes through a name that resolves to a class or a module; first-write-after-init, class-member-write and instance-kind-change decide the others |
| SHAPE-2 | enforced | `class-body` |  |
| SHAPE-3 | enforced syntactically; the analysis part is checked later | `frozen-class-graph`, `computed-attribute-name` | except for an attribute name that the program computes, e.g. `setattr(o, n, v)`, which `computed-attribute-name` covers and nothing checks yet |
| SHAPE-4 | enforced syntactically; the analysis part is checked later | `mro-bypass`, `computed-attribute-name` | except for an attribute name that the program computes, e.g. `setattr(o, n, v)`, which `computed-attribute-name` covers and nothing checks yet |
| SHAPE-5 | enforced | `metaclass` |  |
| SHAPE-6 | stricter | `unmodelled-dunder`, `computed-attribute-name` | the admitted dunder methods are those of PyLate v0's dispatch list, so the in-place operator methods are rejected, and so are the other dunders outside it, e.g. `__length_hint__` or `__post_init__`. Most of them are rejected only because PyLate v0 doesn't model them. `__init_subclass__` and `__set_name__` are rejected for soundness: CPython runs them inside `type.__new__`, after it fills the new class's `__class__` cell, but the translator fills the cell only after `__build_class__` returns (docs/PythonToDyn.md §6.7), so a method of the new class that they call may fail in the IR where CPython succeeds. Currently `class-body` and `function-decorator` also reject every way to reach `__set_name__`. A dunder method may still be set through an attribute name that the program computes, e.g. `setattr(C, n, f)`, which `computed-attribute-name` covers and nothing checks yet. A dunder read on a builtin value, function or class that the syntax shows, e.g. `[].__len__()`, `str.__len__(s)` or `iter.__call__`, is rejected too. So is one on a program class or an instance of one that no class body of its MRO binds before a class outside the program, e.g. `D.__len__` for `class D(list)` or a dataclass's generated `__init__`, and one on a value whose type the syntax doesn't show, e.g. `x.__len__()` on a parameter, also `self.__len__()` on a method's first parameter, which a call through the class may pass any value, other than on `super()` in a method |
| SHAPE-7 | enforced | `computed-base` | a base may stand for several classes: `X if c else Y`, or a name that each branch of one `if` statement at the module's top level binds, and every rule holds in each world. A class with more than 4 possible MROs, a base that the syntax can't enumerate, e.g. `class C(make())` or `class C(*bs)`, a PySpec model class as a base, alone or among several, a base whose layout and class creation the rules don't model, e.g. `int`, `bool` or `enum.Enum`, and a subscripted base other than `dict[…]`, `list[…]` or `set[…]`, or `List[T]`, `Set[T]` or `Dict[K, V]` whose arguments are builtin names other than those that start with `_`, `None`, program classes, and subscripted `list`, `dict`, `set`, `frozenset`, `tuple` or `type` (such as `type[int]`), are rejected (`computed-base`), e.g. `P[int]`, `B[str]` after `B = List[int]`, `Dict[int]` or `tuple[int]`, and so is a world in which CPython 3.12 fails to create the class (`class-creation`). The rules model the layouts of `object`, the builtin exceptions, `FrozenInstanceError`, the builtin collections such as `list` and `str`, their typing aliases such as `List[int]`, whose `__mro_entries__` adds `Generic`, `TypedDict`, and the program's classes, `__slots__` included, and the checks that `@dataclass` makes when it creates the class. So they decide the creation of every class of an admitted program, with one gap. A read of a name that nothing has bound yet when the class statement runs, e.g. `class C(P)` before `class P`, where CPython raises NameError, is not covered yet |
| SHAPE-8 | enforced | `unmodelled-builtin` |  |
| EQHS-1 | enforced syntactically; the analysis part is checked later | `hashing`, `user-equality`, `computed-attribute-name` | except for an attribute name that the program computes, e.g. `setattr(o, n, v)`, which `computed-attribute-name` covers and nothing checks yet |
| EQHS-2 | enforced | `identity` | by the trusted assumption *`id`* of docs/PythonToDyn.md §6.10: no later stage decides `id(a) == id(b)` from object identity or lifetimes |
| EQHS-3 | enforced | `identity` |  |
| EQHS-4 | checked by a later stage | `nan-key` |  |
| CMPR-1 | deliberately looser | `comprehension-shape` | a dict comprehension may have several `for` clauses whose targets are names or flat tuples of two or more names, all of them distinct, e.g. `{r + "/" + n: True for r, ns in xs for n in ns}`. The Python semantics runs these as CPython 3.12 does, and (L) (docs/PythonToDyn.md §11, Coverage) obliges the lowering to refuse, by an assertion that always fails, every comprehension that it can't encode. PyLate v0 doesn't analyse a module with one, so its analysis-based rules stay unchecked there |
| CMPR-2 | checked by a later stage | `walrus`, `comprehension-effects` | the walrus part is enforced: BIND-2 rejects every assignment expression |
| CMPR-3 | checked by a later stage | `mutation-during-iteration`, `comprehension-effects` | no syntactic rule decides it: PyLate v0 rejects a change to a dict or set when it finds that the loop certainly takes another step after it, and leaves the rest to a later stage; a change right before a `break`, where CPython raises nothing, keeps the rule; comprehension-effects, which nothing checks yet, decides a change to a comprehension's source |
| CMPR-4 | stricter | `generator-expression` | a lazy builtin as the argument of another one, e.g. `enumerate(zip(xs, ys))`, is rejected: its consumer is then neither a `for` nor an eager builtin. A generator expression is admitted only as the sole argument of an eager builtin, so `sum((x for x in xs), 0)` and `sorted((x for x in xs), reverse=True)` are rejected. The `join` of a separator that isn't a string literal, e.g. `sep.join(map(str, xs))`, counts as no eager builtin, so a generator expression or a lazy builtin as its argument is rejected. A call of an eager builtin must also bind one of the forms that the list of builtins gives it, so e.g. `min(xs, default=0)` and `sorted(xs, key)` are rejected |
| CMPR-5 | stricter | `coroutine` | the `asyncio` package is rejected as not yet (`coroutine`), also with a model, until an analysis decides the restriction's condition |
| COLL-1 | enforced | `slice` |  |
| COLL-2 | enforced | `dict-unpacking` |  |
| UNPK-1 | enforced syntactically; the analysis part is checked later | `starred-source` | a starred target is admitted; whether its source is a builtin container is the analysis-based rule starred-source, which PyLate v0 never checks |
| PATMAT-1 | enforced | `match` |  |
| ANNO-1 | partly enforced | `annotations` | every annotation must be a type expression whose names stand for types that the rules model. This holds also inside a function body and in a string, which CPython 3.12 doesn't evaluate. Every name that an annotation reads must be bound once, outside compound statements. If CPython 3.12 evaluates the annotation, the name must be bound before it. A name must stand for a class, an admitted typing member or an alias of one, not for a value, a function or a module. Every member of another program module that it reads must be bound once at that module's top level, outside compound statements. String annotations are checked in signatures, class bodies and function bodies alike. The values of `Literal[...]` and `Annotated`'s metadata aren't read as forward references. A parameter's constant default and an annotated assignment's constant value must be values of the annotation read as a spec. The pass doesn't check ANNO-1's rules R1 to R7 yet |
| ANNO-2 | enforced | `type-parameters` |  |
| VALS-1 | partly enforced | `value-constant` | a class body that is only `...`, e.g. `class E(Exception): ...`, is admitted: it does what `pass` does |
| VALS-2 | enforced | none | CPython 3.12's parser has no template strings, so the parser refuses every module with one |

The pass admits the builtins that PyLate v0 models and those that this document admits (`restrictionBuiltins`), except `bytearray`, which the row D1.5 lists but `raw-memory` rejects by design, and `delattr` and `filter`, which the Python semantics has no body for yet. It rejects these other builtins as not yet (`unmodelled-builtin`): `abs`, `aiter`, `anext`, `ascii`, `bin`, `bytes`, `callable`, `chr`, `copyright`, `credits`, `dir`, `divmod`, `exit`, `format`, `hash`, `help`, `hex`, `input`, `issubclass`, `license`, `oct`, `open`, `ord`, `pow`, `quit`, `repr`, `round`, `slice`. A by-design rule rejects the rest, e.g. `eval` (`dynamic-code`). The builtin exception classes that PyLate v0 doesn't model, e.g. `TimeoutError`, are rejected as not yet too. Stricter than this document: `int`, `float`, `bool`, `complex`, `object`, `map` and `UnicodeError` are admitted only as types, e.g. in an annotation or as the second argument of `isinstance` (`unmodelled-builtin`), and every admitted builtin only in the call forms that the list of builtins gives it (`StrataPython/Admission/Builtins.lean`), e.g. not `iter(f, sentinel)`.
<!-- end of admission pass status -->
