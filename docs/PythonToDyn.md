# Translating Python to Dyn

This document specifies how each Python construct lowers into Dyn, the project's typed SSA
intermediate representation. It is written for whoever implements the translator from the
Python AST (`StrataPython.stmt` / `StrataPython.expr`) to a Dyn `Module` over Python's
environment. Section 1 introduces as much Dyn as the examples need. Dyn itself is
specified in `docs/Dyn.md` of the StrataDyn package. Paths under `StrataDyn/` and
`StrataDynTest/`, and `docs/Dyn.md`, are in the StrataDyn package; other paths are in this one.

The scope is the Python subset the front end analyses: functions, classes, closures,
control flow, exceptions, `with`, and comprehensions. Generators, `async` and `match` are
rejected (§6.9). The gaps found in the environment and builder while writing this design
doc are listed in §8. §12 gives the rules by which a PySpec model, a description of a library
without its code, is represented in Dyn.

**The translator** is `PyTranslate.translate` in `StrataPython/Dyn/Translate.lean`. §11
marks what it implements, and the module docstring has a recipe for adding a construct.
`pydyn dyn FILE` prints the diagnostics and the module for a `.py` or Python Ion file.
The tests are the programs `NAME.py` in `StrataPythonTest/Dyn/dyn_tests/`.
`StrataPythonTestExtra/DynTranslateTest.lean` runs every one, as listed in
`StrataPythonTest/Dyn/dyn_tests.txt`, and compares each one marked supported with its
golden, `NAME.expected.dyn` beside `NAME.py`. §13 describes the semantics that runs the
translated programs, and the test that compares their runs with CPython's. §14 describes the
typed environment `PyCoreEnv`, in which a module's operations are typed by their operands'
classes.

**Design decisions.** Every local is a cell declared in the entry block. The translator does
no SSA construction: promoting cells to SSA values is a later ref-to-reg pass. Control flow is
plain blocks plus completions (§4, §7). The one region-based construct is the comprehension
(§6.8). Loops and `try` as regions are a future refinement (§9, Q1). Name resolution and
comprehension scoping follow CPython 3.12.

## 1. Dyn in brief

**Environments and programs.** An *environment* declares types and instructions. A
*program* is a module of functions written against one environment. The *base*
environment declares the datatype `base.Unit` with the one constructor `base.unit`,
`base.Bool`, `base.Int`, `base.Float64`, `base.String`, `base.Sequence a`, `base.Ref a` (a
mutable cell), `base.Fn as r` (a code pointer to a function taking `as` and returning `r`)
and the datatype `base.Except e a` with constructors `base.ok` and `base.error`. It also
declares the cell instructions `base.refNew`, `base.refGet` and `base.refSet`, and
`base.callCode`, a call through a `base.Fn`. The Python lowering takes code pointers only to
build closures, with `py.mkClosure` or `py.mkClosureWithDefaults`. Python's environment extends the
base (§2).

**Signatures.** An instruction's signature is written in the environment DSL:

```
insn refGet [a] (cell : Ref a) : a                         -- type parameter a
insn add (lhs rhs : Value) (^err (exc : Value)) : Value    -- a successor named err
insn try [a] (&body : Completion a) : Completion a         -- a region named body
```

**Functions and blocks.** A function is a list of *blocks*. The first block is the entry,
and its parameters are the function's parameters. Each block has a *label* such as `bb.3`,
takes typed parameters, runs a sequence of instructions, and ends with one *terminator*.
Every value is defined exactly once, either as a block parameter or as an instruction
result, and has a type. Block parameters take the place of phi nodes.

**Instructions.** There are two kinds, and each defines a result:

| Kind | Meaning |
|---|---|
| `const` | a literal of a base type (`unit`, `bool`, `int`, `float`, `str`), or `const @m.f`, a pointer to the function `m.f` of the same module, at its code type `base.Fn as r` |
| `apply` | an application of a declared instruction, including a datatype constructor, at explicit type arguments |

**Successors.** An instruction may declare *successors*: the places it may transfer to instead
of falling through, each with a payload, the values it passes. What fills a successor is a
*target* (`Target.Raw`): a label with a prefix of that block's arguments already bound. The
instruction supplies the rest, after them. The `err` successor of a raising Python operation
supplies the exception. So `^h(%7)` passes `%7` and then the exception to block `h`.

**Terminators.** A block ends with an application of a *terminal* instruction: one that never
falls through and leaves by one of its successors. A terminal instruction has no result type.
The base declares the control flow:

```
terminal insn jump (^k)                      -- go to k
terminal insn branch (cond : Bool) (^t ^f)   -- t if cond holds, else f
terminal insn unreachable                    -- control never gets here
```

For each datatype `T`, `Env.addData` declares the terminal instruction `T.case` with the
datatype, so a hand-written `T.case` is rejected:

```
terminal insn T.case [params] (scrutinee : T params) (^c₁ (fields…)) …
```

It has one successor per constructor, in declaration order, and each receives that
constructor's fields after its own pre-bound arguments. `base.Except.case` has the
successors `ok (value : a)` and `error (err : e)`.

**Returning.** Each function and each region has an implicit exit label, `Label.exit`, whose
parameters are its result type. `ret v` is a `jump` to the exit passing `v`. No block is
labelled with the exit.

**Regions.** An instruction may own *regions*: nested lists of blocks, like MLIR's. A transfer
may name only a block of its own region, or that region's exit. An inner region's exit is its
own, so `ret` inside a region leaves the region with a value.

**Well-formedness**, as `StrataDyn/WF.lean` checks it. These rules constrain the translator:
labels are unique function-wide; no transfer targets an entry block; every operand is
defined, with the type its use demands; every successor supplies exactly what its target's
parameters declare; a terminator applies a terminal instruction, and no other instruction
does. Every use must be in scope, as `docs/Dyn.md` §1 describes under
*Scoping*.

**Printed syntax.** This is what `Module.format` prints, constants folded into their uses,
and what `Module.read` reads back;
`docs/Dyn.md` §2 describes it. Each example in this document is in that
form. `--` comments and `…` elisions are added for the reader. Readable labels such as
`head.0` are what the translator passes to `freshLabel`. An application's operands are in
parentheses, left out when there are none. A constant is written where it is used:
`py.intLit(1)`. A function name prints with an `@` prefix, in its definition and where a
constant refers to it. Each successor prints with a `^` prefix. A terminator prints as
an application without a result, so a case is
`base.Except.case[base.String, base.Int](%4) ^ok.0() ^err.0()`. The base's terminal
instructions drop `base.`: `jump ^done.0()`, `branch(%0) ^bump.0() ^done.0()` and
`unreachable`. A jump to the exit prints as `ret(%ret.0)`. A literal is untagged, and its form
fixes its type: `1` is a `base.Int`, `"k"` a `base.String`.

```
func @m.f(%x.0 : py.Value) -> base.Except(py.Value, py.Value) {
  entry.0(%x.0 : py.Value):
    %int.0 : py.Value = py.intLit(1)                    -- apply, no successors
    %add.0 : py.Value = py.add(%x.0, %int.0) ^propagate.0()  -- err successor, nothing pre-bound
    %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
    ret(%ret.0)                                         -- jump to the exit, passing %ret.0
  propagate.0(%exc.0 : py.Value):                       -- receives the exception
    %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
    ret(%exc.1)
}
```

## 2. Python's environment

The environment is `StrataPython/Dyn/Env.lean`, namespace `py`. The emission helpers
are in `StrataPython/Dyn/Build.lean`.

- **One value type.** Every Python value has type `py.Value`. Base types appear only where
  a value is not a Python value: a `base.String` attribute name, a `base.Int` literal before
  boxing, the `base.Bool` that a `branch` needs, and the `base.Unit` result of an operation
  that only acts.
- **Values without identity.** In Dyn's Python semantics (§13), an `int`, `float`, `str`, `bytes`,
  `tuple`, `range` or `slice` of exactly that type (not of a subclass), a bound method (`o.m`,
  `xs.append`) and a traceback have no identity of their own. `py.mkTuple`, `py.mkSlice` and the
  literal operations (`py.intLit`, `py.strLit`, …) never give a new object. Each gives a value
  without identity, or one of the singletons `None`, `True`, `False` and `Ellipsis`, which `py.is`
  compares by value. `py.is` is false between a value without identity and an object of the store,
  such as a list or an instance (not a model module's attribute, on which `py.is` stops with a gap:
  §13.3), and between two values without identity that differ in type or in contents. It is unknown
  when they are equal. Equal here means the same type and the same contents, where a member that is
  an object is compared by identity and a float by its bits. So a NaN is equal to itself, and `0.0`
  differs from `-0.0`. It is also unknown between an `int` and a hash whose number depends on the
  hash seed or on an address (§13.6), such as `hash("a")`. Where `py.is` is unknown, the semantics
  stops with a gap, and an analysis must keep both outcomes. In CPython 3.12, two constant tuples of
  one module with the same contents and no NaN inside are one object, and `tuple(t)` and `t[:]` give
  `t` itself. But `(x, 2)`, with a variable `x`, gives a new tuple each time it runs. The IR doesn't
  show which case applies: CPython folds `(1 + 1, 2)` into a constant, and the translator emits a
  `py.add` and a `py.mkTuple` for it. In this loop, the translator emits one `py.mkTuple` for
  `(1, 2)`, which runs at each iteration, but CPython makes the constant `(1, 2)` once. So CPython
  prints `False`, `True`, `True`, and the semantics prints `False` and then stops with the gap:

  ```python
  prev = None
  for i in range(3):
      t = (1, 2)
      print(prev is t)
      prev = t
  ```
- **Raising operations.** Every operation that can raise declares an `err` successor, which
  receives the exception as a `py.Value`. The operation's result is its success value. The
  translator passes the label of the enclosing handler as `err`.
- **Total operations** have no successors. These are the literals, `undef`, `isDefined`,
  `is`/`isNot`, `mkTuple`/`mkList`/`mkKwargs`, `listToTuple`, `mkSlice`, `tupleGet`, `listAppend`,
  `isStopIteration`, `strConcat`, `moduleDict`, `mkClosure`, `mkClosureWithDefaults`,
  `assertionError`, `pushExcInfo`, `pushPending`, `popExcept`, the `Completion` constructors,
  `isMarker`, `unsupported`, the cell-object operations `mkCell`, `cellGet`, `cellSet`,
  `cellDel` and `cellAsValue`, and the declarations `declareCell`, `declareAttr`,
  `declareSubscript` and `declareGlobal` (§6.7).
  `mkSet` and `mkDict` raise, because hashing a key and comparing it with a stored key may run
  `__hash__` and `__eq__`. Of the operations for contracts (below), all are total except
  `isInstance`, `typeIsSubclass`, `len`, `reSearch` and the quantifiers. Some operations assume
  something of their operands, such as that the index of a `tupleGet` is in range, and
  `Env.lean` lists them. Where the assumption fails, the result is not defined, so a contract
  region that applies the operation there is not well defined.
- **Effects.** Each operation declares its effect, an upper bound on what it may do
  (`docs/Dyn.md` §1, *Effects*): `pure`, such as `is` or a literal; `reads`,
  such as `listToTuple`; `calls`, which may run code that the IR does not show, such as a dunder
  method in `add` or `truthy`, or a built-in iterator's `__next__` in `in`; or `writes`, such as
  `call` or `setItem`. A contract applies no `writes` operation. An operation that raises an
  exception of its own reads the exception being handled, which becomes the new exception's
  `__context__` (§7.1), so it is never `pure`. Three operations stand for a Python check that
  uses a cache, and none of them fills it: `py.isInstance` gives what `isinstance` gives in the
  current state, the caches of `ABCMeta`'s checks included, but does not fill them;
  `py.typeIsSubclass` neither reads nor fills them; and `py.reSearch` does not use the cache of
  compiled patterns of `re`.
- **Operations for contracts.** A contract of a Python function, such as one of a PySpec model,
  uses operations that the translator emits only in a loop invariant's region (§6.11). Their
  docstrings in `Env.lean` state what each one means.
  - *Arguments.* A function receives `args` and `kwargs`. `py.argOf(args, kwargs, pos, name,
    default)` is the value that the call binds to a parameter, with `pos` being -1 for a
    keyword-only one. `py.extraKwargs(kwargs, names…)` is the dict that a `**kw` parameter
    receives. `py.bindsTo(args, kwargs, nPos, varKw, names…)` says whether binding raises no
    `TypeError` for a parameter given twice, an unexpected keyword or too many positional
    arguments.
  - *Tests.* `py.stdClass(module, name)` is a class of the standard library, whatever the program
    rebinds. `py.isInstance` is `isinstance`, and `py.typeIsSubclass(v, cls)` tests `type(v)`
    against `cls` by its MRO and by the standard library's registrations and hooks only.
    `py.len` is `len`, and `py.reSearch(pattern, s)` is whether `re.search` finds a match.
    `py.strIsOneOf(v, lits…)` and `py.intIsOneOf(v, lits…)` test for one of a few literals, and
    `py.dictKeysWithin(d, keys…)` tests that a dict has only the given keys.
    `py.isImmutableScalar(v)` tests that the type of `v` is exactly one of the built-in types
    `int`, `float`, `complex`, `bool`, `str`, `bytes` and `NoneType`, whose objects hold no
    mutable state.
  - *Quantifiers.* `py.allIn`, `py.anyIn`, `py.allItems` and `py.anyItems` run a body over the
    elements of a list, tuple, set or frozenset, the keys of a dict, or the entries of a dict.
    The body returns `base.Except(py.Value, base.Bool)`. A failure in it goes to a propagating
    block, so the quantifier raises and the clause takes its failure value. The quantifier raises
    if the body fails for any member, whatever the others give. CPython's `all(...)` may stop
    at a false member before reaching the one that raises, but then a `requires` clause is
    `false` and a `free ensures` clause `true`, so this errs only toward the failure value.
  - *Locations*, of type `base.Loc`, which a frame computes at the call: `py.attrLoc(obj, name)`,
    an attribute, wherever `obj` stores it (a class's `__bases__` also holds what a write to it
    changes: the class's `__base__` and `__mro__`, the `__mro__` of the classes below it, and its
    place in the subclass lists); `py.itemLoc(obj, key)`, an entry of a dict;
    `py.objLoc(obj)`, every location of `obj`; `py.reachLoc(obj)`, every location other than a
    `__class__` of `obj` and of every object that `obj` reaches through what objects store (the
    values of their attributes that are locations, and their elements, keys, values and internal
    state), never holding or following an attribute of a class or a module; and
    `py.instanceState`, every attribute other than `__class__` of every object that is neither a
    class nor a module, and `py.reachLoc` of each such attribute's value. Neither holds a closure
    cell's contents. A model's frame names `py.instanceState` (§12.5), so a call of a library
    function may change the attributes of these objects and what they reach.

  Three rules make these tests stricter than the Python they stand for. So such a test may stand
  for the Python test only at a positive position of a `requires` clause. Everywhere else, such
  as under `not` or in the condition of an implication or an `if`, and in every `free ensures`
  clause, the Python test is used: the chain of `py.eq`, or `py.isInstance`.
  - `py.bindsTo` holds only if every key of `kwargs` is exactly a `str`, not an instance of a
    subclass, and `py.argOf`, `py.extraKwargs` and `py.dictKeysWithin` compare a key's
    characters. A subclass may override `__eq__`: CPython 3.12 binds such a keyword with that
    `__eq__` in a Python function, and by its characters in a built-in one.
  - `py.strIsOneOf` and `py.intIsOneOf` hold only for an exact `str` or `int`. For those, `==`
    compares characters or values, so `strIsOneOf(x, "A", "B")` implies `x == "A" or x ==
    "B"`. `bool` is not an `int` here.
  - A declared type's test is `py.typeIsSubclass(v, C)` and then, only if it holds,
    `py.isInstance(v, C)`. The pair is stricter than `isinstance(v, C)`, but `typeIsSubclass`
    alone is not. It reads `type(v)`, not `v.__class__`, and counts no registration or hook that
    the program makes, so `typeIsSubclass(Mock(spec=int), int)` is false while
    `isinstance(Mock(spec=int), int)` is true. It evaluates the MRO that CPython stores for the
    type, and the standard library's hooks over that MRO, and it never runs a metaclass's
    `__mro__` property. But a metaclass's `__instancecheck__` or `__mro__` property, a program's
    `__subclasshook__`, a `__class__` that raises, or an ABC's cache can make `isinstance` false
    or make it raise where `typeIsSubclass` holds.

  One choice is a trusted modeling assumption: a quantifier ranges over what the container
  stores. A subclass that changes how it iterates or reads its members, such as by overriding
  `__iter__`, `items` or `__getitem__`, is quantified over its storage. With `class
  D(dict): __iter__ = lambda s: iter(["zzz"])`, CPython 3.12 gives `True` for `all(k == "zzz"
  for k in D(a=1))`, and `py.allIn` gives `false`.
- **Cells.** A cell is a `base.Ref(py.Value)`, a mutable location. Every Python local is a
  cell: `refNew` creates it, `refSet` writes it and `refGet` reads it. A cell that has not
  been assigned holds `py.undef "x"`. The *ref-to-reg* pass (`docs/Dyn.md` §3) promotes
  most cells that no closure captures to SSA values and block parameters. A cell that a
  comprehension reads before writing it, that a comprehension writes and the code after it
  reads before assigning it again, or that one region of a comprehension writes and a later
  region reads, such as a walrus in a filter that the element reads, stays a cell. A promoted local that is read before it is
  assigned then reads its `py.undef` value, and `py.requireDefined` still raises. The
  translator never decides block parameters for locals. The translator lowers frame
  introspection as ordinary calls that are given no cells: `locals()`, `vars()`, `dir()`,
  `eval`, `exec`, `breakpoint()`, and any frame object (from `sys._getframe`, `inspect`, a trace
  function, a traceback or a generator). These read or write a frame's locals, so the
  translation does not keep their meaning, and ref-to-reg may promote cells they observe. A
  planned admission pass must reject the programs that use them before ref-to-reg runs. Until it
  exists, ref-to-reg is wrong on such programs (the corpus test pins the golden functions that
  call them).
- **Cell objects.** A variable that a closure captures lives in a `py.CellObj`, CPython's cell
  object, instead of a cell: `py.mkCell` makes an empty one, `py.cellSet` stores a value in it,
  `py.cellGet` reads it and `py.cellDel` empties it. An empty cell object reads as `py.undef ""`,
  so `requireDefined` raises after the read, as for a cell. A cell object is an object of the
  semantics' store, not a machine cell, so ref-to-reg leaves it alone, and the closures that
  capture it share it with the function that made it. `py.cellSet` never stores an unassigned
  value: `del x` and the end of `except … as x` use `py.cellDel`. `py.cellAsValue` gives the cell
  object itself as a `py.Value`, CPython's `LOAD_CLOSURE`, which a class body needs to store its
  `__class__` cell as `__classcell__` and its `__classdict__` cell as `__classdictcell__` (§6.7). A
  function's `__closure__` is the tuple of its cell objects, in the order of its free variables'
  names (CPython's `co_freevars`), or `None` when it captures nothing. `cell_contents` reads a cell
  object, and raises `ValueError` when it is empty. The `__closure__` of a function that captures a
  machine cell, which no translated function does, and a write or a delete of `cell_contents`, stop
  with a gap.
- **Globals.** `py.moduleDict module` is the namespace dict of a module, an exact `dict` that
  holds its globals: the same dict for the same module, empty until the first write. A global `x` is the
  entry `"x"` of that dict. Writing it is `py.setItem` with the key `py.strLit "x"`, and `del x` is
  `py.delItem` (§5.1). `module` is always fully qualified (`"a.b"`). The semantics stops with a
  gap at the dict of the `builtins` module and of a module that it makes itself, such as `typing`.
  `py.loadGlobal module name` reads a name as CPython's `LOAD_GLOBAL` does: the entry of the
  module's dict if it has one, else the builtin, else it raises `NameError`.
- **Imports.** `py.importModule module` returns the module object, importing it and each
  package above it first if need be. `py.importFrom module name` imports `module` and reads
  its attribute `name`, falling back to the submodule `module.name` as CPython's
  `IMPORT_FROM` does. Both raise `ImportError`, or whatever the module body raises.
  `py.qualifiedRef module name` reads `module.name` at each use; the translator uses it only
  for builtins that are not names in the source, such as `__build_class__`.
- **Definedness.** Only `isDefined` and `requireDefined` may consume a value that could be
  `undef`. `requireDefined v name excType msg` passes `v` through, or raises `excType(msg)` if `v`
  is undefined; a `NameError` carries the variable's `name`, as CPython's does. One exception is the
  tuple that the prologue of a function without defaults passes to `py.bindArgs` (§5.4): it holds
  an `undef` for each parameter, `py.mkTuple` builds it, and `py.bindArgs` reads it.
- **Completions.** `py.Completion` records how a protected block finished. It is a datatype
  whose five constructors are instructions:
  `completionNormal`, `completionReturn (value)`, `completionRaise (exc)`, `completionBreak`
  and `completionContinue`. `py.Completion.case` has five successors in that order. Only the
  `return` and `raise` successors receive a payload.
- **Closures.** `const @m.f` is a `base.Fn(as, base.Except(py.Value, py.Value))`, with `as`
  `m.f`'s parameter types: its cells, then `args` and `kwargs`. `py.mkClosure[cs] code name
  module cells…` pairs it with the cells it captures, one operand per element of `cs` (the
  cells' types), to make a callable `py.Value`. A captured variable is a `py.CellObj`, a class's
  `__class__` cell (§6.7) included. Its `__name__` is `name`. Its globals are those
  of the module `module`, and its `__module__` is the value of that module's `__name__` global
  when it is made:
  `reads insn mkClosure [(cs : list)] (code : Fn [*cs, Value, Value] failing) (name module : String)
  (*cells : cs) : Value`. `name` is the last part of the function's `__qualname__`, unmangled
  (`__m`, `<lambda>`). A function with a default is made by `py.mkClosureWithDefaults[cs] code name
  module defaults kwdefaults cells…`, which also keeps its `__defaults__` (a tuple or `None`) and
  its `__kwdefaults__` (a dict or `None`) on the function object (§5.4). Its code takes them after
  the cells, and each call passes them.
  `py.call f args kwargs` calls any callable.
- **Function results.** A translated function returns `base.Except(py.Value, py.Value)`.
  `base.ok v` is a normal return and `base.error e` propagates an exception to the caller.
  `py.call` receives `error e` and transfers it to its own `err` successor.

## 3. Conventions

**Function shape.** Every function the translator emits is built by
`PyBuild.buildFuncTypedWith`, which checks it and also returns the body's result; the
translator returns its own state through it (§4).
Its parameters are:

| Function | Parameters, in order |
|---|---|
| a `def`, `lambda`, or class body | captured cells `base.Ref(py.Value)`…, then `args : py.Value` (a tuple) and `kwargs : py.Value` (a dict) |
| the module body | none |

`buildFuncTypedWith` installs `propagate.0(exc)`, which returns `base.error exc`. It is the
handler wherever no `try` or `with` encloses the code. In a function where nothing can raise
to it, nothing reaches it, and the builder drops it, as it drops every block the entry cannot
reach.

**Entry block.** In order: one `declareLocal` per local and cell variable of the scope
(§5.1), then the argument-binding prologue (§5.4), then the body. Every cell is declared in
the entry, so it dominates every use. A comprehension's iteration variables are the
exception (§6.8).

**Scoping.** The well-formedness check computes each body's dominator tree, so the translator
leaves dominance to it. A use out of scope makes the function not well formed, an internal
error (§3) that names the use and a path to it that avoids its definition. A value is used
directly outside the block that defines it only where that block dominates the use; otherwise
it travels in a cell, a block parameter or a successor argument. Every local's cell is
declared at the top of the entry, before the argument-binding prologue (§5.4), and a global's
cell is fetched where it is used, so each cell dominates its uses.

**Function names.** A Dyn module holds one Python module `m`, and is named `m`, one
segment per dotted component (`a.b`). Its functions are named under `m`, following the
scope's `__qualname__`. Function names and instruction names are separate namespaces, and a
function name prints with an `@` prefix: `@m.add` is a function, `py.add` an instruction. A
segment in angle brackets cannot collide with a Python identifier; the printer quotes it, as
in `@m.|<module>|`. The translator implements every row (`allocName`).

| Source | Name |
|---|---|
| module body | `m.<module>` |
| `def f` at top level, `def g` inside `f` | `m.f`, `m.f.g` |
| method `meth` of class `C`, body of `C` | `m.C.meth`, `m.C.<body>` |
| `lambda` | `m.f.<lambda>`; a second one gets the last row's suffix |
| a name the module already uses | a numeric suffix: a second `def f` is `m.f.1` |

**Annotations.** The translator wraps each statement and each expression in
`withRange node.ann`, which sets the builder's default annotation (`withInfo`) to an `Info`
with that range. Everything the construct emits, including synthesized blocks and prologue
code, carries that source range.

**Reachability.** The builder has an *open block* when instructions can still be emitted
(`Build.State.body.label` is some label). A statement that ends the open block is `return`,
`raise`, `break` or `continue`, or a compound statement all of whose paths do so. After it,
the remaining statements of the same body are unreachable, and the translator skips them.
A join block is started only if some transfer targets it.

**Rejection.** The translator rejects any construct listed as unsupported, and, for now, any
construct it does not implement yet (§11). Rejection records a diagnostic at the construct's
range in `Result.diagnostics`, and translation continues so that every error is reported. A
result with a diagnostic is failed (`Result.ok` is false). A rejected expression becomes
`py.unsupported` applied to a `py.strLit` of the construct's name, which keeps the function
well formed. A rejected statement emits nothing. A rejected function (a generator or
`async def`) is emitted as a stub whose entry block returns `py.unsupported`. Consumers must
not analyse a failed result. A compile-time error that the scope pass reports (§5.1) is
handled the same way, and so are the comprehension shapes that the scope pass rejects
(§6.8), which it marks `passOn`, because the translator's lowering doesn't detect these shapes
itself. The scope pass also marks `passOn` its rejections of `type` statements and type
parameters. CPython 3.12 gives each of them annotation scopes, and a read of `__classdict__` or
`__class__` there gives an enclosing class its cell even in code that never runs, where the
translator never meets the statement. It also marks `passOn` its rejections of a function in a
class-body comprehension that uses `__class__` or `super()` when the class has no `__class__` cell,
and of a class-body comprehension that reads `__classdict__` without binding it (§6.7): CPython's
compiler fails on most such programs even in code that never runs. Where the translator meets one
of these constructs, it rejects it with the same message at the same range, and the result reports
that rejection once.

**Internal errors.** A misuse of the builder, a function that is not well formed, a function
whose comprehensions break a shape rule (§6.8), and a function name emitted twice are each an
internal error. A function whose build fails, or whose comprehensions break a shape rule, is
replaced by a stub that takes the same parameters and whose entry block ends in
`unreachable`, and of two functions of one name the first is kept, so the translator always
returns a checked module. Such a module is for diagnostics only: the run has failed.

## 4. Translator state

The translator runs in
`TransM = ReaderT Ctx (StateT TState (PyM Info))`, with
`PyM α = StateT Frame (BuildM Py.env α)` below it. `Build.State`, the generic builder state,
holds value ids, labels, the open block and the default annotation. `Frame` holds the
emission state of the Python builder. `Ctx` is fixed while one function is translated, and
`TState` accumulates:

| State | Field | Exists? | Set by |
|---|---|---|---|
| enclosing handler: the block every raising operation names as `err` | `Frame.handler : PyTarget [Py.Value]` | yes | `buildFuncTypedWith` (`propagate.0`), `withHandler` and `withHandlerTo` (`try`, `with`, `while`, `for`) |
| the function's exit, which `return` and a propagated failure leave by | `Frame.exit : PyTarget [Py.failing]` | yes | `buildFuncTypedWith` |
| locals: name ↦ cell | `Frame.locals` | yes | `declareLocal` |
| scope: the `PyScope.Table`, the current `ScopeId` and its `Scope` (with the `__qualname__`), giving each name's kind (`local`, `cell`, `free`, `globalExplicit`, `globalImplicit`). Imports are `Table.imports`, a separate list of fully qualified targets | `Ctx.table`, `Ctx.scope`, `Ctx.cur` | yes | `PyScope.analyze` (§5.1), `transFunc` |
| the Python module name, the Dyn module name, the names some scope binds as globals | `Ctx.module`, `Ctx.moduleName`, `Ctx.globals` | yes | `translate` |
| diagnostics | `TState.diagnostics` | yes | `reject` |
| functions to emit after the current one, and the names taken | `TState.pending : Array FuncJob`, `TState.funcNames` | yes | `defStmt`, `allocName` |
| exits stack (below) | `TState.exits : Array Exit` | yes | `withExit`: loops, `except` clause and `finally` bodies, `try`/`finally`, `with` |
| the labels some emitted transfer names, for starting join blocks | `TState.targeted` | yes | `jump`, `branch` |
| the loops of the function, for its `py.loops` attribute, and the `done` blocks some `return` jumps to | `TState.loops`, `TState.returnsTo` | yes | `loopDone`, `exitWalk` |
| exception an `except` body handles, for bare `raise` | `Ctx.handled : Option ValId` | yes | `except` bodies; a `finally` body resets it |
| namespace, inside a class body | `Ctx.classNs : Option ValId` | yes | class body functions |
| default annotation | `Build.State.info` | yes | `withRange` |

A `def` binds its name where it runs, and queues a `FuncJob`; `translate` emits the module
body first, then each queued function, in order.

The **exits stack** records every enclosing construct that a `break`, `continue` or `return`
must pass through, innermost last:

```
inductive Exit
  | loop    (brk cont done : Label)  -- break → brk, continue → cont, return → done
  | handler (prev : ValId) …      -- an except clause or finally body: leave the handler
  | cleanup (fin : Label)         -- try/finally or with: fin takes a py.Completion
```

**The exit walk** (`exitWalk`). An abrupt exit `k` (break, continue, or return `v`) is
emitted by walking the stack from the innermost entry outward:

| Entry | `break` | `continue` | `return v` |
|---|---|---|---|
| `loop brk cont done` | `jump ^brk()`, stop | `jump ^cont()`, stop | `py.completionReturn v`, `jump ^done(%c)`, stop |
| `cleanup fin` | `%c = py.completionBreak`, `jump ^fin(%c)`, stop | `py.completionContinue`, likewise | `py.completionReturn v`, likewise |
| `handler prev` | leave the handler (§7.2), keep walking | same | same |
| stack empty | | | `emitReturn v` |

A `break` or `continue` with no `loop` entry is a syntax error that the scope pass reports
(§5.1), and is not walked.

Exceptions do not use the walk. `Frame.handler` already names the right block at every
point, because each construct that intercepts exceptions installs its own handler.

## 5. Module, functions and names

### 5.1 Scopes

Name resolution runs once per module, before any emission:
`PyScope.analyze` (`StrataPython/Dyn/Scope.lean`) returns a `Table`, matching CPython
3.12's `symtable`. The table has one `Scope` per module, function, `lambda`, class body,
generator expression and list, set or dict comprehension, in preorder. Each scope records its kind, `__qualname__`, parameters,
cell variables (`cellVars`), free variables (`freeVars`), whether it is a generator (its first
`yield`, as CPython's `CO_GENERATOR`), and a `Symbol` per name with one of five kinds:

| Kind | Meaning |
|---|---|
| `local` | bound in this scope (assignment, augmented assignment, `for`/`with`/`except … as` target, `def`, `class`, `import`, parameter, walrus, `del`) and not declared `global` or `nonlocal`. At module level a `local` is a module global |
| `cell` | a function's `local` that a nested scope uses. Its slot is a cell object (`py.CellObj`), the same object in every closure that captures it. A `cell` that only the `lambda` of a loop invariant reads (§6.11) keeps a machine cell, a `base.Ref(py.Value)`: the translator lowers that `lambda` inline and makes no closure for it |
| `free` | bound in an enclosing function, declared `nonlocal`, or resolved to an enclosing class's implicit `__class__` or `__classdict__` cell. It arrives as a captured parameter, of the slot type of the scope that binds it (a cell object for a class's implicit cells). A function between the binding and the use gets the name as `free` too, and passes the slot on |
| `globalExplicit` | declared `global` |
| `globalImplicit` | bound in no enclosing function: a module global or a builtin. Which one is decided at run time |

The pass also:

- skips class bodies when resolving names in nested scopes, as Python does;
- mangles private names in a class (`__x` in class `C` is `_C__x`); symbols hold the
  mangled name;
- sets `Scope.needsClassCell` on a class body when a method reads `__class__` or `super`
  (any load of the name, not only a zero-argument call);
- sets `Scope.needsClassDict` on a class body when a scope nested in it, with no other class
  body in between, reads `__classdict__` or declares it `nonlocal`, and neither that scope nor a
  function in between binds the name or declares it `global` (§6.7). CPython binds
  `__classdict__` for the class's nested scopes, as it binds `__class__`; unlike `__class__`, this
  also holds for a list, set or dict comprehension in the class body. It also sets it when the
  class body holds a `type` statement, or a function or class with type parameters, even one
  that never runs;
- reports CPython's compile-time scope errors (`nonlocal` with no binding, a name used before
  its `global` declaration, a duplicate parameter, the walrus restrictions in
  comprehensions, `'yield' inside list/set/dict comprehension` and `'yield' inside
  generator expression`), and the compiler's `keyword argument repeated`, `starred assignment
  target must be in a list or tuple`, `multiple starred expressions in assignment`, `can't use
  starred expression here` (a starred key of an annotated subscript without a value, `a[*b]: int`),
  `'return' outside function`, `'yield' outside function` (and `'yield from'`), `default
  'except:' must be last`, `'break' outside loop`, `'continue' not properly in loop`,
  `cannot assign to __debug__` and `cannot delete __debug__`, as `syntaxError` diagnostics. As
  in CPython 3.12, none of the compiler's errors arises in an annotation that the compiler
  doesn't compile: an annotated assignment's annotation in a function body, e.g. `x: f(k=1, k=2)`,
  and every annotation under `from __future__ import annotations`. CPython's symbol table visits
  both kinds. The pass visits the first, where the symbol table's errors still arise (`p57`,
  `e30`), but not the second, because the translator rejects that import;
- rejects relative imports, `import *`, `match`, `type` statements and type parameters (these two
  marked `passOn`, §3) with `unsupported` diagnostics, and three comprehension shapes in which
  CPython 3.12 passes a cell into or out of a comprehension in a way that the translation doesn't
  model (§6.8);
- rejects a function in a class-body comprehension that uses `__class__` or `super()` when the class
  has no `__class__` cell, and a class-body comprehension that reads `__classdict__` without
  binding it (§6.7), both marked `passOn` (§3);
- lists every import in `Table.imports`, separately from the symbols. Each `Import` holds
  the bound name, its fully qualified target (`module "a.b"` or `member "a.b" "x"`), and the
  module the statement loads.

**Comprehensions.** A generator expression is a `comprehension` scope: a function whose one
parameter, `.0`, is the outermost iterable, evaluated by the enclosing scope. A list, set or
dict comprehension is an `inlinedComprehension` scope (PEP 709): a region of the enclosing
scope, which also evaluates its outermost iterable. Its symbols say how names resolve inside
it:

- `local` or `cell`: an iteration variable, bound in the region apart from any binding of
  the same name outside it. `Scope.regionLocals` lists them.
- `free`: the name as the enclosing scope resolves it. In a class body this skips the
  class dict.
- `globalExplicit` or `globalImplicit`: a global.

The enclosing scope also lists each name the comprehension uses that it does not already
have. A name the comprehension only reads keeps the enclosing scope's classification and
is not a cell. An iteration variable that a scope nested in the comprehension captures is
flagged `comp_cell` (`Symbol.uses.compCell`) in the enclosing scope. There it is a `cell`,
except in a class body, where it stays `local`.
A walrus target is the enclosing function's `local`, and a `cell` only if a nested scope
captures it; at module level it is a global. Lambdas and generator expressions nested in a
comprehension are children of the enclosing scope, with qualnames such as
`f.<locals>.<lambda>`.

The reference is CPython 3.12's `symtable` (3.13 gives the same output).
`StrataPythonTestExtra/PyScopeTest.lean` runs the pass over every program in
`StrataPythonTest/Dyn/dyn_tests/`, the translator's tests too, and compares it with
`NAME.symtable`, the program's `symtable` output, and `NAME.expected.scope`, a golden dump.
The programs whose names start with `e` have compile-time errors. `p38` and `p56` use `type`
statements and type parameters, which the pass rejects, so they have no `symtable` comparison.

**Reading a name.** The lowering depends on the name's kind and on the kind of scope it is
read in:

| Kind, scope | Lowering | Exception if unassigned |
|---|---|---|
| `local`, `cell`, `free`, in a function | `refGet` the cell (`cellGet` for a cell object), then `requireDefined` | `UnboundLocalError: cannot access local variable 'x' where it is not associated with a value`; for `free`, `NameError: cannot access free variable 'x' …` |
| `globalExplicit`, `globalImplicit`, or `local` at module level | `py.loadGlobal m "x"`: the entry `"x"` of `m`'s dict if it has one, else the entry `"x"` of the `builtins` module's dict | `NameError: name 'x' is not defined` |
| any kind, in a class body | §6.7 | |

A read of `__debug__` is not a lookup: it is the constant `True`. CPython 3.12's compiler puts
`True` in place of every read of `__debug__` before it builds its symbol table, except under `-O`,
which also drops `assert` statements. The translator follows the default mode (§6.10, item 1). No
namespace, global or builtin of that name is read, and the scope pass records no read of it, so a
read captures no variable (`p58`). Every binding of the name in code that the compiler compiles is
a compile-time error, which the scope pass reports. A binding in an annotation that the compiler
doesn't compile, e.g. `x: (__debug__ := 1)` in a function body, never runs.

An imported name is read as any other name of its kind: the import statement wrote it
(§6.1). `loadGlobal` is CPython's `LOAD_GLOBAL`: whether `x` is a global or a builtin is
decided at each read, so a global assigned from another module and a builtin added at run time
(`builtins.log = print`) are both found.

```
    %12 : py.Value = base.refGet[py.Value](%3)
    %15 : py.Value = py.requireDefined(%12, "y", "UnboundLocalError", "cannot access local variable 'y' where it is not associated with a value") ^propagate.0()
```

`len` read in a function:

```
    %20 : py.Value = py.loadGlobal("m", "len") ^propagate.0()
```

`requireDefined` is emitted on every read of a local. Removing redundant checks is a later pass.
**Writing** a name is `refSet` on its cell for a function's local (`writeCell`), or `cellSet` on
its cell object. For a global or a module-level `local`, it is `py.setItem` on the module's dict,
an exact `dict` (`writeGlobal m "x"`), as it is `py.setItem` on the namespace in a class body (§6.7). The module
body gets its dict at the start of its `start` block, and so does each function or class body
that binds or deletes a name that it declares `global`. `x = 1` at module level:

```
    %globals.0 : py.Value = py.moduleDict("m")
    ...
    %str.3 : py.Value = py.strLit("x")
    %store.2 : base.Unit = py.setItem(%globals.0, %str.3, %int.0) ^propagate.0()
```

Unless a `global` statement in the module names `x`, `del x` at module level is `py.delItem`, and
any exception that it raises goes to a block that raises `NameError`, as CPython's `DELETE_NAME`
does. As in CPython, that exception is never the
`NameError`'s context:

```
    %str.4 : py.Value = py.strLit("x")
    %del.0 : base.Unit = py.delItem(%globals.0, %str.4) ^undefined.0()
    jump ^deleted.0()
  undefined.0(%exc.1 : py.Value):
    %x.0 : py.Value = py.undef("x")
    %x.1 : py.Value = py.requireDefined(%x.0, "x", "NameError", "name 'x' is not defined") ^propagate.0()
    unreachable
```

In a function or a class body that declares `x` `global`, and at module level when a `global`
statement in the module names `x` (in the module itself, in a class body or in a function),
CPython deletes `x` with `DELETE_GLOBAL`, which turns only a
`KeyError` into `NameError`. There the block first matches the exception against
`builtins.KeyError`, which no rule rebinds, and passes any other exception on:

```
  undefined.0(%exc.0 : py.Value):
    %KeyError.0 : py.Value = py.qualifiedRef("builtins", "KeyError") ^propagate.0()
    %match.0 : base.Bool = py.excMatch(%exc.0, %KeyError.0) ^propagate.0()
    branch(%match.0) ^missing.0() ^raised.0()
  raised.0():
    jump ^propagate.0(%exc.0)
  missing.0():
    ...
```

Leaving `except E as x` for a global `x` writes `None` into `x`, then deletes it, as CPython does.
No write stores `undef` into a module's dict. An `undef` value in a module's dict still reads as
absent to every reader of a global (`py.loadGlobal`, and outside the rules the trace's globals and
the run's check of the adapters), while `py.delItem` and `py.getOptionalItem` see an entry.

### 5.2 Module body

The top-level statements become `m.<module>`, with no parameters. Every name the module
binds is a global, an entry of the module's dict: reads are `py.loadGlobal`, and writes are
`py.setItem` on `py.moduleDict m` (§5.1). The body declares no locals. Module-level `def`, `class` and `import` statements run in place and bind
their name when control reaches them. The function falls off the end with `emitReturnNone`.
`__name__` is a global holding `py.strLit m`, and `__doc__` one holding the module's docstring,
or `None` if it has none. A read or `del` of another module attribute that CPython defines
(`__annotations__`, `__builtins__`, `__cached__`, `__file__`, `__loader__`, `__package__`,
`__path__`, `__spec__`) is rejected, because the translation has no value for it: `loadGlobal`
would find the `builtins` module's value or raise `NameError`. So is a write to `__builtins__`.
The exception is `__annotations__` in a module or class body that sets it up (§6.1), and in
the functions of such a module.

**What changes a global.** The inlining stage (`StrataPython/Dyn/Inline.lean`) and the
comprehension-effects check (`StrataPython/Dyn/CompEffects.lean`) of the scripts that call AWS
(§11) must find every write and every delete of a global. Three facts of the semantics give them this:

- the semantics makes a module's dict, empty, at the module's first `py.moduleDict`, and never
  replaces it or drops it;
- only `py.moduleDict` gives the program a module's dict. Only `import __main__` and
  `from __main__ import …` give it a translated module's object, and that object's `__dict__`, a
  write or a deletion of its attributes, and `vars` and `dir` on it stop with a gap, as `globals()`
  does;
- the rules that read a global through the module table read one entry by its name, and write
  nothing: `py.loadGlobal`, the reads of `__name__` and `NotImplemented`, the reads of the
  built-in names that a dataclass's generated code reads as globals (such as `hash`), the test of
  whether a global is a given module, an attribute read on the module's object, and the import's
  tests for `__spec__`, `__getattr__` and `__path__`.

An attribute read on the object of `__main__` follows CPython's `module_getattro`. A name that the
module type defines, such as `__class__`, `__dict__` or `__repr__`, stops with a gap. A name in the
module's dict gives its entry, with no fallback to the builtins:

```python
x = 1
import __main__
print(x, __main__.x)     # 1 1
__main__.len             # AttributeError: module '__main__' has no attribute 'len'
```

A missing name raises CPython's `AttributeError`, unless it is a dunder name, or the dict holds
`__getattr__` or `__spec__`, or the dict's `__name__` is missing or not exactly a `str`; those stop
with a gap. The import stops with a gap when the dict holds `__spec__`, and a `from` import also
when it holds `__getattr__` or `__path__`. The inlining stage and the comprehension-effects check
refuse a script that names its own module in an import.

`StrataPythonTest/Dyn/Sem/InlineFactsTest.lean` checks these facts by a walk over the rules.
`StrataPython/Dyn/GlobalUses.lean` checks, for a module, that each `py.moduleDict` names that
module, and that each of its results is used only as the dict of a `py.setItem`, `py.delItem`,
`py.getItem` or `py.getOptionalItem` whose key is a `py.strLit`. In a module that passes that
check, these operations are all the writes, deletes and reads of a global through its module's
dict, and each key is an exact `str`, whose hash and comparison run no Python code. The two
passes refuse a module that fails it.

### 5.3 `def` and `lambda`

At the definition site, in source order:

1. Evaluate the decorators, top to bottom.
2. Evaluate the defaults, constant ones included, in signature order: the positional ones into
   the `__defaults__` tuple (`py.mkTuple`), then the keyword-only ones into the `__kwdefaults__`
   dict (`py.mkKwargs`, keyed by mangled name). A missing half is `None`.
3. Evaluate the parameter annotations, in CPython 3.12's order (positional, positional-only,
   `*args`, keyword-only, `**kwargs`), then the return annotation.
4. Emit `const @m.f…`, at `m.f`'s code type, and `py.mkClosure[cs] code name module cells…`,
   with `cs` the types of the cells, which are `m.f`'s leading parameters. The cells are the ones
   the callee captures, in `capturedVars` order (§6.6); a top-level function captures none. A
   function with a default is made by `py.mkClosureWithDefaults[cs] code name module defaults
   kwdefaults cells…` instead, which keeps the two on the function object; its code takes them after
   the cells, and each call passes them.
5. If there are annotations, store them as `f.__annotations__`: a dict from each mangled
   parameter name, and `"return"`, to its annotation. With none, nothing is stored, and the
   run-time model gives `{}`, as CPython does.
6. Apply the decorators bottom to top, each with `py.call d (mkTuple f) mkKwargs`.
7. Write the result to the name's cell (a `lambda` is an expression and has no name).

```
    %21 : py.Value = py.mkClosure[[py.CellObj]](@m.outer.inner, "inner", "m", %3)
      -- %3: outer's cell object for x
    %22 : base.Unit = base.refSet[py.Value](%4, %21)  -- inner = …
```

The annotations are evaluated in the enclosing scope, as in CPython 3.12, which Python 3.14
changes (§9, Q11).

**Python semantics to preserve:** defaults are evaluated once, at definition time, in the
enclosing scope. Free variables are bound late: a read sees the latest write to the cell object.

### 5.4 The argument-binding prologue

A call passes one positional tuple and one keyword dict. Binding them to the source
signature is the callee's job, done by a branch-free *prologue* at the top of the entry block.
The entry block then ends in `jump ^start.0()`, a block that nothing else enters, where every
source parameter is bound (F1, `docs/Dyn.md`, "Canonical form"). Later stages can rely on it: a
precondition over the source parameters can be assumed at the start of `start.0`, where every
parameter's cell holds its bound value. A module body, a class body and the stub of a rejected
function jump to `start.0` at once. So do a PySpec model's module body, class bodies and
class invariants' predicates (§12).

The prologue only binds the arguments. The entry block makes a new cell for every local, parameters
included (a cell object for a captured one), and the prologue writes the bound value into each
parameter's cell and into no other cell. `StrataPythonTestExtra/DynReadTest.lean` checks this on
every translator golden except those of four programs that the translator rejects with a scope error
(`e02_global_param`, `e09_duplicate_argument`, `e11_nonlocal_param` and
`e28_symtable_error_first`). It checks that the binding takes the entry block's last two parameters,
the positional tuple and the keyword dict (`py.bindArgsWithDefaults` also the two before them, the
defaults), and matches the function's signature in its scope golden, that the defaults tuple of
`py.bindArgs` holds only undefined values, and that each write gives a parameter's new cell the slot
of the result that binds that parameter, once. When the translator replaces a function by a stub without a binding,
such as a generator lambda, another function with the same qualified name may be checked against
the stub's signature instead of its own, so a wrong binding of it can pass. A stage that relies on
this property must check it again, in one pass over the entry block. Each binder names only the
named parameters, so for `*args` and `**kw` the stage also needs the function's signature. Binding
runs no user code: both binders stop with a gap at a keyword that is not an exact `str`, whose
`__eq__` could run code, and `py.bindArgsWithDefaults` at a `__kwdefaults__` dict whose keys could.
The `*args` tuple that a binder gives is a value without identity (§2). The `**kw` dict is a new
object, so the callee's writes to it don't reach the caller. Two obligations follow for a stage
that assumes the precondition at the start of `start.0` (F1 in `docs/Dyn.md`):

- The precondition is about the bound values, defaults included. A default is evaluated once, at
  the `def`, but the object it names may change between calls. For
  `def h(xs=[]): xs.append(1); return len(xs)`, the first `h()` returns 1 and the second returns 2.
  So a call site computes the binding as the binder does, reading the callee's defaults from its
  function object in the current state, the entries of its `__kwdefaults__` dict included, and
  asserts the precondition on that result.
- A call whose binding fails raises `TypeError` and never reaches `start.0`. So a call site either
  proves that the binding succeeds (the number of arguments and the keyword names), or keeps the
  `TypeError` among the call's possible results. For example, take `def f(x: int) -> int`, whose
  contract says that it returns 1 and raises nothing, and `def g(xs): return f(*xs)`. A verifier
  must not conclude that `g` never raises: CPython raises `TypeError` for `g([])` and
  `g([1, 2])`.

`PyTranslate.prologue` emits the prologue. In a class, a private parameter's name is mangled everywhere,
its keyword included, as in CPython: `def m(self, __x)` in class `C` takes the keyword `_C__x`.

If the function has defaults, its prologue binds `args` and `kwargs` with `py.bindArgsWithDefaults`,
which also takes the `defaults` and `kwdefaults` parameters. Otherwise it binds them with
`py.bindArgs` and a tuple of one `undef` per named parameter. It takes each parameter, `*args` and
`**kw` from the result with `py.tupleGet`. The prologue binds as CPython 3.12 does. When binding
fails, the prologue raises the `TypeError` that CPython raises, in CPython's order, but the text of
the message is not specified. CPython's text names the function's current `__qualname__`, which a
program may change, as `functools.wraps` does.

A program that reads, assigns or deletes a function's `__defaults__`, `__kwdefaults__` or `__code__`
is not admitted (an admission rule). The semantics reads `__defaults__` and `__kwdefaults__` from
the function object, and each call reads the `__kwdefaults__` dict again, so a program that reads
that dict can change the defaults of later calls by writing into it (`f.__kwdefaults__["k"] = 7`).
The rule keeps such programs out of the admitted ones. An assignment or a deletion of either stops
with a gap: the corpus programs `i09_assigned_defaults` and `i17_deleted_defaults` pin the two.

`py.bindArgsWithDefaults` gives the `__defaults__` tuple's items to the last positional
parameters, and reads the `__kwdefaults__` dict for each keyword-only parameter that no argument
binds, at each call: after `f.__kwdefaults__["k"] = 7`, `f()` binds `k = 7`. Each binder names
`Frame.handler` as `err`, and each value it gives is written to its parameter's cell.

| Step | Lowering |
|---|---|
| defaults, without defaults | `d = mkTuple [undef "p", …]`, one entry per named parameter |
| binding, without defaults | `b = bindArgs args kwargs d nPosOnly nPos varPos varKw "p" …` |
| binding, with defaults | `b = bindArgsWithDefaults args kwargs defaults kwdefaults nPosOnly nPos varPos varKw "p" …` |
| named `p` at index `i` | `tupleGet b i` |
| `*rest` | `tupleGet b n`, with `n` the number of named parameters |
| `**kw` | `tupleGet b n`, or `tupleGet b (n + 1)` after a `*rest` |

### 5.5 `return`

Evaluate the value (`None` if absent), then perform the exit walk (§4). Inside a loop, the walk
ends at the loop's `done`, which carries on from outside the loop (§6.4). If no `loop` or
`cleanup` entry is on the stack, the walk ends in `emitReturn v`, which emits `base.ok` and then
`ret`, the jump to the function's exit.

## 6. Statements and expressions

### 6.1 Simple statements

| Statement | Lowering | Semantics to preserve |
|---|---|---|
| `e` | evaluate it, then discard the result | |
| `pass` | nothing | |
| `x = e`, `a = b = e` | evaluate `e` once, then assign it to each target left to right | |
| target `x` | `refSet` on its cell, or for a global `py.setItem` on the module's dict (§5.1) | |
| target `o.a` | evaluate `o`, then `py.setAttr o "a" v` | Python evaluates the right-hand side first, then `o` |
| target `o[k]` | evaluate `o` and `k`, then `py.setItem o k v` | right-hand side first, then `o`, then `k` |
| target `o[i:j:s]` | evaluate `o`, `i`, `j` and `s`, then `py.setItem o (py.mkSlice i j s) v`, with `None` for an absent bound | as CPython's `STORE_SLICE`, which calls `__setitem__` with a slice |
| target `a, b` / `[a, b]` | `t = py.unpackSeq v 2`, then `py.tupleGet t i` for each target, recursively. Each target is evaluated when it is assigned | an exact length check, `ValueError: not enough / too many values to unpack` |
| target `a, *b` | `py.unpackEx v before after`, then as above. The starred target receives a list | the compiler rejects a starred target outside a tuple or list, and two in one (§5.1) |
| `x op= e` | read `x` once (evaluating `o` and `k` once for `o.a` and `o[k]`), apply the in-place operation (`py.iAdd` … `py.iBitXor`), write back | in place: `xs += ys` mutates `xs` |
| `x: T = e` | as `x = e`. In a module or class body, `T` is then evaluated and, for a simple name, stored as `__annotations__["x"]`, as CPython 3.12 does. The body starts with `SETUP_ANNOTATIONS` (`__annotations__ = {}` if absent) when it holds an annotated assignment anywhere outside a nested `def` or `class`. In a function, `T` is not evaluated, and the target gets a declaration (§6.7, Declarations), with or without a value | `x: T` with no value assigns nothing: in a function it only makes `x` local; in a module or class body it still stores `T`. `o.a: T` and `o[k]: T` evaluate `o` and `k`, and then, in a module or class body, `T`, as CPython does. `@dataclass`, `NamedTuple` and `TypedDict` read `__annotations__`. `from __future__ import annotations` is rejected (§9, Q11) |
| `del x` | `requireDefined` (raises `NameError` or `UnboundLocalError`), then `refSet` of `undef "x"` | a global is not looked up in `builtins` |
| `del o.a`, `del o[k]`, `del o[i:j:s]` | evaluate `o` and `k`, then `py.delAttr o "a"` or `py.delItem o k`, with `py.mkSlice` for a slice | |
| `del a, (b, c)` | delete each target left to right, element by element | no unpacking |
| `assert c` | as `assert c, m`, raising the `AssertionError` class itself | |
| `assert c, m` | `c` as a condition (§6.2). The true target continues; the false target loads `py.assertionError`, the `AssertionError` class, evaluates `m`, then `py.call`s the class on it and raises the result with `py.toException` (§7.1) | `c` is tested once; `m` is evaluated only when the assertion fails; `AssertionError` is the class itself, as CPython's `LOAD_ASSERTION_ERROR`, even if `builtins.AssertionError` is rebound |
| `global x`, `nonlocal x` | nothing: the scope pass makes `x` `globalExplicit` or `free` | |
| imports | below | |

**Imports.** Each `Import` in `Table.imports` is lowered where its statement is, and writes
the bound name: its entry of the module's dict (`writeGlobal`) at module level, its cell
(`writeCell`) in a function.

| Statement | Lowering | Binds |
|---|---|---|
| `import a` | `importModule "a"` | `a` |
| `import a.b.c` | `importModule "a.b.c"`, then `importModule "a"` | `a`, to the second result |
| `import a.b as c` | `importModule "a.b"` | `c` |
| `from a.b import x as y` | `importFrom "a.b" "x"` | `y` |
| `from . import x`, `import *` | **rejected** by the scope pass | |

`importFrom` runs once, at the import statement, and the bound value is a snapshot: a later
assignment to `a.b.x` does not change `y`. `a.b.f` after `import a.b` is two `py.attr` reads
on the module value.

### 6.2 `if`

```
    %9 : base.Bool = py.truthy(%8) ^propagate.0()
    branch(%9) ^then.0() ^else.0()
  then.0():
    …
    jump ^join.0()
  else.0():                -- the else body, or empty
    jump ^join.0()
  join.0():
```

`elif` is a nested `if` in the else branch. Truthiness is `py.truthy`, which raises, because
`__bool__` and `__len__` are arbitrary code.

**Conditions.** Every place Python tests a value for truth lowers the test to branches, as
CPython's `compiler_jump_if` does (`transCond`): `if`/`elif`, `while`, `x if c else y`,
`assert`, a comprehension's `if` and, once supported, a `match` guard. `not x` swaps the targets, `and`/`or`
branch on each operand, `x if c else y` branches on `c`, and a chained comparison branches on
each link. Any other test is `truthy` of its value. So `if (a and b) or c:` tests `a`,
`b` and `c` at most once each, while the value `(a and b) or c` tests `a` twice when it is
false, as in CPython.

### 6.3 Expressions

| Expression | Lowering |
|---|---|
| `1`, `1.5`, `"s"`, `b"s"`, `True`, `None` | `PyBuild.intLit` etc.: a `const` and its boxing operation |
| `...` | `py.ellipsisLit`, as CPython's `LOAD_CONST` |
| complex literal, t-string, a `str` literal with a lone surrogate (a `ConStringCp`, which a Lean `String` can't hold) | **rejected** |
| name | §5.1 |
| `a op b` | evaluate `a`, then `b`, then `py.add`/`sub`/`mult`/`matMult`/`div`/`floorDiv`/`mod`/`pow`/`lShift`/`rShift`/`bitAnd`/`bitOr`/`bitXor` |
| `-a`, `+a`, `~a`, `not a` | `py.uSub`, `py.uAdd`, `py.invert`, `py.not` |
| `~True`, `~False`, `~__debug__` | the `int` constants `-2`, `-1` and `-2`, as CPython 3.12's AST optimizer folds them, reading `__debug__` as `True` (§5.1). Its `DeprecationWarning` is issued while CPython compiles, so it writes no `__warningregistry__` into the program's module ("Warnings" in §13). CPython 3.14 no longer folds them: a move to another Python version must check this again |
| `a < b` (single comparison) | `py.lt`, …, `py.in`, `py.notIn`, `py.is`, `py.isNot` |
| `a < b < c` | evaluate `a`, `b`, then `%r = py.lt`. `truthy %r`, then branch: true evaluates `c` and compares `b` with `c`; false jumps to `join(%r)`. `b` is evaluated once |
| `a and b` / `a or b` | see the example below |
| `x if c else y` | `c` as a condition (§6.2). Each side jumps to `join(v)` |
| `f(…)` | see the calls paragraph below |
| `o.a` | `py.attr o "a"`. Inside a class, `a` is mangled, as in CPython (`self.__a` reads `_C__a`); a keyword argument name is not |
| `o[k]` | `py.getItem o k` |
| `o[i:j:s]` | `py.getSlice o i j s`, with `None` for an absent bound |
| `o[i:j, k]` (a slice inside a tuple) | `py.mkSlice i j None`, as CPython's `BUILD_SLICE`, then `k`, then `mkTuple`, then `py.getItem` |
| `(a, b)`, `[a, b]`, `{a, b}` | `py.mkTuple` / `mkList` / `mkSet` over the evaluated elements |
| `[a, *xs, b]`, `{a, *xs, b}` | as CPython: `mkList` (`mkSet`) of the elements before the first `*x`, then `listExtend` (`setUpdate`) for each `*x` and `listAppend` (`setAdd`) for each later element |
| `{1, 2, 3}` (only constants) | `py.constSet` of the constants: a set whose layout the semantics doesn't assume, since CPython's frozenset constant has another order when the module is loaded from its `.pyc`; a read that depends on the order stops with a gap. A display whose elements CPython folds into constants first (`{1 + 2, 9, 17}`) is rejected |
| `(a, *xs, b)` | the list display, then `listToTuple` |
| `{k: v, **d}` | as CPython: `py.mkDict k v …` for each run of pairs (keys and values interleaved, each key before its value), and `py.dictUpdate` for each `**d`, last one winning. The first run is the dict; a later run is built, then added by `dictUpdate` |
| a set of more than 30 elements, not all constants, a long dict run | as CPython (`STACK_USE_GUIDELINE`): a set starts empty and adds each element as it is evaluated (`setAdd`). A dict run is cut into chunks of 17 pairs; a chunk of more than 15 pairs starts empty and adds each pair (`dictSet`), and each later chunk is added by `dictUpdate`. So an unhashable key raises before the next element is evaluated |
| `'lit' % (a, b)` | as CPython 3.12's AST optimizer rewrites it (`optimize_format` in `Python/ast_opt.c`): when the left operand is a `str` constant, the right one a tuple display without `*`, every unit `%s`, `%r` or `%a` with a width and a precision of at most two digits, and the number of units the number of items, the f-string of the literals (`%%` as `%`) and of a field `{item!c:>W.P}` for each unit, so each item is formatted before the next one is evaluated. Otherwise the `%` stays. A left operand that CPython may fold into a `str` constant (`'%s' + '%s'`) is rejected; another constant, a `bytes` one included, keeps its `%`. The check rejects some operands that CPython doesn't fold into a `str`, such as `('a', 1)[-1]` (folded into `1`) or `'a' + 1` (not folded), so that it never misses a fold. A binary operator may give a `str` when one of its operands may. A subscript of a tuple display at a non-negative int literal in range may give a `str` when that item may, even if another item can't be folded. Any other subscript may give a `str` when the subscripted value has a `str` constant among its leaves. A move to another Python version must check this again |
| `f"a{x}b"` | as CPython's `FORMAT_VALUE` and `BUILD_STRING`: a total `py.strConcat` over `strLit` parts and fields, or the lone part itself. The join reads the string data of any subclass result and produces an exact `str` without calling user code. A field `{x!r:spec}` evaluates `x`, then `spec` (itself an f-string, `""` if absent), then applies `py.repr` (`py.str`, `py.ascii`), then `py.fmtValue x spec`. None of these looks up a builtin: CPython ignores `builtins.repr = …` here |
| `(x := e)` | evaluate `e`, write it to `x` (§5.1), and use the value `e`. In a comprehension, the target is the enclosing function's local, a `cell` only if a nested scope captures it (§6.8) |
| `lambda` | §5.3, as an expression |
| comprehensions | §6.8 |
| `yield`, `await`, a generator expression, a starred expression elsewhere | **rejected** |

**Short-circuit operators.** A join block takes the expression's value as its single
parameter. Expression temporaries are the only values the translator passes through block
parameters.

```
    %5 : base.Bool = py.truthy(%4) ^propagate.0()     -- a and b
    branch(%5) ^and.0() ^join.0(%4)
  and.0():
    …                                                -- %8 = b
    jump ^join.0(%8)
  join.0(%9 : py.Value):
```

**Calls.** Evaluate the callee, then the positional arguments left to right, then the
keyword arguments, as CPython does. `args` is the tuple display of the positional arguments.
A lone `*x`, as in `f(*x, k=v)`, is evaluated in place, but `py.argsTuple f x` makes it a
tuple after the keyword arguments, as `CALL_FUNCTION_EX` does: `f(*g(), k=h())` calls `h()`
before it iterates `g()`. `kwargs` is built as a dict display is, but each run of `k=v` pairs is
a total `py.mkKwargs`, as its keys are `strLit`s, and each `**x` is `py.dictMerge f d other`. Merging rejects duplicate keys, as a call must.
Then emit `py.call f args kwargs`. A method call `o.m(x)` is `py.attr`, then
`py.call`: binding the method is `attr`'s job. `kwargs` is always a fresh dict.

```
    %14 : py.Value = py.mkTuple(%12)
    %16 : py.Value = py.strLit("k")
    %17 : py.Value = py.mkKwargs(%16, %13)
    %18 : py.Value = py.call(%11, %14, %17) ^propagate.0()   -- f(x, k=y)
```

### 6.4 Loops

Every way out of a loop meets at one block, `done(k : py.Completion)`, whose completion says why
the loop ended: P4 of the canonical form (`docs/Dyn.md`, "Canonical form"). A contract's exit
clauses are asserted there, one per completion.

**`while c: B else: E`:**

```
    jump ^head.0()
  head.0():
    …                                    -- %4 = c, raising to ^raised.0()
    %5 : base.Bool = py.truthy(%4) ^raised.0()
    branch(%5) ^body.0() ^normal.0()
  body.0():                              -- exits += loop(brk.0, head.0, done.0)
    …                                    -- B, raising to ^raised.0()
    jump ^head.0()
  normal.0():
    %comp.0 : py.Completion = py.completionNormal
    jump ^done.0(%comp.0)
  brk.0():                               -- started only if targeted
    %comp.1 : py.Completion = py.completionBreak
    jump ^done.0(%comp.1)
  raised.0(%exc.0 : py.Value):
    %comp.2 : py.Completion = py.completionRaise(%exc.0)
    jump ^done.0(%comp.2)
  done.0(%comp.3 : py.Completion):
    py.Completion.case(%comp.3) ^else.0() ^ret.0() ^propagate.0() ^exit.0() ^unreachable.0()
  ret.0(%val.0 : py.Value):              -- the exit walk for `return v`, from outside the loop
    …
  unreachable.0():                       -- a `continue` jumps to the head, never to done
    unreachable
  else.0():                              -- E
    jump ^exit.0()
  exit.0():                              -- started only if targeted
```

**`for x in xs: B else: E`:**

```
    %9 : py.Value = py.getIter(%8) ^propagate.0()
    jump ^head.0()
  head.0():
    %10 : py.Value = py.next(%9) ^stop.0()                -- its own successor
    %11 : base.Unit = base.refSet[py.Value](%3, %10)       -- x = …
    …                                                    -- B, raising to ^raised.0()
    jump ^head.0()
  stop.0(%12 : py.Value):
    %13 : base.Bool = py.isStopIteration(%12)
    branch(%13) ^normal.0() ^raised.0(%12)               -- anything else is raised
  …                                                      -- normal, brk, raised, done, as above
```

- The guard, the target's assignment and the body raise to the loop's own `raised` block, so
  the loop's exceptions leave it through `done`. A `try` in the body sends the exceptions of
  its own body to its handlers first, and only what they raise again reaches `raised`.
- `done` dispatches the completion: a normal end goes to `else` (or `exit`), a `break` to
  `exit`, and a `continue` never gets there. A `return` and an exception carry on from outside
  the loop, as they would have at the loop statement: the `return` arm performs the exit walk
  for `return v` from the loop's position, and the `raise` arm goes to the handler in effect at
  the loop statement. In a module or class body, the `return` arm is `unreachable`.
- `py.next`'s `err` successor is `stop`, not `Frame.handler`. The translator emits that one
  instruction under `withHandler stop`. The loop's exhaustion edge and the body's exception
  edges are therefore different successors on different instructions, and neither can shadow
  the other.
- `B` runs with `loop(brk, head, done)` pushed onto the exits stack. `break` skips `else`, and
  `continue` goes to `head`.
- The canonicalization pass adds a preheader and a latch where the loop lacks them
  (`docs/Dyn.md`), so a `continue` and the end of the body reach the head through the latch.
- The break arm of `done` is `unreachable` when nothing targets `brk`, and its `return` arm
  when no exit walk of a `return` reaches `done`. A `finally` body in the loop has a return arm
  that walks to `done`, so `done` keeps its `return` arm then, even when the loop has no
  `return`. So the code after a loop is not lowered when no `break` leaves the loop and its
  `else` clause returns.

Each function records its loops in the attribute `py.loops`, one record per loop with its head
and its `done`: `#[py.loops = [{head = "head.0", done = "done.0"}]]`. A loop whose blocks the
builder drops, such as one in an `except` clause of a `try` whose body cannot raise, has no
record. `PyCanonical.runModule` reports an attribute that does not read as loop records, and
the check verifies each record. The check cannot see a missing record of a loop that the CFG does
not see as one, such as `while c: return x`, so a stage that places a contract on a loop must
fail when the loop has no record.

Each loop's head block carries the source range of its loop statement, and the canonicalization
pass keeps each head's label and annotation. So, in the module the translator returns, a later
stage finds the record of a source loop through the range of its head block. A module read back
from text carries, in each head block, its position in the Dyn text instead, so a later stage
can no longer find a Python loop through it. `PyTranslateTest` pins the ranges, before
and after the pass.

Loops are plain blocks. There is no transfer to the entry block, because `head` is always a
fresh block.

### 6.5 `break` and `continue`

These perform the exit walk (§4). Inside a `try` with a `finally` (or a `with`) inside the
loop, the walk reaches the `cleanup` entry first, so control goes to `fin(completionBreak)`
and the `finally` body runs before the loop exits; the dispatch after the `finally` body then
jumps to the loop's `brk` or its head. The scope pass reports one outside a loop (§5.1); a loop
does not count inside a nested `def` or `class`, or in its own `else`.

### 6.6 Closures

A nested `def` or `lambda` becomes a separate function of the module (§5.3). Its leading
parameters are the slots it captures, then its `defaults` and `kwdefaults` if it has defaults. The
captured slots are in `capturedVars` order: its free names, with a class body's `free_class` names
(§6.7), sorted by name, as CPython sorts `co_freevars`. The `mkClosure` (or `mkClosureWithDefaults`)
at the definition site passes the same slots in the same order. Each slot is the `py.CellObj` that
the scope binding the name made for it.

Capture emits no extra instructions. The inner function reads and writes the outer
function's own cell object, which gives `nonlocal` and late binding. `mkClosure` takes one
operand per element of its type argument, each a `py.CellObj` or a `base.Ref(py.Value)`, so
capturing a value is a type error. A `const @m.f` naming a
function the module does not define fails `Module.Raw.WF`.

### 6.7 Classes

`class C(B1, B2, k=v): body` lowers to

```
C = __build_class__(<closure of m.C.<body>>, "C", B1, B2, k=v)
```

The result of `__build_class__` is applied to the decorators, then written to `C`'s cell.
The bases and keywords are evaluated left to right after the body closure is created.
`__build_class__` is `py.qualifiedRef "builtins" "__build_class__"`. Its model calls the
body closure with the namespace `__prepare__` returns as the only positional argument.

`m.C.<body>` is an ordinary function. Its prologue binds `ns` from `args[0]`, and
`classNs` (§4) holds `ns`. In the body, names are mangled (§5.1) and:

| Kind of `x` | Write | Read |
|---|---|---|
| `local` | `py.setItem ns (strLit "x") v` | `getOptionalItem ns "x" (undef "x")`, `isDefined`, branch; if absent, the global read of §5.1 (`LOAD_NAME`) |
| `globalImplicit` | | the same as `local` |
| `globalExplicit` | `writeGlobal` | the global read of §5.1 |
| `free` | `cellSet` on the captured cell object (`nonlocal`) | `getOptionalItem ns`, then the captured cell object if absent (`LOAD_FROM_DICT_OR_DEREF`) |

- Methods are closures (§6.6). They never capture class-scope names. A name the body binds
  that a method reads from an enclosing function is `free_class` (`Uses.freeClass`): the body
  captures that function's cell object only to pass it on.
- The body returns `None`, or its `__class__` cell when it makes one (below).
- Before the first statement, the body stores `__module__` (a read of `__name__`) and
  `__qualname__`, sets up `__annotations__` if it holds an annotated assignment (§6.1), and
  stores `__doc__` if it starts with a docstring, as CPython 3.12 does (§9, Q9).
- The namespace is any mapping `__prepare__` returns, as `enum`'s is, so the body uses the
  mapping protocol, as CPython does (§9, Q10). A read is `getOptionalItem`, which calls
  `__getitem__` and treats a `KeyError` as absent. A write is `py.setItem`. `del x` is
  `py.delItem`, and any exception it raises becomes `NameError`, as `DELETE_NAME` does.

**Zero-argument `super()` and `__class__`.** The scope pass marks a class with
`needsClassCell` when a method loads `super` or `__class__`. Then the class body makes the
`__class__` cell, a `py.mkCell`, when it starts, and its methods capture it. At its end, the body
stores the cell as `__classcell__` in the namespace, as a value (`py.cellAsValue`), and returns
it, as CPython's does. The store goes where the name's binding says: the namespace, or a global or
an enclosing function's variable when the body declares `__classcell__` `global` or `nonlocal`.
`type.__new__` checks that a `__classcell__` in the namespace is a cell (CPython's `TypeError`
otherwise), puts the new class in it before a metaclass's own `mro()`, `__set_name__` and
`__init_subclass__` run, and removes the key from the class's own dict; the metaclass's namespace
keeps it. After the metaclass
returns a class, `__build_class__` checks the cell that the body returned: an empty cell raises
CPython's `RuntimeError` ("__class__ not set defining 'A' as <class 'A'>. Was __classcell__
propagated to type.__new__?"), and a cell that holds another object raises its `TypeError`. So
`__class__` is the undecorated class, as in CPython, under any metaclass. In a method, `__class__`
reads the cell, and `super()` is `super(__class__, p)`, `p` the first positional parameter.
`super().x` reads the cell, then `p`, as CPython's `LOAD_SUPER_ATTR` does. A bare `super()`
is a call in CPython, which checks `p` first, then the cell, and raises `RuntimeError`
("super(): arg[0] deleted", "super(): empty __class__ cell"); it is lowered in that order,
with those errors. In both forms, `py.requireSuperClass` then checks that the cell holds a
class, before the call `super(__class__, p)`. A cell that holds another value, e.g. after
`nonlocal __class__; __class__ = 5` in a method, raises CPython's `RuntimeError` ("super():
__class__ is not a type (int)"), where the call's own check would raise `TypeError`. CPython also
compiles `super().__class__`, and every `super().x` in a module whose symbol table names `super`
(`s = super`, or `global super` in any function), as such a call, and so does the translator.
Where CPython raises `RuntimeError` at run time, `super()` in a function with no positional
parameter, in a class body or outside a class, it is rejected. It is rejected too if the module
may rebind `super`, which CPython would then call with no arguments. A class nested in a method
has two `__class__` cells: its own, which its methods capture, and the method's, which its body
reads. A function in an inlined comprehension of a class body captures the cell of the innermost
comprehension around it that binds `__class__` itself, else the class's own cell; when the class
body has its own `__class__` there, the scope pass rejects the comprehension (§6.8). When the class
has no cell, because only functions in its comprehensions use `__class__` or `super()`, the
scope pass rejects the function, also in code that never runs, which the translator doesn't lower.
CPython's compiler fails on such a function, even in code that never runs, unless another
comprehension of the class body, before or after it, binds `__class__` and has a function that
captures it. `__class__` is then a cell of the class body, and CPython gives the function that
cell, not the cell of the binding comprehension, which makes a new cell each time it runs. The
class body doesn't store that cell as `__classcell__`, so `type.__new__` doesn't fill it, and in
`s426` the function's read of `__class__` raises NameError.

**`__classdict__`.** CPython 3.12 gives a class an implicit cell, as for `__class__`, when a
scope nested in it (a method, a lambda, a nested class body, a comprehension in the body), with
no other class body in between, reads `__classdict__` or declares it `nonlocal`, and neither that
scope nor a function in between binds the name or declares it `global`. The cell holds the
namespace during the body and the class's own dict after `type.__new__`. CPython 3.12 also gives
a class this cell when its body itself holds a `type` statement, or a function or class with type
parameters, even one that never runs, and `needsClassDict` marks these classes too (`p38`, `p56`).
A read of `__classdict__` or `__class__` inside a `type` statement or a type parameter's bound also
gives an enclosing class its cell. The scope pass doesn't look there, but it rejects every program
that holds one of them, whether it runs or not (§3).
When the scope pass marks a class with `needsClassDict`, the class body makes this cell too, a
`py.mkCell`, when it starts, puts the namespace in it after `__qualname__`, and the functions
defined in the body capture it. At its end, before `__classcell__`, the body stores the cell as
`__classdictcell__` in the namespace. `type.__new__` checks that a `__classdictcell__` is a cell
(CPython's `TypeError` otherwise), puts the class's own dict in it before a metaclass's own
`mro()` runs, and removes the key from the class's own dict. When a `__classcell__` is a cell and
the `__classdictcell__` is not, it stops with a gap: CPython has already put the class in the
`__class__` cell when it raises, so a method could see a class that was never finished.
A class whose namespace holds `__classcell__` or `__classdictcell__` and whose bases have no C3
order stops with a gap: CPython has already filled the cells then, so a method that the body saved
could reach a class whose C3 order failed, or its dict, which the model doesn't make yet.

The class's own dict in the cell is not its namespace, which no rule hands to Python code: writes
into CPython's type dict skip its type cache, and the namespace lacks some of its entries (a user
class's `__dict__` and `__weakref__` descriptors, and `__doc__`, `__module__` or a C type's
dunders in a class that a library piece made). So the cell holds a dict object of its own kind,
with no table: an instance of `dict` that names its class. For such a dict `h`, `h[k]` and
`k in h` read the class's namespace, with the checks of `C.__dict__[k]`, and hash `k` once, as
CPython does. Every other operation on it (`len`, iteration, `get`, `repr`, `==`, a write, `del`)
stops with a gap, and so does the trace when it renders one. A comprehension inlined into a class body that reads
`__classdict__`, or holds a function that does, is rejected ("a comprehension in a class body that
reads __classdict__ without binding it"), also in code that never runs, which the scope pass reads
and the translator doesn't lower. In CPython 3.12, such a comprehension never reads its
class's own dict: the compiler fails on most of them, and the others (`s412`) read another
variable named `__classdict__` (an enclosing function's or an enclosing class's cell), or
raise `NameError` or `UnboundLocalError`. A comprehension that
binds `__classdict__` itself, or sits in one that does, reads that variable, as in CPython. A read
of `__classdict__` that no class's cell resolves, e.g. in the body of a class that no class
encloses or in a function outside any class, is an ordinary name.

**Declared shapes.** Each class body's function states the class's declarations as
attributes (`docs/Dyn.md` §2), which `StrataPython/Dyn/Shape.lean` computes, for Pylate to
check the class's declared shape (`Pylate/doc/POMAD.md` §4.9) against what its code does.
They state what the source declares, before any decorator or metaclass runs, written as it
is written: no name is resolved, so a consumer such as Pylate must decide what `TypedDict`,
`ClassVar` or `int` denote, from the bindings it follows. Private names are
mangled, as the compiler does. All of a class's facts are on one function, its body's
`m.C.<body>`:

| Key | Value |
|---|---|
| `py.bases`, `py.keywords`, `py.decorators` | the bases, the class keywords (`[{name = "metaclass", value = E}, …]`, `**kw` with the name `unit`) and the decorators, top to bottom, if any |
| `py.fields` | always present, possibly empty, so that a function with `py.fields` is a class body: every annotated simple name of the body, outside nested `def`s and `class`es, in source order, `{name = "x", annotation = "T"}`, with `default = E` if it has a value. `annotation` is the annotation's text (below). One under a compound statement has `conditional = true`: it may not run. A name annotated twice is listed twice; in `__annotations__`, the last annotation wins. `py.fields` doesn't tell instance variables and class variables apart: `MAX: ClassVar[int] = 100` is an entry like `name: str`, and a consumer that needs to know reads the class's evaluated `__annotations__`, where `ClassVar[int]` is the real object |
| `py.slots` | each assignment statement to `__slots__` (`=`, `+=` or annotated), in source order, `{value = E}`, with `augmented = true` for `+=`, `unpacked = true` if it is one name of a tuple or list target, and `conditional = true` under a compound statement, if any; any other binding of `__slots__` is in `py.bindings` |
| `py.bindings` | every other binding of a name in the body, outside nested `def`s and `class`es, statement by statement in source order, if any; within a statement, its assignment expressions come first; those in a handler's exception type come just before its `except` binding. An assignment `x = E` is `{name = "x", value = E}`, with `augmented = true` for `x += E`, where `value` is the right operand, and `unpacked = true` for one name of a tuple or list target, where `value` is the whole right-hand side. Any other binding is `{name = "x", binding = K}`, `K` one of `"def"`, `"class"`, `"import"`, `"for"`, `"with"`, `"except"`, `"del"` and `":="`; `except … as x` is followed by a `"del"` of `x` after its handler, as CPython unbinds it there. `conditional = true` marks a binding that may not run: one under a compound statement, a `for` target, one in a handler's exception type, and an assignment expression in an operand of `and` or `or` after the first, in a branch of `a if c else b`, in a comparison of a chain after the first, or in an `assert` message. A field and an assignment statement to `__slots__` are in `py.fields` and `py.slots` instead. Names that the class statement binds itself (`__module__`, `__qualname__`, `__doc__` for a docstring, `__annotations__`, `__classcell__`, `__classdictcell__`) are not listed. An Enum's members, a `ctypes.Structure`'s `_fields_` and a Pydantic `model_config` are found here. The captures of a `match` and the name of a `type` alias are not listed. The translator rejects both statements, so the translation fails anyway |

A name the body declares `global` or `nonlocal` is bound outside the class, so no key states
it: not its bindings or its `__slots__` assignments.
The keys do not record their order relative to each other. So when a class body binds a
name under two keys, such as `x: int = 1` (a field) followed by `x = "s"` (a binding), the
attributes don't say which binding comes last.

An annotation is stated as its text, the text CPython 3.12's `ast.unparse` gives, with its
private names mangled as the compiler mangles them there: `x: __T` in `class C` gives
`"_C__T"`, so that the text names what CPython would look up (`Unparse.text`; it differs from
`ast.unparse` in two ways: a string literal keeps the unassigned code points, which Python escapes but `StrataPython/Dyn/Unparse.lean` doesn't know,
and a lone surrogate such as `"\ud800"` in an f-string's format specification, which
`ast.unparse` writes as it is and a Lean `String` can't hold, is written as its `\u` escape). The text is as written, not
resolved, and nothing checks that it agrees with the evaluated annotation: in a program that the
admission pass admits, it does, by that pass's rules (§11). They make every annotation a type
expression whose names each mean one value: a builtin's name that the module binds only as a
member of a class, if at all, or another name that the module's own scope binds exactly once, by
a statement of its body outside compound statements. No function
around the annotation binds the name, and neither does the class whose own body holds the
annotation. Nothing else writes the name's binding: no `global` statement, no `globals()`, and no
write from outside its module, such as `builtins.int = str`. The text then means the value of that
one binding (on a run where that binding hasn't run yet, a consumer treats the claim as
unchecked). Also, no attribute that the text reads (`typing.Optional`) is
assigned anywhere, in the module or from another one. Otherwise the text can differ from the
evaluated annotation, as for `x: f()`. Under
`from __future__ import annotations`, CPython instead stores each annotation's source text
unmangled; the translator rejects that import. A `py.fields` entry of a translated class has
`annotation` and no type: a type in `py.fields` is a trusted fact, and only PySpec models may
carry one.

**Declarations.** An annotation in a function body is never evaluated, as in CPython 3.12, so
no code holds it. Each one that the translator translates becomes a declaration, at its place:
after the target's parts, which CPython evaluates, and before the store if there is a value.
A declaration names its target the way the store names it:

| Annotation | Declaration |
|---|---|
| `n: T` for a local, or `(n): T` for a name declared `nonlocal` | `base.declareCell(cell, "T")` on the variable's machine cell, or `py.declareCell(cell, "T")` on its cell object (§5.1) |
| `o.x: T` | `py.declareAttr(o, "x", "T")` |
| `a[k]: T`, `a[i:j]: T` | `py.declareSubscript(a, k, "T")`, with the slice the store builds for a slice |
| `(n): T` for a name declared `global` | `py.declareGlobal("m", "n", "T")` |

A parenthesized `(m): T` whose `m` the function can't store into (an implicit global or a free
variable) gets none, and so do the annotations of code the translator skips (statements after a
`return`, `raise`, `break` or `continue` in the same body, §3), of code that no path reaches,
whose blocks the builder drops (an `except` clause of a `try` whose body can't raise), and of a
function translated as a stub (a generator, an async function, a coroutine, or one whose build
failed). Such an
annotation is not a claim of the translated program, and nothing checks it. The text is that of
`py.fields`, and its names are the module's: in `class A: Money = int` with
`self.limit: Money = 0` in `__init__`, `"Money"` is the global `Money`, not the class's. Passes
move a declaration (ref-to-reg puts a local's at each store), so its text must mean the same
wherever it sits. In a program that the admission pass admits, each name of the text means one
value (see above), so the text means the same everywhere. A
text that names a variable of its function or of an enclosing function (`T = str` then
`x: T = 0`) can't be resolved from the IR, and that pass rejects it. These are verification instructions (`docs/Dyn.md` §1, "Verification
instructions"): they have no run-time
effect, and ref-to-reg moves the `base.declareCell` of each cell that it promotes onto each value
stored into that cell, as a `base.declareValue` (§3 of `docs/Dyn.md`). Ref-to-reg keeps cell objects, so a `py.declareCell`
stays where it is.

A declaration is an untrusted claim of the program, never assumed. Its kinds are those of
`docs/Dyn.md` §1, "Verification instructions":

* `base.declareCell(cell, "T")`, `py.declareCell(cell, "T")` and `py.declareGlobal("m", "n", "T")`
  are whole-run claims. Every value stored into the variable, on every run of the program and
  wherever the annotation sits, has type T in every state of its life, or is the unbound marker
  that `del` stores (a `del` empties a cell object, and removes a global's entry from its module's
  dict, instead).
* `py.declareAttr(o, "x", "T")` is a when-run claim. On a run that reaches it, every value
  stored into attribute `x` of that object, at any time in that run, before or after the
  annotation, has type T in every state of its life.
* `base.declareValue(v, "T")`, which ref-to-reg leaves at each store of a declared local, is a
  when-run claim: v has type T in every state of its life, or v is the unbound marker
  (`k: str = "a"; del k` gives `declareValue(py.undef("k"), "str")`).
* `py.declareSubscript(a, k, "T")` is a when-run claim that only records the annotation.
  Python's typing gives an item annotation no meaning, and two keys may name one slot (`a[1]`
  and `a[-2]`), so a consumer treats it as unchecked.

A claim is about every store to its target anywhere in the program, also those in other forms:
`m.n = x` from another module and `globals()["n"] = x` for a global; `setattr`, `__dict__` and
`object.__setattr__` for an attribute; `f.__closure__[i].cell_contents = x` for a captured
variable, and `type.__new__`, which fills a class's `__class__` and `__classdict__` cells, for a
method's `__class__` and `__classdict__`. A consumer that can't find them all treats the claim as unchecked, never as holding.

A value comes into a function from outside unless the function creates it itself (a literal or a
display that it evaluates): a parameter, a call's result, a read of a global, an attribute, an
item or a captured variable, an iteration item and a caught exception all come from outside. A
value leaves the function when it is returned, stored into a global, an attribute, an item or a
container, captured by a closure, or passed to a call that the consumer doesn't follow. A claim
about a mutable value covers its life on both sides, so a consumer that sees one function can
rarely check it, and then treats it as unchecked, never as holding.

"Has type T in every state of its life" is meant deeply: the value, and every value that it
reaches through the structure of T (the items of a `list[…]`, the keys and the values of a
`dict[…, …]`, …), has its type in every state of that value's life. `Any` and `object` hold for
every value, and the descent stops there. A consumer treats a claim whose type is a recursive
alias as unchecked. A value of a union keeps one member of the union for
its whole life. This is what invariance means in Python's typing: in
`x = ["s"]; x.clear(); n: list[list[int]] = [x]`, the claim fails, because the life of `x`
includes `["s"]`. The rule for values from outside applies to every value that the claim
reaches: a display is new, but the values it holds may come from outside.

The claims differ from Python's typing rules in both directions, because Python's checkers
judge static types, not run-time states. They reject some programs whose claim holds: a
`g(xs: list[object])` that doesn't change its list, called with `ys: list[int] = [1]`. And with
`Any`, an unknown type or an unchecked function, they accept programs whose claim fails at run
time: in `def f(a: Any) -> None: n: list[int] = a; a.append("s")`, the list that `n` holds gets a `str`. The IR decides nothing about what a
consumer checks. For reference, Python's typing rules give a local's annotation to the whole
function, and an annotation `self.x: T` of a method, where `self` is its first parameter, to the
instance variable of the whole class; `py.declareAttr` doesn't say whether its object is
`self`.

A PySpec model's class body (`StrataPython/Dyn/PySpec/Module.lean`) also states
`py.initFields`: the fields that the model's stub `__init__` assigns, `{name, trustedType, in =
@…__init__}`, apart from `py.fields`, because no code states them (§12.10). A model's field
records carry `trustedType`, and a translated class's carry `annotation`, so that a trusted type
never shares a key with an annotation that nothing checks.

An expression `E` is a name or attribute chain as a string (`"typing.Optional"`),
`{name = E, args = [E, …]}` for a subscript, `{union = […]}` for `A | B | …` (the `|`
operator, also in a value), a list `[E, …]`, `{tuple = [E, …]}`,
`{call = E, args = [E, …], keywords = […]}`, `{op = "*", args = [E, E]}`
for another binary operator and `{op = "-", args = [E]}` for a unary one, a constant (a
boolean, an integer, a float, `unit` for `None`, `{str = "s"}`, `{ellipsis = unit}`), or
`{expr = "Lambda"}` for any other expression, by its `ast` class name.

### 6.8 Comprehensions

List, set and dict comprehensions follow Python 3.12 (PEP 709): they are inlined into the
enclosing function. No function is created. A comprehension is one operation, so that a later
stage reads it as a comprehension, not as a loop:

```
insn listComp (iterable : Value) (&each (out : ListAcc) (item : Value) : raising Unit) (^err (exc : Value)) : Value
insn compFor (iterable : Value) (&each (item : Value) : raising Unit) (^err (exc : Value)) : Unit
insn compIf (&cond : raising Bool) (&«then» : raising Unit) (^err (exc : Value)) : Unit
insn compAppend (out : ListAcc) (&elt : raising Value) (^err (exc : Value)) : Unit
```

`setComp` and `dictComp` are as `listComp`, with `SetAcc` and `DictAcc`; `compAdd` is as
`compAppend`, for a set; `compStore` takes a `key` and a `value` region, run in that order.

- `listComp` runs the first `for` clause: `iter(iterable)`, a new empty list, then `each` once
  per element. `out` is the list being built, and the operation returns it.
- `compFor` is a later `for` clause, its iterable evaluated by the enclosing region.
- `compIf` holds the `if`s after one `for` clause: `cond` tests them in order and returns
  whether all passed; `then` runs only if they did.
- `compAppend`, `compAdd` and `compStore` add the element their regions compute: CPython's
  `LIST_APPEND`, `SET_ADD` and `MAP_ADD`.
- The regions of one operation run in order, each in the state the one before it left, so the
  element sees a walrus in a filter, and the value a walrus in the key.
- A region cannot name an outer block, so it cannot reach `Frame.handler`. It returns
  `error e` instead, which its operation sends to its `err`. When it returns `ok`, its
  operation goes on.

`CompShape.check` checks the shape a reader relies on: each addition adds to the accumulator
of the nearest comprehension, once per element that passes the filters, and nothing else
touches an accumulator (rules S1 to S5 in `StrataPython/Dyn/CompShape.lean`). The
translator checks every function it builds. A function that breaks a rule is an internal
error, and becomes its stub (§3).

The translator is the only place that checks. A stage that reads a comprehension as a
comprehension, rather than as a loop, relies on rules S1 to S5, so it must run the check again on
the module it reads: no pass is proved to keep them. They currently hold after ref-to-reg, on
every golden of the corpus, which `StrataPythonTestExtra/DynRefToRegTest.lean` checks.

Whether these operations become a loop is the choice of each pipeline, not of the operations. A
pipeline that runs the program, such as execution, may run them as a loop. On the pipeline that
reaches the verifier, they are meant to reach Core as they are: the source of a comprehension
often has a length the verifier does not know, so a loop would run an unknown number of times,
and the verifier would need a loop invariant for it or a bound to unroll it to. A verifier is to
run the body once instead, on one arbitrary choice (below). That needs what this construct
gives: the source as an operand, the filters of each clause as a region of their own, and the
element as a region of its own.

The single run runs the body on one choice. With one `for` clause, a choice is an element of its
source. With several, a choice gives each iteration variable in turn a value from its clause's
source, evaluated at the values chosen before it. The single run gives facts about one choice
only. Each element of a `listComp` or `setComp` result is the element region's value for some
choice that passes the filters. For a `dictComp`, each key is the key region's value for some
such choice, but its value may come from a later choice whose key is only equal to it:
`{k: v for k, v in [(1, 'a'), (1.0, 'b')]}` is `{1: 'b'}`. The single run says nothing about the
result as a whole: its length, its order, or which duplicates a `setComp` or `dictComp` drops.
An encoding that assumes such a fact must justify it separately.

The comprehension may raise wherever a region raises for some choice, and wherever evaluating a
source raises: its `iter()` and each `__next__`, including the source of an inner clause, which
is evaluated once for each choice of the clauses before it. This over-approximates: CPython
raises the exception of the first choice that raises, in source order. A `setComp` or `dictComp`
may also raise when `__eq__` compares an element with an earlier one of the same hash, which no
single run sees. So the encoding must let each addition raise, unless hashing and equality are
known to be total and free of effects for the elements: for keys whose type is exactly `int`,
`str`, `bool`, `float` or `NoneType` (not a subclass), and for keys of type exactly `tuple` whose
parts are such keys, nested to a small known depth, such as a depth fixed by a declared type
that the pipeline checks, like `tuple[int, tuple[str, bool]]`. Comparing two equal tuples nested very deeply raises
`RecursionError`, so for any other tuple key the encoding must let each addition raise.

The single run is sound only while rules S1 to S5 hold, and only for a comprehension that writes
no state that outlives one choice. Rules S1 to S5 constrain only the accumulator and how the
operations nest, so currently nothing checks the second condition. A walrus writes a variable of
the enclosing scope, as in `[y for x in xs if (y := x * 10)]`, and so do an attribute or
subscript target, as in `[o.a for o.a in xs]`, and a call with an effect, in a region or in the
source's iterator. Consuming a source that is an iterator, such as the
result of `iter()`, `zip()` or a generator, is a write outside too: after `ys = [x for x in it]`,
`it` is exhausted. The cells of the iteration variables count as well, unless, in every choice,
each read of an iteration variable follows that choice's own write of it, and no closure captures
it. A filter that reads a later clause's variable sees the value that an earlier choice left,
as in `[x for x in xs if x == 0 or y for y in ys]`, and a closure that captures an iteration
variable sees its last value, as in `[(x, lambda: x) for x in xs]`. The stage that lowers these
operations to Core must not use the single run for such a comprehension.

`[e for x in xs if c for y in ys]` lowers to:

1. Evaluate `xs` in the enclosing scope, under the enclosing handler.
2. One cell per iteration variable (`x`, `y`): `refNew (undef "x")`, or `py.mkCell` for a
   variable that a closure made in the comprehension captures. These cells belong to
   the comprehension. Inside it they shadow the enclosing scope's names, and they are not
   in `Frame.locals` afterwards. There is one cell per variable per evaluation, so closures
   created in the comprehension share it, as in CPython, and a filter that reads the variable
   of a later clause sees the value that clause left, or raises `UnboundLocalError` before it
   first runs.
3. `listComp xs ^err(H)`, `H` the enclosing handler. Its `each(out, item)` region, with its own
   `propagate` handler:
   - writes `item` to `x`'s cell (or assigns a tuple, attribute or subscript target);
   - for `if c`: a `compIf` whose `cond` region lowers `c` as a condition (§6.2), returning
     `true` or `false`, and whose `then` region holds the rest;
   - for `for y in ys`: evaluates `ys`, then a `compFor` whose region does the same for `y`;
   - innermost: `compAppend out` with `e` in its `elt` region (`compAdd`; `compStore` with the
     key, then the value).
4. The expression's value is `listComp`'s result.

- No completion crosses a region boundary: a comprehension contains no `return`, `break` or
  `continue`.
- A walrus target is the enclosing function's local, which the region can see. It is a
  `cell` only if a nested scope captures it. At module level it is a global.
- A `lambda` or generator expression inside the comprehension is a child of the enclosing
  scope: in `f`, its `__qualname__` is `f.<locals>.<lambda>`.
- In a class body, a free name inside the comprehension skips the class dict and resolves
  as in the scope enclosing the class. The outermost iterable is evaluated by the class
  body and sees the class's names.

The scope pass rejects three shapes, in which CPython 3.12 passes a cell into or out of a
comprehension in a way that the translation doesn't model:
- A comprehension binds, as a cell, a name that the scope it runs in has as a free variable.
  CPython puts the comprehension's cell into the scope's free slot, and the slot keeps it after
  the comprehension. In `def f(): before = x; fs = [lambda: x for x in range(3)]; return x`,
  with `x = 0` in the enclosing function, `f` returns 2. In a class body, CPython crashes. The
  message is "binding the free variable 'x' as a cell in a comprehension in which a nested scope
  captures 'x'".
- A class-body comprehension binds a cell `x` while a method or another nested scope reads the
  enclosing function's `x`. CPython closes the method over the class body's cell, which is empty,
  so the method raises `NameError`. The message is "binding 'x' as a cell in a class-body
  comprehension while a nested scope reads the enclosing function's 'x'".
- A class-body comprehension reads `__class__`, itself or in a scope nested in it, and the class
  body has its own `__class__`: a cell that an earlier comprehension of the body binds, or a free
  variable of the class body. When the comprehension reads `__class__` itself, CPython reads that
  variable, where the translation drops `__class__` from the comprehension and reads a global.
  When only a scope nested in the comprehension reads `__class__`, CPython gives that scope the
  class's cell, and the scope pass still rejects the comprehension (`s425`). The message is
  "reading '__class__' in a class-body comprehension whose class body has its own '__class__'".
  When the class body has no `__class__` of its own, a scope nested in a class-body comprehension
  that reads `__class__`, or `super`, gets the class's `__class__` cell, as in CPython, or is
  rejected when the class has no cell (§6.7).

These checks also reject some programs on which CPython and the translation agree, e.g. a
function that reads its free `x` only before the comprehension that rebinds it (`cc18`), or two
comprehensions in one class body, the second one's `lambda` reading `x` (`cc26`).
The corpus programs `cc10` to `cc16`, `cc18`, `cc20` to `cc26`, `cc32` and `s425` pin the
rejections.
`cc28` and `cc29` pin scopes nested in class-body comprehensions that read the class's
`__class__` cell, and `cc33` class-body comprehensions whose `__class__` is not the class's cell,
which the scope pass accepts.

Generator expressions keep their own scope. They and generator functions (any `yield` the
function evaluates, which the scope pass records in `Scope.generator`) are **rejected**. The planned route is an opaque `py.mkGenerator` over a lifted function (§8).

### 6.9 Rejected outright

`async def`, `await`, `async for`, `async with`, `match`, `try`/`except*`, `type` aliases
and PEP 695 type parameters, `yield` and `yield from`, relative imports, and `import *`. An
`await` or an async list, set or dict comprehension in an annotation of a function body that
runs in the function's own frame (not in a `lambda`'s body, and not in a generator expression
other than its first iterable) makes CPython 3.12's function a coroutine, though CPython never
evaluates the annotation; the scope pass records it in
`Scope.coroutine`, and the function is a stub.
Each is rejected as §3 describes. Separately, the admission pass
(`StrataPython/Admission.lean`) rejects what PyHard leaves out by design, `import *` among them,
and by default what nothing models yet. It is meant to run before translation; nothing calls it
yet.

### 6.10 Facts from the admission pass

The admission pass (`StrataPython/Admission.lean`) hands the translator facts about each module
of an admitted program (`Admission.Verdict.facts`, `StrataPython/Admission/Facts.lean`), and
`translate` copies them into attributes. The function attributes are printed with the module;
the instruction attributes are not. Besides `py.admission`, the facts are hints, which their keys
name: PyLate v0 finds them, and nothing proves that its analysis covers CPython 3.12's runs. So a
later stage checks a hint before it relies on it.

| Key | Where | Value |
|---|---|---|
| `py.admission` | the module body's function, for every module of an admitted program | `{checked = [{rule}, …], unchecked = [{rule, reason}, …], models = […], trustingModels = […]}`: the verdict on the analysis-based rules. No rule that only PyLate v0 decides is checked (`Admission.hintReason`). Only `model-special-methods` and `model-callbacks` can be checked. `models` lists the PySpec model modules that the pass reads, sorted, and is empty when it reads none: the verdict holds only for their declarations (below). The pass reads no model of a CPython module other than `sys` and `json` (`Admission.readsModelOf`). `trustingModels`, present only for a module that a model value may reach, lists the kinds of the trusted assumptions about PySpec models (`Admission.modelTrustKinds`, below) on which the whole verdict rests |
| `py.hints.assumes` | the module body's function | `{obligations = [{kind, start, stop, detail}, …], annotations = [f, …]}`: `start` and `stop` are byte offsets of the obligation's site. Every hint of the module holds only if what each obligation's kind asks holds at its site (`Admission.checkableKinds` says what that is), and, for calls of the functions in `annotations` (those that PyLate v0 also analyses from their parameter annotations alone), only if the arguments meet the annotations |
| `py.hint.tags` | the instruction that defines an expression's value | the classes the value may have, sorted, as PyLate v0's tags (`Tag.render`): a builtin class by its name, such as `int` (an int that is not a bool, of class `int` itself) or `str`; `none`, `func` (a function), `type` (a class), `gen` (a generator or a builtin iterator), `NotImplemented`; and `obj:C`, an instance of class `C` itself, not of a subclass, which rests on the trusted assumption *Outside code* below (item 4): outside code gets instances of a program class, or of a subclass of one, only from the program |
| `py.hint.mro` | a class body's function | the class's run-time MRO as PyLate v0 computes it, as names: `["Movie", "dict", "object"]` for a TypedDict |

The hints come only from a module that PyLate v0 analysed within its
budget, with no site without states, no unanalysed function and a state at every statement that
CPython may run, that no other module of the program imports, that no model value may reach (its
verdict lists `model-special-methods` as unchecked), and whose obligations are all of the kinds
in `Admission.checkableKinds`, or policy aborts. An expression
gets tags only at a PyLate v0 site of a call, an attribute, a subscript, a binary or unary
operator or a comparison, and only if its value has a known, non-empty set of tags. The instruction must be in the block where the expression ends and carry
the expression's range, so a value that is a block parameter, such as that of `x and y`, gets
none. Nor does a value in a loop invariant's contract region or in an old region (§6.11): those
regions compute the expression at the loop's head or in the state at the function's entry, not
where PyLate v0 found the hint. No hint means that nothing is known.

PyLate v0 runs within a budget of one million charged steps
(`StrataPython.Admission.PyLateV0.defaultBudget`), about 1.5 times what the largest corpus program
needs (`StrataPython/Admission/PyLateV0/corpus/generated/comp.py`). A larger module, e.g. that
program's functions and their calls twice, spends the budget. PyLate v0 analyses the module's
statements first, then each root function in turn. A finding of the module's statements, or of a
root function, that PyLate v0 finished before the budget ran out still rejects the module, e.g. a
`mutation-during-iteration` in the module's statements when a later root function spends the budget.
Nothing of the part in which the budget ran out counts, the module's statements included. Without
such a finding, every analysis-based rule of the module is unchecked (`model-special-methods` and
`model-callbacks` only when a model value may reach the module, below), and the module has no hints.
A step costs one more per 64 cells and names of the state it runs on, and one more per 64 frames of
the call stack, since its work grows with both. A step that works on several objects, e.g. a store
into a value that may be one of many dicts, may go over the whole state for each of them, so it
costs one more per 64 cells and names for each one beyond the first (`spendPasses`), and it skips
that work when the budget can't pay for it. The budget bounds the number of charged steps, not the
pass's time: a step doesn't count every cost of its work, e.g. the size of the values that it works
on, such as a value that may be any of a thousand dicts, so one step can take long. A chain of 4000
nested calls spends the budget in about 10 s, and 2^18 calls of one function, each in its own
context, in about 5 s. The budget applies to each module, so a program of N modules may take up to N
times as many steps, and there is no wall-clock limit: the budget counts steps, so the result is the
same on every run.

PyLate v0 builds each parameter of a root function as exactly its annotated class, and gives each
parameter, and each object inside one, a location of its own. So it files an obligation when a
parameter, or a value inside one, may be of a subclass (`param-exact-class`), since a subclass that
overrides a method would run code that the analysis never saw, and when two of them, also inside one
parameter, may be the same object (`param-alias`). No stage checks either. Under an obligation of
either kind (`Admission.rootParameterKinds`), every analysis-based rule of the module is unchecked
(`model-special-methods` and `model-callbacks` only when a model value may reach the module, below),
and the module has no hints.

PyLate v0 analyses each module on its own, and only a module that its reader accepts
(`PyLateV0.lowerModule`). The reader refuses every `import` statement. It accepts a `from` import
only if the import is absolute, binds no alias, isn't `*`, and names `dataclass` of `dataclasses`,
or names of `typing` among `TypedDict`, `Optional`, `List`, `Dict`, `Set`, `Tuple`, `Union`,
`Literal`, `Annotated`, `Required`, `NotRequired`, `ReadOnly`, `Any`, `Never` and `NoReturn`
(`PyLateV0.typingWhitelist`; the pass itself rejects `ReadOnly`, which CPython 3.12's `typing`
lacks). So a module that imports a PySpec library, or any other module, gets no PyLate v0 findings
and no hints: every analysis-based rule of the module except `model-special-methods` and
`model-callbacks` is unchecked, with the reader's refusal as the reason, e.g. "PyLate v0 doesn't
analyse the module: import". The pass's other checks still run on the module. For example, PyLate
v0 finds that the loop of `s51_pylate_reads_module` certainly changes its dict's keys, which rejects
the program, but the same program with `import lib` (`a176_pylate_declines_import`) is admitted,
with `mutation-during-iteration` unchecked.

#### The trusted assumptions of an admitted verdict

An admitted verdict rests on the assumptions below, which no stage checks. This is their one list:
every other place that states one of them repeats its wording here, or links here.

1. *No `-O`.* The program runs without `python -O` or `-OO` and without `PYTHONOPTIMIZE`.
   These make CPython skip every `assert` statement, condition included, but the translator
   lowers every assert (§6.1). For example, the IR calls `f` in `assert f()`, but CPython under
   `python -O` doesn't. They also make `__debug__` `False`, but the translator lowers every read of
   `__debug__` to `True` (§5.1).
2. *Frames.* Outside code calls a root function, or imports a program module, with at most 97
   Python frames and at most 94 C recursion levels below it. The Python frames include importlib's.
   The C levels are those beyond running the program's module as a script. They count 5 levels per
   import for importlib, 2 per call from C into Python, and 3 for `exec` or `eval`. These
   numbers are measured on CPython 3.12.15, the runtime that the package tests against. The Python
   semantics relies on this bound. It must charge every native function and module at least
   CPython's count of Python frames, at call time and at import time. It must also count the
   frames from the program's start. CPython's recursion limit of 1,000 counts the caller's frames
   too, and the bounds above cover them.
3. *`id`.* No later stage decides `id(a) == id(b)` from object identity or lifetimes. The pass
   admits `id(x)` only as a positional argument of `print`, and as an operand of `==` or `!=`
   whose other side is another `id(...)` (EQHS-2). The IR gives `id` no semantics of its own: its
   value is opaque. So no later stage folds `id(a) == id(b)` to True or to False. It doesn't read
   the comparison as `a is b`, and it doesn't assume distinct ids for objects whose lifetimes
   don't overlap: `id([]) == id([])` is True in CPython 3.12.
4. *Outside code.* Outside code starts the program's code only by an import of a program module or
   by a call of a root function with values of its annotated types, runs no code in the program's
   thread while the program's code runs, and changes nothing that the program reads. Outside code is
   everything that runs outside the program's own calls: the code that calls a root function,
   whatever else that code calls, and code that outside code defines, wherever it runs, e.g. the
   `write` method of an object that it puts in `sys.stdout`. A root function is a function that a
   module defines at its top level and whose positional parameters all have annotations; PyLate v0
   lists them in `annotations` when it analyses the module, and starts from their annotations. A
   function that a module binds at its top level but defines elsewhere, e.g. inside another
   function, as `inner` in `h = make()`, is not a root function, and outside code doesn't call it.
   No outside code runs in the program's thread while the program's code runs: no trace function,
   signal handler, finalizer or asynchronous exception. Code in other threads may run then if it
   starts no program code and changes nothing that the program reads, in the sense below. Outside
   code calls a root function only with values of its annotated types, and it calls no other
   function of the program and no program class. It also doesn't use an instance of a program class
   in a way that runs the class's methods, such as an operator, a subscript, a property read, a
   truth test, `len()`, `str()`, `repr()`, hashing it as a dict key or a set member, iteration or a
   `with` statement. It may pass such an instance back to a root function, and it may read the other
   values that a root function returns, such as an int or a list. The values that it passes are the
   program's own objects, instances of the classes of the PySpec models that the pass reads (§11),
   and values whose class is exactly one of the builtin classes in the pass's table of types
   (`Admission.baseTypeSet`) and whose use runs no outside code: no generator, iterator or wrapper
   of an outside function, such as `map`, `filter`, `zip`, `functools.partial` or a bound method.
   Such a builtin value has no instance attributes but those that the table lists for its class, and
   every value that it holds, at any depth (a container's elements, a view's dict, an exception's
   args and attributes), is again one of these three kinds of value. A value whose class is `type`
   is one of the builtin classes in the table or a class of the program. So the trust doesn't cover
   a value of another builtin class, e.g. a `slice` or a `memoryview`, an instance of a subclass
   that outside code defines, a class that outside code defines, an exception with an attribute of
   its own, a callback, or an object of another outside class with special methods, also inside a
   container, e.g. one that outside code passes to a parameter annotated `Callable` or `object`.
   Outside code gets instances of a program class, or of a subclass of one, only from the program.
   Finally, it changes nothing that the program reads: the program's run is the same as in some run,
   or as the beginning of one, that meets the rest of this list and the other sentences of this
   item, and in which outside code does only the following, from one thread, while no program code
   runs. It imports a program module, a module of the library, or `pyhard` (§12.9). It calls a root
   function with values of the kinds above. It calls a function or method that a model declares,
   with arguments that are values of the kinds above and of their declared types at every depth, in
   a state where the call's requires clauses hold, and the call changes nothing that the program's
   code made or that outside code passed to the program, also inside another value, other than
   objects that the library made. Otherwise it makes no instance of a model class and changes no
   setting of the process, such as the locale. It changes only objects that it made itself, not by a
   call of the library, and that it hasn't passed to the program or the library. The program's run
   is the result or exception of each operation that its code runs, in order, the text that it
   writes to `sys.stdout`, and each value that a contract, a model's included, reads where the IR
   checks or assumes it. It also includes what the library sends out of the process for each of the
   program's model calls, such as a request to AWS or text that it writes to `sys.stdout`, other
   than what it logs or writes to `sys.stderr`. Objects of the two runs correspond one to one, each
   to one of the same class, but `id` values may differ (item 3). For example, if `f(xs)` stores
   `xs` in an instance `b` that it returns, outside code doesn't run `xs[0] = slice(1, 2)` before it
   calls `first(b)`: no such run gives `first` a slice from `b.items`, since `f` takes only a
   `list[int]`. With `xs[0] = 7` instead, the program's run is the same as after `f([7])`, unless
   something read `xs[0]` before the write. After `locale.setlocale(locale.LC_ALL, "de_DE.UTF-8")`
   in outside code, `f"{x:n}"` gives `1.234.567`, which no such run gives. Outside code may still
   print, set up logging, change its own data, and run `rows.sort()` after `rows = m.load()` when no
   object of the program holds that list. It writes or deletes no attribute of the program's
   modules, classes or functions, of the `builtins` module, or of a module that the program imports,
   by any means: an assignment, `setattr`, `delattr`, or a write to a `__dict__` or to `vars()`. It
   calls no function of `sys` that changes a limit or a hook, such as `sys.set_int_max_str_digits`
   or `sys.settrace`, and it sets an attribute of `sys` only to a builtin object whose use doesn't
   fail, e.g. `sys.stdout` to an open file. Every module that the program imports is CPython 3.12's
   own, a program module, or the library that its PySpec declarations describe: outside code may
   extend `sys.path` so that the program's modules are found, but not so that one of the program's
   imports loads another module, through `sys.path`, `sys.modules` or an import hook. For example,
   if outside code calls `helper("a")` for `def helper(v): return v * 2`, which isn't a root
   function, the hint that `v * 2` is an int is wrong. And if outside code runs `builtins.len = str`
   before it calls a root function, `len([1, 2])` gives a str there. `model-special-methods` doesn't
   rest on the part of this trust that says which code outside code calls (below).
5. `library-runs-no-program-code`: a library that the program calls runs no program code (§12.9,
   *The library runs no program code*). The rule `model-callbacks` checks one half of it (§11). At a
   model call that the rules resolve, an argument other than a constant or a display of constants is
   admitted only where the IR's requires clause tests it: any argument at a scalar parameter, e.g.
   of `int`, `str` or a model class; and at a schema-closed parameter, e.g. of `List[str]` or a
   TypedDict of `str` members, a display whose parts are admitted at their types, where a TypedDict
   position takes only a dict display with literal, declared keys, or the name of a list or a dict
   of scalars that a function binds once to a display, or of a dict that it binds once to a dict
   comprehension, and that it writes only in statements before the call's own, outside the loops
   around it, and reads elsewhere only by pure reads. A name bound once to a dict comprehension
   passes only at a parameter whose every part with type arguments is a mapping, e.g.
   `Optional[Dict[str, bool]]` but not `Union[List[str], Dict[str, bool]]`. Inside the call, the
   name may stand only as an argument, a keyword argument's value or an element of a display
   argument; any other occurrence there counts as a read elsewhere. A write into a value that the
   models give, a mutating call on one, also through its builtin class, e.g. `list.append(xs, v)`,
   and `x += v` take only constants and displays of constants, and so does an item store's key. A
   `for`, `with` or comprehension target that writes into such a value is rejected. A value counts
   as one when it holds a model call, whatever the call's declared result: an `int` may be an
   instance of a library subclass that takes attributes. So does a value bound to a name by a
   binding whose value holds a model call or a read of such a name, also through a subscript or an
   attribute, e.g. `y = x`, `n = c.nxt` or `x += lib.count()`: a library subclass of a declared
   builtin may add a reflected method. The rule reads a name's bindings in any order, so each line
   of `total += lib.count(); total += lib.count()` is rejected even when `count` gives an `int`, and
   so is one such line alone. In a module
   that a model value may reach, a `setattr` call with a starred argument among its first three is
   rejected, whatever its receiver. A call or a write that the rules don't resolve falls to the
   analysis-based rule `model-callbacks`, which is unchecked in every module that a model value may
   reach. The other half stays a trust: a library that the program calls runs no program code
   through an object that it receives or holds, neither a method of the object's class nor a
   callable stored in the object. Examples are `__index__` or `__str__` of a program subclass of
   `str` that the program passes at a `str` parameter, and a function that the program stores in an
   attribute of such an object after the call. The checked half rests on the class rules: a program
   subclass of `int`, `float`, `complex`, `bool` or a model class and every use of `bytes` and
   `bytearray` are rejected, and a program class whose MRO holds a builtin class other than `object`
   or a model class has no `__call__` from a program class (`mro-bypass`), so a value at a scalar
   parameter can't be called as program code.
6. *(L)*, owned by the Dyn-to-Core lowering: every IR operation, with the calls it makes
   implicitly, must reach StrataCore either as an over-approximation of every CPython behaviour it
   can have, or as an assertion that always fails (§11, Coverage, says what the behaviour covers).
7. *(F)*, owned by every stage whose correctness is stated against the semantics: no stage may
   treat a gap of the semantics as a run that stops, or as an operation with any result, exception
   or write after which the run goes on (§11, Coverage, says what a stage must do at a gap).
8. `faithful-models`: a PySpec model describes its library faithfully, as §11 ("The admission
   rule for PySpec models") details: its modules' names, its classes' members, MROs and
   metaclasses, and the library's subclasses that it doesn't declare. The MRO that it gives a
   model class, restricted to the classes that it names, is the library's MRO restricted to the
   same classes. No value that the library returns, raises, or stores in an object that it hands
   out reaches a module object through any chain of attribute reads, items or iteration,
   including an exception's `__context__` and `__cause__`.
9. `library-finalizers`: a library class's finalizer has no effect that the program can observe.
10. `model-element-types`: §12.9's *Model values* and *Model returns*. Each part that the library
    made of a value that a model function or method returns, or that a model field holds, at any
    depth, has the type declared at its position, by `isinstance`, with the return test's
    promotions (§12.3), e.g. an `int` where a `float` is declared, except where the type is `Any`,
    a type variable or a lazy type. A part that the program wrote keeps the type that the program
    gave it. A part that is an instance of a library subclass of its declared builtin type `T`
    overrides none of the members and special methods that the admission rules admit on `T`.
    CPython 3.12's `enum.IntFlag` breaks this (`~` of a flag gives a flag, not `-x - 1`), and so
    do `enum.IntEnum` and `enum.StrEnum`, whose `repr` differs from that of `int` and `str`
    (`a160_model_int_subclass`).
11. *No warning errors at compile time.* No warning filter turns a warning into an error when
    CPython compiles a program module, including the compile whose `.pyc` a later run reuses.
    Under `-W error` or `PYTHONWARNINGS=error`, CPython doesn't fold `~True` (§6.3), whose `~`
    then raises `DeprecationWarning` at run time, and `x = "\d"` is a `SyntaxError`.
12. *No standard module on `PYTHONPATH`.* No entry of `PYTHONPATH` holds a module named like a
    standard module that the parse step imports, as for CPython itself under the same
    `PYTHONPATH`. Apart from the entries of `PYTHONPATH`, the parse step imports nothing from the
    current directory: it runs Python with `-P` and drops the empty entries of `PYTHONPATH`.
13. *The Ion C writer writes an int alone and in a tree with the same bytes.* The parse step writes
    each int of `2**63` or more alone with the `amazon.ion` C extension's writer and with the
    pure-Python writer, and writes the whole tree with the C writer only when the bytes agree for
    every such int (`pythonast.program_bytes`). The C writer's bytes for an int depend only on the
    int's decimal string and its byte length. `ParseStepTest` pins this for the C extension that
    the build uses: on a program with ints of 64 to 488 bits that the C writer writes right alone,
    the parse step uses the C writer, and its bytes are the pure-Python writer's.

*The trees that the pass checks.* The rules compare the positions of the AST's nodes, and the pass
trusts nothing about those positions: it rejects source texts whose positions the exporter gets
wrong, and checks that the ranges nest as the tree does. The exporter's positions are CPython's
(`Admission.sourceFormProblems`). Names, import aliases, parameters, `def` and `class` statements,
lambdas and comprehensions start at bytes of their own (`Admission.sharedStarts`). The ranges nest
as the tree does (`Admission.nestingProblem?`): every statement, expression and parameter, every
alias of an import that isn't zero-width, and every block of statements and `except` clause, lies by
its range in exactly the nodes that hold it in the tree; no node starts at or after the end of the
node that holds it; the statements of a block, and the parts of a compound statement other than
`match` (which the pass rejects) and of an `except` clause, lie in their order; and only an
expression statement's expression, a block's only statement and a tuple's only starred element have
the range of the node around them. No statement, expression, parameter, f-string part or import
alias has zero width, other than the call rewrite's `from … import` statement, its aliases and empty
`{}` displays. The check allows what CPython's parser gives: a decorator lies before the statement
that it decorates, and the string parts of an f-string may overlap its other parts, but none has
zero width. It also allows what the verify command's call rewrite adds. A zero-width empty `{}`
display, and a zero-width `from … import` statement, lie anywhere before the end of the node that
holds them, each at a byte where no other node starts. Such an import is a statement of the module
itself that comes, in the tree, before every statement that reads one of its names; each of its
aliases starts before every read of its name, at a byte where no statement, expression, block or
`except` clause ends, and lies, by its range, in exactly the blocks, `except` clauses, compound
statements, comprehensions, comprehensions' first iterables and lambda bodies that hold it; and the
pass doesn't count it as loading any module. The pass's verdict is about the tree that it is given,
which is also the tree that the later stages translate. That this tree means what the script means
is no assumption of the pass: a caller that rewrites the tree, e.g. PyHard's verify command, must
ensure it as its own trusted assumption.

Items 5 and 8 to 10 hold only for a program that uses PySpec models.

`py.admission` lists the kinds of items 5 and 8 to 10 under `trustingModels` for every module that a model
value may reach: every module that the program's imports connect, following each import in both
directions, to a module that imports a model module, to a module with code that outside code may
call with a model value (`Admission.mayGetModelValues`), or to a module with a bare `raise` outside
an `except` body (below). Such code is a top-level function with a parameter that may hold a model
value, any other function or `lambda` with a parameter, at any depth and methods included, or a
class with a base or a decorator, whose call may take arguments that no `def` of the program
declares, e.g. those of `Exception` or of a dataclass's `__init__`. Outside code may pass `lib.C()`
to a root function such as `def size(x: object)`, also when no program module imports `lib`. A
top-level function counts only when a parameter may hold a model value, since outside code calls
such a root function only with values of its annotated types. A function or `lambda` that isn't a
top-level function counts whenever it has a parameter, so this doesn't rest on the part of item 4
that says which code outside code calls: even if outside code called a method of an object that the
program holds, or a closure that a root function returns, which item 4 excludes,
`model-special-methods` would stay unchecked (`a113_model_entry_points/closure_flag.py`). A
parameter may hold a model value unless its annotation is `None`, `bool`, a `Literal` whose values
are all `True`, `False` or `None`, or a `|` of these (`Admission.mayHoldModelValue`): a model class
may derive from `int`, for example, and a parameter without an annotation, such as a method's
`self`, or a `*args` or `**kwargs` parameter, may hold one. A bare `raise` outside an `except` body
of its own scope counts too: it raises again the exception that CPython handles when it runs the
`raise`, e.g. a `lib.Err` that outside code caught before it called the function
(`Admission.reraisesOutsideHandler`, `a157_model_bare_raise`). A model value may reach such a module
through a module that imports it, through one that it imports, or through a module that both import,
e.g. a list that one module fills and another reads
(`StrataPythonTest/Admission/admission_tests/a110_model_trust_reach`, `a111_model_shared_module`,
`a112_model_root_parameters` and `a113_model_entry_points`). The verdict lists
`model-special-methods` as unchecked for each such module. The verdict holds only for the PySpec
models that the pass reads, which `py.admission` lists under `models`. Without them, no value is a
model value, so no module lists the rule as unchecked for this reason. So a later stage uses only
model declarations that the pass reads, not only the same module names. This rests on the parameters,
the bare raises and the import graph seeing every path by which a model value reaches a module, and
the pass rejects each path without an import edge: a write to the builtins module or to a builtin
object, `sys.modules`, and an import by a computed name, by `__import__` or `importlib`
(`r132_model_path_builtins` to `r134_model_path_dynamic_import` in the same folder). No fact of the
admission pass states the type of a value that a model gives, or of its elements.

### 6.11 Loop invariants

A program states a loop invariant with a marker call right before the loop:

```python
from pyhard import loop_invariant

def double(n):
    total = 0
    i = 0
    loop_invariant(lambda: 0 <= i <= n)
    loop_invariant(lambda: total == 2 * i)
    while i < n:
        total += 2
        i += 1
    return total
```

Each `loop_invariant(lambda: P)` statement becomes a `base.loopInvariant` at the start of the
loop's head block (`docs/Dyn.md`), whose region is `P` as a condition. Several statements give
several instructions, in order. CPython calls `loop_invariant` once each time it reaches the loop
statement, and the call does nothing. So the translator emits no call: it emits a guard for each
marker statement, before the loop (see "The markers"). CPython never evaluates `P`, so the loop
runs at its normal speed.

**What an invariant means.** `P` holds each time control enters the head: for a `while` loop,
before each test of its condition; for a `for` loop, after the iterable is evaluated and before
each next element is taken. So at the head of a `for` loop the target holds the previous
element, or its value before the loop: with `k = -1` before `for k in range(3):`, the head sees
`k` equal to -1, 0, 1 and 2. An invariant holds only in runs whose call satisfied the function's
`requires` clauses. It is a proof aid: a verdict never reports an invariant as proved, and it
says nothing about whether the loop ends (partial correctness). A verifier forgets what the loop
may change, so an invariant must restate what the loop keeps, such as `len(xs) == n` for a list
that the loop doesn't resize; an invariant that is too weak for this is the most common reason a
proof fails.

**The markers.** `pyhard` (`Python/pyhard/pyhard.py`) defines `loop_invariant` and `OLD`.
Dropping the marker calls is faithful only when each call is a call of PyHard's `loop_invariant`.
The translator rejects each way to break this that it can see:

* a `pyhard` import other than one `from pyhard import …` of marker names, without `as`, at the
  module's top level, after nothing but a docstring and `from __future__` imports: so the names
  are bound before any marker call can run;
* any binding of a marker name in any scope, by any form that the scope pass knows (§5.1), and a
  `global` or `nonlocal` declaration of one;
* a marker call that isn't `loop_invariant(lambda: P)` with no other argument and a lambda with
  no parameters, a marker statement that isn't right before a `while` or `for` statement of the
  same statement list, a marker statement before a loop in a class body (CPython's lambda there
  skips the class namespace), and any other use of a marker name;
* a program module whose dotted name has a component `pyhard`, such as `pyhard`, `pkg.pyhard` or
  `pyhard.x`, whatever it contains, and a main script named `pyhard.py`, which `pydyn run`
  translates as `__main__`: defensive checks, since without the preload of §12.9 CPython could
  import such a module in place of PyHard's.

A marker name that the module doesn't import from `pyhard` is an ordinary name, and its calls are
ordinary calls. The import is an ordinary `py.importFrom("pyhard", name)`, and the Python
semantics has a model of `pyhard` (`StrataPython/Dyn/Sem/Modules/Pyhard.lean`) whose
`loop_invariant` and `OLD` are marker values: a fixed object per name, whose identity only is
defined; a verifier must show that no other operation on one is reached.

Other code can still change what `loop_invariant` holds where the translator can't see it: another
module can write `m.loop_invariant = print`, a write can go through `globals()`, an import of a
submodule `pkg.loop_invariant` binds the submodule in `pkg` over the marker that `pkg` imported,
and `sys.modules` can hold another `pyhard`. So for each marker statement, before the loop, the
translation reads `loop_invariant` as that statement's call reads it, and tests it with
`py.isMarker`:

```
      %loop_invariant.0 : py.Value = py.loadGlobal("m", "loop_invariant") ^propagate.0()
      %isMarker.0 : base.Bool = py.isMarker(%loop_invariant.0)
      branch(%isMarker.0) ^guarded.0() ^notMarker.0()
    notMarker.0():
      unreachable
    guarded.0():
      …                                       -- the next guard, then the loop
```

The read raises `NameError` where the call would. `py.isMarker` is the identity test, and every
stage after the translator, a pass included, reads it so: for any other value, the false branch
reaches `unreachable`, a fault, which a verifier must show is never reached; a fault is a failure,
not an assumption (`docs/Dyn.md`). On the machine, the test stops the run with a gap instead of
returning false, since the false branch stands for CPython's call of that other value, which the
semantics doesn't model. So such a run ends in a gap, as at any construct that the semantics leaves
out. No stage removes or redirects a guard's false branch, changes its `unreachable`, or merges two
guards' reads or tests, for any reason: neither the machine's rule, which never takes the false
branch, nor trace refinement, which lets a pass replace a run that reaches `unreachable`
(`docs/Dyn.md`), justifies it. A verifier relies on `unreachable` being a failure: one that
lowered it as `assume(false)` would drop exactly the runs in which CPython calls something else.
The false branch can't go on to the loop instead: CPython passes the lambda to the other callee,
which can write the cells of the locals that `P` reads, at once or later. Each marker statement
has its own guard, since each call reads the name again.

**What `P` may contain.** `P` is lowered with the translator's own expression lowering, into a
contract region, which applies no operation that writes. So it may contain only names,
literals, the arithmetic, unary and comparison operators (`is` and `in` included), `and`, `or`,
`not`, `a if c else b`, attributes, subscripts and slices, and calls of the builtins `len`,
`isinstance`, `all` and `any`. Each keeps CPython's meaning, and `P` holds when `if P:` at the
head would take its true branch, so a `__bool__` runs once for each operand that `and`, `or` or
`not` tests. A name is read as the loop's code reads it. An exception inside `P` makes the
invariant `false`. Anything else is rejected, among them other calls, displays, comprehensions,
lambdas, assignment expressions and f-strings. `len`, `isinstance`, `all`
and `any` can't be used in a module where some scope binds that name. A name that the lambda reads
as a global is rejected when the loop's function binds it, which happens when the function binds
it only in a list, set or dict comprehension: CPython 3.12 makes it a local of the function, while
the lambda reads the global. Another module can still rebind one of the four builtins' names in
this module, such as with `m.len = f`; then `P`'s `len` is still the builtin, where `if P:` would
call `f`. That changes only what a verifier checks, not what CPython runs: CPython never calls the
lambda, and an invariant is a proof aid that a verifier checks before it assumes it
(`docs/Dyn.md`).

`all(B for x in C if G)` and `any(…)` with one `for` clause are `py.allIn` and `py.anyIn`, and
`for k, v in d.items()`, `for k in d.keys()` and `for v in d.values()` are `py.allItems` and
`py.anyItems`, as in PySpec models (§12.4). They quantify over a container's storage, which
differs from CPython's `all` and `any` in three ways:

* over a `str`, a `range`, an iterator or any value that isn't a `list`, `tuple`, `set`,
  `frozenset` or `dict` (or a subclass), they raise `TypeError`, so the invariant is `false`;
* over a subclass that overrides `__iter__`, or a dict subclass that overrides `items`, `keys` or
  `values`, they read the storage, so the invariant means the storage reading;
* when `B` raises for some element, they raise, so the invariant is `false`, where CPython's `all`
  may stop earlier at a `False` and its `any` at a `True`: `any(1 // x > 0 for x in [1, 0])` is
  `True` in CPython.

**`OLD(e)`** reads `e` in the state at the function's entry, with `base.old`. As in PySpec
models (§12.4), the part read at entry is the largest subexpression around it that reads no name
outside its `OLD`s, and the same rule (`StrataPython/Dyn/OldSplit.lean`) splits both:
`len(OLD(xs)) == len(xs) + 1` reads `len(xs)` at entry, and `allocated == OLD(allocated) + 1`
reads `allocated + 1` there. A slice and a dict view are never a part read at entry, since neither
is an immutable scalar: `len(xs[OLD(a):])` reads `a` at entry, and in
`all(v > 0 for k, v in OLD(d).items())` the part is `d`. The part read at entry must give
an immutable scalar, or the invariant is `false`: so `OLD(xs) == xs` for a list `xs` is `false`.
Inside the part read at entry:

* a parameter is the value that the call bound to it, whatever the body assigned to it since:
  the old region binds the call's arguments again, once, with the function's binder, on the defaults
  that the function object passed. It runs in the state at the call, so it reads the
  `__kwdefaults__` dict as the call did, even after the body writes into it;
* a free variable is the content of its cell at the entry of the function that the loop is in;
* a global is read with `py.loadGlobal`, at entry;
* a quantifier's variable is the element, which may not exist at entry, such as a key that the
  loop adds; reading it there is then not well defined, and a verifier assumes nothing from it;
* a local that is not a parameter is rejected, since it has no value at entry.

`OLD` at module level, an `OLD` inside an `OLD`, and a comparison that has an `is` or `is not` and
an `OLD` anywhere in it are rejected. The last one is because the part read at entry is computed
again: in `OLD(p + 1) is q`, the old region computes `p + 1` anew, so `is` would compare `q` with
a second evaluation of `p + 1`, one that only the old region makes.

PySpec models read some of these constructs differently from `P` (§12.4), because PySpec reads a
model's clauses its own way:

* `x == None` is `py.is` in a model and `py.eq` in `P`;
* `isinstance(x, T)` resolves `T` to a class when a model is translated, and reads `T` inside the
  region in `P`, so `isinstance(OLD(x), int)` reads only `x` at entry in `P` and wholly at entry
  in a model;
* `x == "A" or x == "B"` and `x != "A"` have special forms in a model, and are CPython's `py.eq`
  chain and `py.notEq` in `P`;
* a model's clause reads a parameter with `py.argOf`, and `P` reads the cell of a local, or,
  inside `OLD`, the value that the function's binder (`py.bindArgs` or `py.bindArgsWithDefaults`)
  binds again;
* a model's `OLD` may read only state that the frame covers, and may not read a global;
  an invariant's `OLD` may read any parameter, free variable or global, since a loop invariant
  has no frame and is always checked before a verifier assumes it;
* `is` with an `OLD` part has no special rule in a model.

## 7. Exceptions, `finally` and `with`

### 7.1 `raise`

| Source | Lowering |
|---|---|
| `raise E` | `v = eval E`, `e = py.toException v`, then `jump ^handler(e)`. `toException` instantiates a class and raises `TypeError` for a non-exception, as CPython's `RAISE_VARARGS` does |
| `raise E from C` | `v = eval E`, `c = eval C`, `e = py.toException v`, `py.setCause e c`, then `jump ^handler(e)`. `setCause` instantiates a class too, sets `__suppress_context__`, and raises `TypeError` for a cause that is neither an exception nor `None` |
| bare `raise` inside an `except` body of the same function | `jump ^handler(exc)`, `exc` being the exception the innermost enclosing `except` body handles (`Ctx.handled`). Nested `try` statements in that body do not change it, because each handler restores the exception being handled when it ends. A `finally` body inside it is elsewhere (§7.2) |
| bare `raise` elsewhere | `e = py.handledExc`, then `jump ^handler(e)`. `handledExc` reads the exception being handled at run time (§7.2), which an `except` body in a caller may have set, and raises `RuntimeError` if there is none |

`raise` is a `jump`. A Python function raises by transferring to `Frame.handler`, which is a
block taking the exception. At the outermost level that block is `propagate.0`, which
returns `base.error`.

**`__context__`.** An exception that an operation raises itself while another is being
handled (§7.2) gets that one as its `__context__`, unless it is that one, as in CPython.
`py.toException` sets it too, because the `jump` of a `raise` cannot. An exception that comes
out of a callee keeps its `__context__`, and so does one that `py.handledExc` or the direct
jump of a bare `raise` raises again. `Py`'s module docstring gives the details.

### 7.2 `try`/`except`/`else`/`finally`

Write `S` for the exits stack and `H` for the handler in effect at the `try` statement.
Labels are allocated up front:

- `catch(exc)` and `unwind(exc)`, if there are `except` clauses, and `clear_i(exc)` for each
  clause `i` with `as e`;
- `fin(pending : py.Completion)`, `finRaise(exc)` and `superseded(exc)`, if there is a
  `finally`;
- `join`.

Let `H'` be `finRaise` if there is a `finally`, and `H` otherwise. Let `S'` be `S` with
`cleanup fin` pushed if there is a `finally`, and `S` otherwise.

| Part | Handler | Exits stack | Normal end |
|---|---|---|---|
| `try` body | `catch` if there are clauses, else `H'` | `S'` | `jump ^else()` if there is an `else`; otherwise as `else` would end |
| `catch(exc)`: `prev = py.pushExcInfo exc`, then the clause tests | `unwind` | `S'` | see the clause chain below |
| clause body `i` | `unwind`, or `clear_i` if `as e` | `S'` + `handler prev` | leave the handler, then `fin(completionNormal)` or `join` |
| `unwind(x)` | | | `py.popExcept prev`, then `jump ^H'(x)` |
| `else` body | `H'`. The `except` clauses do not cover it | `S'` | `fin(completionNormal)` or `join` |
| `finRaise(exc)` | | | `%c = completionRaise exc`, `jump ^fin(%c)` |
| `fin(pending)`: `prev = py.pushPending pending`, then the `finally` body, emitted once | `superseded` | `S` + `handler prev` | `py.popExcept prev`, then dispatch `pending` |
| `superseded(exc)` | | | `py.popExcept prev`, then `jump ^H(exc)` |

**The clause chain** in `catch(exc)`, for each clause `except T as e`: evaluate `T`,
`%m = py.excMatch exc T`, then `branch %m ^body_i() ^next_i()`. A bare `except:` jumps
straight to its body. If the last clause does not match, the chain ends with
`jump ^unwind(exc)`. In body `i`, `Ctx.handled` is `exc`, and `e` holds `exc`. `clear_i(x)`
unbinds `e`, then `jump ^unwind(x)`.

**The exception being handled** is run-time state, as in CPython. `py.pushExcInfo exc` makes
`exc` the exception being handled and returns the previous one, `prev`, as CPython's
`PUSH_EXC_INFO` does. Every way out of the handler restores `prev` with `py.popExcept`, as
CPython's `POP_EXCEPT` does: `unwind`, which every failure and an unmatched exception reach,
and *leaving the handler*, which is how a clause ends normally and how the exit walk passes its
`handler` entry. Leaving the handler is `py.popExcept prev`, then unbinding `e` if the clause
binds it, both under `H'`, the handler around the `try`, as in CPython.

**In the `finally` body**, the exception being handled is the pending one on the exceptional
path, as in CPython, which runs that path's copy of the body after `PUSH_EXC_INFO`. The body
is emitted once, so the push depends on the path at run time: `py.pushPending pending` makes
the exception of a `raise` completion the one being handled, and leaves the state as it is
for the other completions. It returns `prev` like `pushExcInfo`, and every way out of the
body restores it: the normal end before the dispatch, the exit walk through the `handler prev`
entry, and `superseded`. A bare `raise` in the body reads `py.handledExc`, since `Ctx.handled`
cannot tell the paths apart.

**Unbinding `e`** is CPython's `e = None; del e`. For a local, free or global name, it writes
`undef` to the cell. In a class body, it stores `None` in the namespace, then deletes it.

**Dispatch** is the end of `fin`. `PyBuild.dispatch` emits one `py.Completion.case pending`,
with five successors: normal, return, raise, break and continue. Each successor performs,
from `S` and `H`, what the pending completion would have done at the position of the `try`
statement:

| Successor | Action |
|---|---|
| normal | `jump ^join()` |
| return `v` | the exit walk for `return v` from `S` |
| raise `e` | `jump ^H(e)` |
| break / continue | the exit walk from `S`. With no enclosing loop, or when no `break` (or `continue`) of the protected code reaches the `finally` or `with` exit block, its block is `unreachable` |

When a successor's action is a single transfer, the successor targets that block directly,
for example `propagate.0` for raise or `brk.0` for a break of the enclosing loop. Otherwise it gets a fresh block.
`PyBuild.dispatchArms` takes each successor as either: `Arm.to k`, a target, or `Arm.block base emit`
for a fresh block. `PyBuild.tryFinally` emits the whole lowering: the `try` body under
`protect fin`, which makes `finRaise`, then `fin`, then the dispatch, then `superseded`. A
`finally` body that always exits abruptly has no dispatch.

**When the `finally` body exits abruptly.** Its own exit replaces the pending completion,
as in CPython; Python 3.14 (PEP 765) only adds a `SyntaxWarning` for `return`, `break` and
`continue` there. When it raises while an exception is pending, CPython also sets the new
exception's `__context__` to the pending one. CPython does this through the exception being
handled: on the exceptional path it runs the `finally` body after `PUSH_EXC_INFO`, so §7.1's
rule sets `__context__` where the body raises. So a failure in the body goes to
`superseded(exc)`, which restores the exception handled before and raises `exc` to `H`, with
no chaining of its own. A `return`, `break` or `continue` in the body restores it too, then
walks from `S`.

**Why a completion.** CPython 3.9 and later copy the `finally` body once per exit, with no
bound on the copies, and exponentially many when nested `finally` bodies themselves exit
abruptly; up to 3.8 it emitted one copy. Dyn emits the body once, at the cost of a
linear dispatch on the completion. V8 and Kotlin's coroutines dispatch on a token the same
way. The JVM's `jsr`/`ret` was abandoned because its targets were dynamic, which made
verification intractable; a completion's targets are all static.

Emitting each `finally` body once, as one group of blocks entered with the pending completion,
is P6 of the canonical form.
`PyCanonical.runModule` checks one part of it: every block that starts with `py.pushPending`
pushes its own first parameter, a `py.Completion`, and `py.pushPending` occurs nowhere else. So a
`finally` body pushes the completion it was entered with. The check does not verify that a
`finally` body is emitted once: a copy would be a second block of the same form. Nor does it look
at which completion the dispatch at the end of the body cases on, or at which completion a jump to
`fin` passes. It also does not see a `finally` body whose first block does not start with
`py.pushPending`. The goldens of
the corpus programs with a `finally` pin that the translator emits each body once. A `with`
statement's `fin` block does not start with `py.pushPending`, so the check does not cover it.

The check leaves out a stricter clause: that no two such blocks end in the same successors. That
clause rejects valid Python: in `m_finally_returns.py`, two `try`
statements whose `finally` bodies both `return` give two `fin` blocks that both end in `ret`.
And it cannot tell a copy from two different bodies: a copy whose body ends in a dispatch gets
fresh arm blocks, and two different bodies that both return look alike.

Example: c1 (§10). The prologue is elided, and `cleanup` is read as a global.

```
  entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
    …                                                        -- binds the arguments
    jump ^start.0()
  start.0():
    %int.1 : py.Value = py.intLit(1)
    %comp.0 : py.Completion = py.completionReturn(%int.1)    -- return 1 → exit walk
    jump ^fin.0(%comp.0)
  finRaise.0(%exc.0 : py.Value):                             -- the try body's handler
    %comp.1 : py.Completion = py.completionRaise(%exc.0)
    jump ^fin.0(%comp.1)
  fin.0(%pending.0 : py.Completion):                         -- finally, emitted once
    %prev.0 : py.Value = py.pushPending(%pending.0)
    …                                                        -- cleanup(), ^superseded.0()
    %pop.0 : base.Unit = py.popExcept(%prev.0)
    py.Completion.case(%pending.0) ^join.0() ^ret.0() ^propagate.0() ^unreachable.0() ^unreachable.1()
  ret.0(%val.0 : py.Value):
    %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%val.0)
    ret(%ret.0)
  unreachable.0():
    unreachable
  unreachable.1():
    unreachable
  superseded.0(%exc.1 : py.Value):                           -- cleanup() raised
    %pop.1 : base.Unit = py.popExcept(%prev.0)
    jump ^propagate.0(%exc.1)
  join.0():
    …                                                        -- falls off: return None
```

### 7.3 `with`

`with E as t: B`, where `H` and `S` are as in §7.2, follows CPython 3.12's `BEFORE_WITH`
and `WITH_EXCEPT_START`:

1. Evaluate `mgr = E`. Then `enter = py.enterMethod mgr` and `exit = py.exitMethod mgr`,
   both under `H`. They look `__enter__` and `__exit__` up on the type, in that order, and
   raise CPython's `TypeError` if one is missing.
2. `v = py.call enter () {}`, under `H`.
3. Protected region: handler `wexc`, stack `S` + `cleanup fin`. It assigns `t = v` (an
   assignment that raises still runs `__exit__`), then runs `B`. A normal end is
   `jump ^fin(completionNormal)`.
4. `wexc(exc)`: `prev = py.pushExcInfo exc`, then, under `unwind`,
   `r = py.exitWithExc exit exc`, which calls `exit(type(exc), exc, exc.__traceback__)`, and
   `b = py.truthy r`. Then `branch b ^suppress() ^unwind(exc)`. A true result suppresses the
   exception: `suppress` is `py.popExcept prev`, then `jump ^join()`. `unwind(x)` is
   `py.popExcept prev`, then `jump ^H(x)`, so a false result re-raises the original
   exception.
5. `fin(pending)`, emitted only if some exit reaches it: `py.call exit (None, None, None)`
   under `H`, then dispatch `pending` as in §7.2. The raise successor cannot be reached on this
   path, but it must exist, so it goes to `H`.

The exception path calls `__exit__` with the exception and never builds a completion. Every
other path goes through `fin`, which calls `__exit__` once. `with a, b: B` is
`with a: with b: B`.

## 8. Gaps in the environment and builder

**Operations the rules need that `Py.env` does not declare:**

| Operation | Signature (DSL) | Needed by |
|---|---|---|
| `mkGenerator` | `insn mkGenerator [(as : list)] (code : Fn as failing) (cells : Ref Value…) : Value` | generators (stage 1, opaque) |

**Declarations to fix:**

- `unsupported` takes its construct name as a `py.Value`; the other name-carrying operands
  are `base.String`.

**Builder (`PyBuild`) and translator (`PyTranslate`):**

- The scope and the exits stack live in the translator's state, `TransM` (§4).
- `PyBuild.buildFuncTypedWith` builds and checks a function and returns its body's result.
- Blocks are `BlockRef`s and transfers `Target`s, so Lean checks what a jump passes against
  what its block takes. `Frame.handler` is a `Target` that takes the exception, and may
  pre-bind arguments of its block before it (`withHandlerTo`).
- `dispatch` and `dispatchArms` take `Target`s, in `py.Completion.case`'s successor order.
- `tryFinally`, `protect` and `dispatchArms` run their bodies in any `MonadPy` monad, so the
  translator passes `TransM` bodies. The comprehension builders (`listComp`, `compFor`, …) do
  the same, in a monad that also has `MonadBuild`.
- `exitWalk` handles `loop`, `handler` and `cleanup` entries.

## 9. Open questions

1. **Regions.** Statements use plain blocks plus completions. Regions for loops and `try`
   are a future refinement, and need no new completion machinery.

   | Construct | Now | Refinement |
   |---|---|---|
   | `if`, `and`/`or`, `x if c else y` | blocks | none |
   | `while`, `for` | blocks | a terminal `py.loop` op with a body region, shaped like `demo.loop` in `SuccTest` |
   | `try`, `with` | blocks plus completions | `py.try` with body and handler regions returning `py.Completion`, shaped like `reg.try` in `RegionTest`. The outside dispatches the completion |
   | comprehensions | comprehension operations with regions (§6.8) | decided |

   A region cannot name an outer label, so `propagate.0`, a loop's `exit` and an outer `fin`
   are out of reach. Every abrupt exit from a region becomes a returned completion, with
   its own handler inside: §7 moved to a region boundary.
2. **Exception chaining in `finally`.** *Resolved.* On the exceptional path, the `finally`
   body runs with the pending exception as the one being handled, as in CPython, through
   `py.pushPending` (§7.2). `sys.exc_info()` sees it, §7.1's rule sets `__context__` where
   the body raises, and a bare `raise` there reads `py.handledExc`. `superseded` does no
   chaining of its own.
3. **Definedness.** Should definedness stay as `py.undef` values in cells, or become
   `Ref (Option Value)`? Only `undef`, `isDefined` and `requireDefined` would change.
4. **Module objects and imports.** *Resolved.* A module value is the result of
   `py.importModule`, written to the bound name. `from a import x` is
   `py.importFrom`, evaluated once at the import, so the binding is a snapshot. `a.b.f` is
   `py.attr` on the module value (§6.1).
5. **Special-method lookup.** *Resolved.* CPython looks special methods up on the type, and
   `py.attr` on the instance would differ when an instance attribute shadows the method.
   `with` uses `py.enterMethod` and `py.exitMethod`, which look up on the type (§7.3), and
   operations such as `truthy` and `getIter` do the lookup themselves.
6. **`__class__` cell.** *Resolved.* As CPython's, the body creates the cell, a `py.CellObj`,
   stores it as `ns["__classcell__"]` with `py.cellAsValue`, and returns it; `type.__new__`
   fills it, and `__build_class__` checks it (§6.7).
7. **Unpacking.** *Resolved.* Two operations: `unpackSeq` for a target without a starred
   element and `unpackEx` for one with it, as CPython's `UNPACK_SEQUENCE` and `UNPACK_EX`.
8. **Global fallback.** *Resolved.* The scope pass classifies a module global and a builtin
   alike as `globalImplicit`, and the split is made at run time by `py.loadGlobal`, which
   reads the module's dict, then `builtins`, as CPython's `LOAD_GLOBAL` does (§5.1).
9. **Implicit class-body stores.** *Resolved.* The body first stores `__module__` (the
   module's `__name__`) and `__qualname__` into the namespace, then `__annotations__ = {}` if
   it holds an annotated assignment, then `__doc__` if it starts with a docstring, as
   CPython's class body does (§6.7).
10. **Namespace reads.** *Resolved.* Class-body reads use `getOptionalItem`, which calls the
    namespace's `__getitem__` (§6.7).
11. **Annotations and Python 3.14.** Annotations follow 3.12: they are evaluated eagerly, in
    module and class bodies, into `__annotations__` (§6.1). Python 3.14 (PEP 649) instead
    compiles each module, class and function's annotations into a lazy `__annotate__`
    function, run when `__annotations__` is first read. Moving to 3.14 changes:
    - the translator: `setupAnnotations`, `findAnn`, the store of each annotated assignment
      and the store of a function's `__annotations__` give way to one `__annotate__` closure
      per module, class and function;
    - conditional annotations: 3.14 records which annotated assignments ran
      (`__conditional_annotations__`), so `if c: x: int` adds `x` only if the branch ran;
    - the scope pass and `scope_symtable.py` (which refuses 3.14 today): 3.14's annotation
      scopes, which can see the class's names;
    - the runtime model: 3.14's `type.__annotations__`, which calls `__annotate__`.

    `from __future__ import annotations` makes 3.12 store each annotation's source text,
    unevaluated. It is rejected for now: the translator would need that text. Parameter and
    return annotations are evaluated at the `def`, as in 3.12 (§5.3); 3.14 makes them lazy
    too.

## 10. Acceptance tests

Each case is an exception edge that an earlier translator lowered wrongly while still
passing its well-formedness check. Each becomes a golden test, plus an interpreter check that
counts `cleanup()` calls. The repros are `c1`–`c7` and `t30_loop_try_nested` in
`StrataPythonTest/Dyn/dyn_tests/`. `dyn_tests.txt` lists them all as supported.

| Case | Python | Wrong lowering | Fixed by |
|---|---|---|---|
| c1 | `try: return 1` / `finally: cleanup()` | the return skipped `cleanup()` | §5.5 and §4: `return` walks to `fin(completionReturn 1)`. The return successor returns |
| c2 | `try:` / `for x in xs: return x` / `finally: cleanup()` | same, from inside the loop | the walk stops at the loop's `done`, whose `return` arm walks on and reaches the `cleanup` entry |
| c3 | `for x in xs:` / `try: break` / `finally: cleanup()` / `return 0` | `break` jumped straight past `cleanup()` | §6.5: `fin(completionBreak)`. The break successor targets the loop's `brk`, which goes through `done` to `exit` |
| c4 | as c3, with `continue` | `continue` skipped `cleanup()`, exhaustion re-entered the loop, and `return 0` was dead | §6.5: the continue successor targets `head`. §6.4: exhaustion is `next`'s own `^stop` |
| c5 | `for x in xs:` / `try: cleanup()` / `finally: note()` / `return 0` | the `finally` captured `next()`'s `StopIteration`, and the loop exit was dead | §6.4: `py.next ^stop` is emitted outside the `try`'s handler |
| c6 | `for x in xs: boom()` / `return 0` | `boom()`'s `ValueError` ended the loop normally | §6.4: body operations raise to `Frame.handler`, never to `stop`, and `stop` re-raises anything that is not `StopIteration` |
| c7 | `with acquire() as r: return r` | `__exit__` was skipped | §7.3: `return` walks to the `with`'s `fin`, which calls `__exit__(None, None, None)`, then the return successor returns |
| t30 case 6 | `for m in xs:` / `try: raiser()` / `except StopIteration: note(9); continue` / `finally: cleanup()` | the back edge's vacuous exception edge left 21 blocks dead | §6.4 and §7.2: the clause's `continue` goes through `fin`, the back edge is a plain `jump` with no exception edge, and `raiser()`'s `StopIteration` reaches `catch`, not `stop` |
| t30 `nested_return` | `for p in outer:` / `try:` / `for q in inner:` / `try: if check(q): return q` / `finally: note(12)` / `finally: cleanup()` / `return 0` | neither `finally` ran, and there was no normal exit | the inner `fin`'s return successor walks from its own `S`, reaching the outer `cleanup`, so `note(12)` runs, then `cleanup()`, then the return. Exhausting `outer` reaches `return 0` |

These checks apply to all of them. `Module.Raw.WF` holds. Every block is reachable from the
entry: the builder drops the others, such as the `catch` of a `try` body that cannot fail. No
`finally` or `__exit__` body is emitted more than once.

## 11. Coverage

*Implemented* marks what `PyTranslate.translate` lowers. It rejects every other construct with
a diagnostic. *Reason* says whether PyHard leaves an unsupported construct out by design or
doesn't support it yet.

| Construct | Section | Status | Reason |
|---|---|---|---|
| module body; `def`, nested too, and `lambda`, with positional, positional-only, keyword-only, `*args` and `**kwargs` parameters, defaults, annotations and decorators; prologue; `return` | §5.2–§5.5 | specified; implemented |  |
| name resolution (all five kinds, mangling, compile-time errors) | §5.1 | specified; implemented (`PyScope.analyze`, CPython 3.12 model) |  |
| local names | §5.1 | specified; implemented |  |
| cell and free names | §5.1 | specified; implemented |  |
| global names, `global`, builtins | §5.1 | specified; implemented |  |
| `import`, `from … import` | §6.1 | specified; implemented |  |
| relative import, `import *` | §6.1 | unsupported (rejected by the scope pass and the translator) | relative import: not yet; `import *`: by design (`dynamic-import`) |
| expression statement, `pass`, assignment to a name (chained too) | §6.1 | specified; implemented |  |
| assignment to an attribute or subscript | §6.1 | specified; implemented |  |
| tuple and starred targets | §6.1 | specified; implemented |  |
| augmented assignment | §6.1 | specified; implemented |  |
| annotated assignment | §6.1 | specified; implemented |  |
| `del` | §6.1 | specified; implemented |  |
| `assert` | §6.1 | specified; implemented |  |
| `nonlocal` | §6.6 | specified; implemented |  |
| `if` / `elif` / `else` | §6.2 | specified; implemented |  |
| literals, `...`, every binary and unary operator, comparisons (chained too), `and`, `or`, `x if c else y` | §6.3 | specified; implemented |  |
| conditions (`transCond`) | §6.2 | specified; implemented |  |
| calls, with keywords, `*` and `**` | §6.3 | specified; implemented |  |
| displays and unpacking in them | §6.3 | specified; implemented |  |
| attribute, subscript, slice (inside a tuple too) | §6.3 | specified; implemented |  |
| f-strings | §6.3 | specified; implemented |  |
| walrus | §6.3 | specified; implemented |  |
| complex literal, t-string, `str` literal with a lone surrogate | §6.3 | unsupported | complex literal and lone surrogate: not yet; t-string: as CPython 3.12, a syntax error |
| `while` / `else`, `break`, `continue` | §6.4–§6.5 | specified; implemented |  |
| `for` / `else` | §6.4 | specified; implemented |  |
| closures | §6.6 | specified; implemented |  |
| `class`, bases, keywords, decorators | §6.7 | specified; implemented |  |
| zero-argument `super()`, `__class__` | §6.7 | specified; implemented (Q6), except a class-body comprehension that reads `__class__`, itself or in a nested scope, while the class body has its own `__class__` (§6.8), and a function in a class-body comprehension that uses `__class__` or `super()` when the class has no `__class__` cell (§6.7) | both: rejected |
| a class's `__classdict__` cell | §6.7 | specified; implemented, except a comprehension in the class body that reads it without binding it | that comprehension: rejected |
| list, set and dict comprehensions | §6.8 | specified; implemented, except the three shapes of §6.8 | the three shapes: rejected |
| generator expressions, `yield` | §6.8 | unsupported; a generator function is a stub | not yet |
| `raise`, `raise … from` | §7.1 | specified; implemented |  |
| bare `raise` | §7.1 | specified; implemented |  |
| `try` / `except` / `else` | §7.2 | specified; implemented |  |
| `finally` | §7.2 | specified; implemented |  |
| `with`, several items | §7.3 | specified; implemented |  |
| `async`, `await`, `match`, `except*`, `type`, PEP 695 | §6.9 | unsupported; an `async def` or a coroutine function is a stub | not yet |
| facts from the admission pass | §6.10 | specified; implemented |  |

The admission pass (`StrataPython/Admission.lean`) decides whether PyHard admits a whole
program, and rejects by default: a module, a member, a builtin or a dunder that no list admits is
rejected as "not yet". A program that the pass admits can still fail translation: the
translator rejects as "not yet" the constructs that the table above marks unsupported, and the
comprehension shapes of §6.8. The pass's
rules follow, generated from `Rule.all` and `AnalysisRule.all` (the
test `StrataPythonTestExtra/AdmissionDocsTest.lean` keeps the tables equal to them).
The "Source" column gives where a rule comes from: restriction IDs of
docs/PyHardInputRestrictions.md, a section of POMAD
(StrataPython/Admission/PyLateV0/doc/POMAD.md), CPython 3.12's compiler, or this section, for a
rule of the pass's own design.
The "Enforces" column names the restrictions of "PyHard input restrictions, v2"
(docs/PyHardInputRestrictions.md, §3) that each rule enforces; that doc's last section gives the
pass's status for each restriction.

<!-- admission rules: generated, do not edit -->
The rules that reject a program:

| Rule | What it rejects | Reason | Decided by | Enforces | Source |
|---|---|---|---|---|---|
| `dynamic-code` | code or a namespace used at run time: `eval`, `exec`, `compile`, `globals`, `locals`, `vars`, `dir()`, `breakpoint`, `types.FunctionType`, `type` other than one-argument `type(x)` as an operand of `==` or `!=` (e.g. `print(type(x))` or `t = type`), a function's `__code__` or `__defaults__` | by design | the syntactic rules | CGEN-1, CGEN-4, REFL-2 | CGEN-1, CGEN-4 |
| `dynamic-import` | a module imported by a computed name, `from m import *`, or a module-level `__getattr__` | by design | the syntactic rules | CGEN-9 | POMAD §5.5; CGEN-9 |
| `threads-signals` | threads and signals | by design | the syntactic rules | none | POMAD §5.5 |
| `finalization` | finalization and weak references | by design | the syntactic rules | none | POMAD §5.5 |
| `raw-memory` | memory outside the object model, and objects rebuilt from bytes | by design | the syntactic rules | none | POMAD §5.5 |
| `builtins-module` | the builtins module | by design | the syntactic rules | REFL-3 | REFL-3 |
| `introspection` | frames, tracebacks, code objects, `__self__`, every member of `sys` but those that only read a fact about the interpreter (`sysAdmittedMembers`), e.g. `sys.version_info` and `sys.getrecursionlimit`, also one that a model of `sys` declares, and every member of a module below `sys`, e.g. `sys.monitoring.register_callback`. So `sys.modules`, `sys.setrecursionlimit`, `sys.settrace`, `sys.excepthook` and an unknown member such as `sys.foo` are rejected. On a program object, such a name is an ordinary attribute | by design | the syntactic rules | REFL-2 | REFL-2 |
| `identity` | `id` other than as a positional argument of `print` or as an operand of `==` or `!=` against another `id(...)`, and `is` other than against `None`, `True` or `False` | by design | the syntactic rules | EQHS-2, EQHS-3 | EQHS-2, EQHS-3 |
| `hashing` | a hash that disagrees with equality, or a dataclass without `frozen=True` | by design | the syntactic rules | EQHS-1 | EQHS-1 |
| `annotations` | an annotation that isn't a type expression whose names stand for types that the rules model. This holds for every annotation, also inside a function body or a string, which CPython 3.12 doesn't evaluate. A name must be bound once, and before the annotation if CPython 3.12 evaluates it. Inside a class, a private name `__x` is rejected. A name may not stand for a value, a function or a module, e.g. `X = 5` then `a: X`, or `a: len`. An attribute of something other than a module and a bare special form such as `Optional`, also as an argument, e.g. `list[Optional]`, are rejected, and so are forms that are no type expressions, e.g. `List[[int]]`, `Optional[...]`, `List[(int, str),]` or `Literal[()]`, and `Required[...]` other than at the top of a TypedDict's item. A string that spells a name gets that name's checks. A `Literal` argument must be a constant, and `Annotated`'s metadata a constant, a name or a module's attribute. In an annotation, a form that CPython 3.12 can't evaluate is rejected, e.g. `int | "K"`, `List[Optional]` or `K[int]` for a plain class `K`. A module-level type alias is a name bound once at the module's top level to a value that names a typing member or subscripts a builtin generic. CPython evaluates its value at once, so the value gets the same check, e.g. `B = Dict[int]` is rejected. A form that CPython evaluates but the rules don't model yet is `unmodelled-member`, e.g. `Callable[...]`, a string forward reference that isn't a dotted name, a string in the value of another module's alias, `K[int]` for `class K(list)`, or a PySpec model's type alias. An annotated parameter's constant default must be a value of the annotation read as a spec, e.g. `def f(x: IntAlias = "a")` with `IntAlias = int` is rejected, and so must an annotated assignment's constant value, at any level and also for `self.x: T = c`, e.g. `x: int = "a"`, and each constant value of a str key of a dict display that an annotated assignment gives a TypedDict of the program, e.g. `t: TD = {"x": "a"}` when `TD` declares `x: int`, or that a call that names one by its own name gets, e.g. `TD(x="a")` | by design | the syntactic rules | ANNO-1 | ANNO-1 |
| `module-value` | a module used as a value, by a name or an attribute chain, e.g. `[p.q]` after `import p.q`, `getattr(p, "q")`, or `[k]` after `k = lib` for a PySpec model module `lib`, anywhere but as the base of an attribute read | by design | the syntactic rules | none | docs/PythonToDyn.md §11 |
| `rigid-shapes` | a write that adds or deletes an attribute or a module's global, e.g. `del x` at the module level, or a module-level `except E as e` when the module reads `e` outside the handlers that bind it, a write of a class's attribute after its class statement, a write of an attribute of a builtin value that the syntax shows, e.g. `[1].x = 2`, or `xs.append = 5` after `xs = [1]`, any use of an object's `__dict__` (a read too), or a write to another module's attribute | by design | the syntactic rules, and PyLate v0's analysis | SHAPE-1, CGEN-4, REFL-2 | POMAD §4.9; SHAPE-1 |
| `frozen-class-graph` | a write to `__class__`, `__bases__` or `__mro__`, or a `__class__` field declared in a class body | by design | the syntactic rules | SHAPE-3 | POMAD §5.2; SHAPE-3 |
| `mro-bypass` | an override that bypasses the class hierarchy, an attribute hook, or `__new__`, or a name that a subclass of a builtin collection defines and that the collection has or that its C code calls, e.g. `upper` on a `str` subclass or `__missing__` on a `dict` subclass; a `__call__` that a program class defines, when a program class that inherits it has a builtin class other than `object` or a model class in its MRO, e.g. in `class S(str)`, since an instance may pass a parameter of a model callable that takes a `str`, and the library may call it (`model-callbacks`); and `isinstance` or `issubclass` with a PySpec model class whose MRO holds `abc.ABC`, `typing.Protocol` or a class of `collections.abc`, whose metaclass decides the test | by design | the syntactic rules | SHAPE-4 | POMAD §5.2; SHAPE-4 |
| `class-namespace` | a class body whose names depend on run-time values, or that binds a name twice | by design | the syntactic rules | none | POMAD §5.2 |
| `metaclass` | a metaclass, a class keyword other than `metaclass=`, or a TypedDict's `total=` other than a literal `True` or `False` | by design | the syntactic rules | CGEN-1, CGEN-3, SHAPE-5 | CGEN-3, SHAPE-5 |
| `rebinding` | a second binding of a name that class declarations rely on, a class statement in a loop, a binding of a builtin's name (in a class body, one that the class body reads outside its methods), a program module that hides one of CPython's own modules or a module that the pass models, a name that one scope binds both to a module and to another value, or, in a package `p` with a program submodule `p.q`, a binding of `q` other than the import of that submodule, a read of `q` that no scope binds, or a read of `q` in a class body that also binds `q`, which may still get the module's `q`: importing `p.q` binds `q` in `p` | by design | the syntactic rules | REFL-3 | REFL-3 |
| `import-cycle` | modules of the program that import each other in a cycle | by design | the syntactic rules | none | POMAD §5.5 |
| `unmodelled-module` | a module that has no model or spec yet, also a package that has none itself, whatever the modules below it have, and a CPython module other than `sys`, `json`, `typing` and `dataclasses`, also when a model describes it, e.g. `timeit` | not yet | the syntactic rules | CGEN-9 | CGEN-9 |
| `unmodelled-member` | a member of an admitted module that has no model yet, or a member of another program module that the module doesn't bind once at its top level, outside compound statements; a read of an attribute that the list of builtins (`Admission/Builtins.lean`) doesn't hold where the receiver may have it, e.g. `x.hex()`, which may read `float.hex`, or that a builtin value, function or class that the syntax shows doesn't have, where another type has it, e.g. `"a".append`; a read `K.n` of a program class `K` that no class of its MRO binds, `K.mro`, and an attribute of a program function; a plain read or a `getattr` without a default of a name that no type, no program class and no class of the PySpec models has, which raises AttributeError, in a program that writes or reads attributes by computed names, in a module that a value that a model gives may reach, or in a program with a root function whose parameter's annotation admits a builtin type that the set lacks; a call of a data attribute, e.g. `(1).real()`, and a call of a method of a builtin value or class that the syntax shows, with arguments that its signature doesn't take; and a member of `sys` or `json` called with arguments that none of its admitted forms takes, or, if its admitted forms are only some of CPython's, used other than as a callee, e.g. `f = json.loads` | not yet | the syntactic rules | CGEN-9 | CGEN-9 |
| `unmodelled-builtin` | a builtin that has no model yet, `print` with `file=` or `**`, which calls the write method of the object that it gets, and `print` other than as a callee, where a call that the rules don't see may pass it `file=`; `int`, `float`, `bool`, `complex` or `object` other than as a type; a call of a builtin with arguments that none of its admitted forms takes, e.g. `iter(f, sentinel)`; and a builtin whose admitted forms are only some of CPython's, e.g. `min` or `iter`, other than as a callee, where a call that the rules don't see may use another form | not yet | the syntactic rules | REFL-2, CGEN-5, SHAPE-8 | SHAPE-8 |
| `unmodelled-dunder` | a dunder attribute or method that has no model yet, a dunder read on a builtin value, function or class that the syntax shows, e.g. `[].__len__()` or `iter.__call__`, or on a receiver that may be one, e.g. `(K if c else list).__len__`, a dunder read on a program class or on an instance of one that no class body of its MRO binds before a class outside the program, e.g. `D.__len__` or `D().__len__()` for `class D(list)`, a dataclass's generated `__init__`, or `K().__repr__()` for a class `K` whose body doesn't bind `__repr__`, a dunder read on a value whose type the syntax doesn't show, e.g. `x.__len__()` on a parameter `x` or `self.__len__()` on a method's first parameter, which a call through the class may pass any value, other than on `super()` in a method, and `__mro__` other than on a program class | not yet | the syntactic rules | SHAPE-6, REFL-2 | SHAPE-6 |
| `computed-name` | a name of `getattr`, `hasattr`, `setattr` or `delattr` that attribute syntax can't spell, e.g. `"a-b"`, or `"__x"` inside a class, which CPython doesn't rename; `getattr` or `hasattr` used other than as a callee; or a format string that may read attributes or items | not yet | the syntactic rules | REFL-1 | POMAD §4.7; REFL-1 |
| `computed-base` | a class base that the pass can't resolve, e.g. `class C(make())`, a base that may be a class outside the program, bases with more than 4 possible MROs, or a base whose layout and class creation the rules don't model, e.g. `int`, `bool` or `enum.Enum`. The rules model `object`, the program's classes, the builtin exceptions, the builtin collections, the typing aliases of `list`, `dict`, `set` and `tuple`, `TypedDict` and `FrozenInstanceError`. A subscripted base is admitted only as `dict[…]`, `list[…]` or `set[…]`, or as `List[T]`, `Set[T]` or `Dict[K, V]` whose arguments are builtin names other than those that start with `_`, `None`, program classes, and subscripted `list`, `dict`, `set`, `frozenset`, `tuple` or `type` (such as `type[int]`), for both forms of a head that isn't subscripted already. CPython 3.12 fails to create a class with a base such as `P[int]`, `List[int][str]`, `B[str]` after `B = List[int]`, or `Dict[int]`, and the rules don't admit the type arguments of other bases yet, e.g. of `tuple[int]` or `Tuple[int, int]` | not yet | the syntactic rules | SHAPE-7 | SHAPE-7 |
| `class-creation` | a class statement that CPython 3.12 fails to create in a world that its bases allow: a duplicate base, bases with no consistent MRO, bases whose instance layouts conflict, e.g. `class E(StopIteration, SystemExit)` or `class X(dict, list)`, a nonempty `__slots__` on a subclass of `tuple` or `bytes`, a TypedDict with a base that is neither a TypedDict nor `Generic`, a `__slots__` entry that isn't an identifier, or a `__slots__` entry that the class body also binds, `__slots__` itself included; and a `@dataclass` that CPython 3.12 refuses or reads differently: `order=True` with `eq=False`, `order=True` with the class's own `__lt__`, `__le__`, `__gt__` or `__ge__`, or a field whose name a base or the metaclass `type` binds, which `@dataclass` takes as the field's default. The rule checks the MRO over the classes' names, where a typing alias such as `List[int]` stands for the classes that CPython's `__mro_entries__` gives, `list` and `Generic`. It models the layouts of every class that `computed-base` admits as a base, and `computed-base` admits a subscripted base only in the forms that CPython creates as their head, so the rule decides the creation of every class of an admitted program, with one gap. A read of a name that nothing has bound yet when the class statement runs, e.g. `class C(P)` before `class P`, where CPython raises NameError, is not covered yet | by design | the syntactic rules | none | CPython 3.12's class creation |
| `user-equality` | a user `__eq__`, `__ne__` or `__hash__` | not yet | the syntactic rules | EQHS-1 | EQHS-1 |
| `keys-binding` | a binding of `keys` on a program object: a method, a class attribute, a `__slots__` entry, a dataclass field or a write. CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the rules don't model; a write by a computed name is the analysis-based rule `computed-attribute-name` | not yet | the syntactic rules | none | docs/PythonToDyn.md §11 |
| `syntax-error` | a module that CPython 3.12's compiler refuses for a reason that the translator's scope pass finds: a conflicting `global` or `nonlocal`, a duplicate parameter or keyword argument, a misplaced starred target, a starred element in the key of an annotated subscript without a value, e.g. `a[*b]: int`, a forbidden assignment expression in a comprehension, `import *` in a function, a misplaced `yield`, `return`, `break` or `continue`, a bare `except:` that isn't last, or a binding of `__debug__`. The parser refuses every module that the compiler refuses; this rule covers an AST that doesn't come through it, e.g. a `.ion` input | by design | the syntactic rules | none | CPython 3.12's compiler |
| `except-clause` | an `except` type that may not name an exception class, or a tuple of them, when its clause is tested | by design | the syntactic rules | none | POMAD §5.2 |
| `nested-class` | a `class` statement that isn't a statement of the module body itself | not yet | the syntactic rules | CGEN-2 | CGEN-2 |
| `function-decorator` | a function decorator other than `@property`, its setter, `@classmethod` and `@staticmethod` in a class body | by design | the syntactic rules | CGEN-5 | CGEN-5 |
| `generator` | a generator function | not yet | the syntactic rules | CGEN-6 | CGEN-6 |
| `coroutine` | a coroutine: `async def`, `await`, `async for`, `async with`, an async comprehension, or the `asyncio` package | not yet | the syntactic rules | CGEN-7, CMPR-5 | CGEN-7, CMPR-5 |
| `class-decorator` | a class decorator other than `@dataclass` with literal known arguments, or `dataclass` used other than as one; `slots=True` is no known argument, since `@dataclass` then returns a new class | by design | the syntactic rules | CGEN-8 | CGEN-8 |
| `stub-contract` | a function without a body whose return type is open: no return annotation, or something the returned value can hold is `Any`, `object`, a generic without type arguments, a field without an annotation, or a name that the pass doesn't follow | by design | the syntactic rules | CGEN-10 | CGEN-10 |
| `stub-forward-reference` | a function without a body whose return type has a string that isn't a field's plain name or a `Literal` value | not yet | the syntactic rules | CGEN-10 | CGEN-10 |
| `global-nonlocal` | a `global` or `nonlocal` statement | not yet | the syntactic rules | BIND-1 | BIND-1 |
| `walrus` | an assignment expression (`:=`) | not yet | the syntactic rules | BIND-2, CMPR-2 | BIND-2 |
| `lambda-parameters` | a `lambda` with defaults, `*args`, `**kwargs`, keyword-only or positional-only parameters | not yet | the syntactic rules | BIND-3 | BIND-3 |
| `class-body` | a class body statement other than a method, an annotated field without a default whose name has no parentheses (`(x): int` declares no field), a literal `__slots__`, a docstring, `pass` or `...` | not yet | the syntactic rules | SHAPE-2 | SHAPE-2 |
| `comprehension-shape` | a list or set comprehension or a generator expression with more than one `for` clause or a target that isn't a name, or a dict comprehension whose target isn't a name or a flat tuple of two or more names, or that binds a name twice | by design | the syntactic rules | CMPR-1 | CMPR-1 |
| `generator-expression` | a generator expression other than the sole argument of an eager builtin, or a lazy builtin (`zip`, `enumerate`, `map`, `filter`, `reversed`) other than called as the iterable of a `for` or a comprehension, or as the first positional argument of an eager builtin (the sole one for `min` and `max`) | not yet | the syntactic rules | CMPR-4 | CMPR-4 |
| `slice` | a slice (`a[i:j]`) | not yet | the syntactic rules | COLL-1 | COLL-1 |
| `dict-unpacking` | `**mapping` in a dict display | not yet | the syntactic rules | COLL-2 | COLL-2 |
| `match` | a `match` statement | not yet | the syntactic rules | PATMAT-1 | PATMAT-1 |
| `type-parameters` | PEP 695 type parameters and the `type` statement | not yet | the syntactic rules | ANNO-2 | ANNO-2 |
| `value-constant` | a `bytes` or complex constant, or `...` other than in an annotation, as a stub's body (`...`, then optionally an `if False:` block without `else` or `elif` that states a contract) or as a class's whole body | not yet | the syntactic rules | VALS-1 | VALS-1 |
| `unmodelled-syntax` | a construct of the Python syntax that no rule admits yet: `try` with `except*`, a t-string, the `!a` conversion of an f-string field, or of a field of a literal format string of `str.format` or `str.format_map`, a format spec with a nested replacement field in either, e.g. `f"{x:>{w}}"` or `"{:{}}".format(x, w)`, a literal `%` format with a `%(name)` field, or with no positional field and a right operand that isn't a tuple display, which CPython reads as a mapping, a `%` whose left operand isn't a str literal and whose right operand isn't a tuple display, a number or a str literal, which CPython reads by its type, a str constant that may hold a lone surrogate code point, a private name `__x` that code inside a class reads or binds, also as an import's module or a module's attribute, which CPython renames, e.g. to `_C__x` in class `C` (the exceptions are an attribute of a value that isn't a module, and a member that the class body binds itself, but not a TypedDict's item), a name there spelled as CPython renames one, e.g. `_C__x`, and `*` other than in a call's arguments, an element of a list, tuple or set display that isn't a subscript's index, e.g. `d[*i]`, or an element of an assignment target, and `*` anywhere in a `del` target; and a module whose AST's positions may not be the byte offsets of its source text, or don't nest as its tree does, which the rules compare to tell nodes apart and to nest them: a module that comes without its text, or whose text has a carriage return that no line feed follows or a coding declaration of an encoding that may decode it otherwise than UTF-8 does, one whose AST gives two names, import aliases, parameters, `def` or `class` statements, lambdas or comprehensions one start, and one whose nodes lie, by their ranges, in other nodes than the tree puts them in, or whose statements don't follow the tree's order | not yet | the syntactic rules | none | docs/PythonToDyn.md §11 |
| `default-annotation` | a parameter's constant default that isn't a value that PyLate v0 builds for the parameter's annotation, as PyLate v0 reads the annotation, e.g. `def f(x: bool = "a")` or `def f(x: Literal["red"] = "blue")`. A default of an annotated parameter that isn't a constant is rejected too, e.g. `def f(x: str = 1 + 1)` or `def f(x: tuple[int, int] = (0, 0))`, since the pass doesn't decide its type yet. PyLate v0 builds a root function's parameters from their annotations and ignores their defaults, so a call that takes such a default would get wrong facts: with `def f(x: bool = "a")`, `f()` would get the fact that `x * 2` is an int, where CPython gives the str `"aa"` | not yet | the syntactic rules | none | docs/PythonToDyn.md §11 |
| `typing-name-binding` | a binding of a name that PyLate v0 reads by its spelling in an annotation, `Any`, `Optional`, `Union`, `Required`, `NotRequired`, `ReadOnly`, `Annotated`, `Literal`, `List`, `Dict`, `Set`, `Tuple`, `TypedDict`, `NoneType`, `NotImplementedType` or `typing`, to something other than the member of `typing` of that name, e.g. `List = str` or `from typing import Dict as List`: PyLate v0 would read `x: List` as a list | not yet | the syntactic rules | none | docs/PythonToDyn.md §11 |
| `mutation-during-iteration` | a loop over a dict or set that PyLate v0 finds certainly changes its keys and then takes another step, where CPython raises RuntimeError. Nothing proves that PyLate v0 sees every raise, so this may also reject a program that raises before the loop | by design | PyLate v0's analysis | CMPR-3 | CMPR-3 |
| `getitem-iteration` | iteration through `__getitem__` without `__iter__` | by design | PyLate v0's analysis | none | POMAD §5.5 |
| `typed-dict-shape` | a TypedDict operation that changes its declared shape | by design | PyLate v0's analysis | none | POMAD §4.9 |
| `model-names` | a name that a PySpec model class doesn't define, read from the class (`C.extra`); a model class used other than as a callee, an attribute's base, an annotation, an `except` type, a class that `isinstance` or `issubclass` tests against, or a base; a model class subscripted, or read through an instance; a model type alias used outside an annotation; a model function or method used other than as a callee, or an attribute of one; a submodule `p.q` read before the module loads it, or one whose package's model also binds `q`; a name whose bindings don't agree on whether it stands for a model module or class, e.g. `from lib import C` and `C = 5`; a model class whose MRO the pass can't compute, e.g. one with a standard-library base such as `enum.Enum`, or a module that an instance of it may reach; or PySpec models that can't be read, e.g. two inputs of one module. The rule trusts the models: an admitted verdict, not only the checked rules, rests on what they say the library defines | by design | the syntactic rules | none | docs/PythonToDyn.md §11, The admission rule for PySpec models |
| `model-special-methods` | an operation on a fresh instance of a PySpec model class (e.g. `len(C())`) whose special method no model class of its MRO defines, as CPython looks it up, unless a model class of the MRO declares `__new__`, which may give an instance of another class | by design | the syntactic rules | none | docs/PythonToDyn.md §11, The admission rule for PySpec models |
| `model-contract` | a call of a PySpec model function or method whose return type is open, or one that the IR's return test gives no test for, e.g. `None`, `list[int]` or `int | datetime.datetime`, since the IR states nothing about such a value, unless the return type is `None` alone and the call's value is discarded; a call of a model class whose instances may hold a value of an open type, a parameter of a function or a method, not a stub, or a field of a dataclass, which is a parameter of the `__init__` that the dataclass gets, whose annotation may hold an instance of such a model class, also through a string, a container, or a field of a program class or a TypedDict, a call of `__init__` through an instance whose value isn't discarded, or a read of an open field of a model exception that an `except ... as` caught; open is as for `stub-contract`, and below the top level of a value that a call returns or of a field's value, the element types, e.g. the `int`s of a `List[int]`, and the values of a TypedDict's declared keys count as declared by the trusted assumption about element types, §12.9's *Model values* and *Model returns*; a model's TypedDict is closed in its declared keys when the types of their values are, and may have other keys, with values of any type, which `model-special-methods` covers; a model class's field is also open when its type nests type arguments deeper than 16 levels, where the IR's record stops, a conservative choice; a call's string arguments pick among a function's overloads. An admitted verdict, not only the checked rules, rests on the models' declared types and on that trusted assumption, which `py.admission` lists under `trustingModels` | by design | the syntactic rules | CGEN-10 | CGEN-10 |
| `model-callbacks` | a value that may be a program callable, handed to a call of a PySpec model function, method or class, or written into a value that the models give: the library may call it, which runs program code (docs/PythonToDyn.md §6.10, item 5). In each overload that the call may pick, a scalar parameter, whose declared type has only literals, `None`, `int`, `float`, `complex`, `bool`, `str`, `bytes`, `bytearray` and model classes without a metaclass of their own, without type arguments, takes any argument, since the IR's requires clause tests it. A schema-closed parameter, whose type at every depth is such a scalar, a `List`, `Sequence`, `Dict` or `Mapping` of schema-closed types, or a TypedDict of schema-closed members, takes a display whose parts the types of their positions take, where a TypedDict position takes only a dict display whose keys are literal strings that it declares, and the name of a list or a dict of scalars that a function binds once to a display, or of a dict that it binds once to a dict comprehension, and passes from its own body, writes only in statements before the call's own, in the function's body and outside every loop around the call, and reads elsewhere only by pure reads, anywhere, lambdas included, where the name itself stands in the position: the whole argument of `len` or the first argument of `isinstance`, an iteration, an operand of a chain of `in` and `not in` that is the chain's last or whose next operand is a constant or a display, a subscript load, or a call of `keys`, `values`, `items`, `get`, `count`, `index` or `copy`. A name bound once to a dict comprehension passes only at a parameter whose every part with type arguments is a mapping, e.g. `Optional[Dict[str, bool]]` but not `Union[List[str], Dict[str, bool]]`. Inside the call, the name passes only as an argument, a keyword argument's value or an element of a display argument, through displays only, and never inside `*x` or `**x`; any other occurrence there counts as one outside the call, e.g. the second `d` of `take(d, keep(d))`. No read gives a name or another call the container, a view or a copy of it: a scalar read (a subscript load, or `get`, `count` or `index`) stands only in a comparison, a `not`, `and` or `or`, or a test, and a view or a copy (`keys`, `values`, `items` or `copy`) only as an iteration's source, a comparison's operand or a whole statement. A read in a comprehension counts only if an eager builtin, e.g. `all`, consumes the comprehension at once. A TypedDict's `Required`, `NotRequired` and `ReadOnly` members are read as their types. Any other parameter, e.g. one whose type holds `Any`, `object`, a type variable, `Callable`, `Exception` or a lazy type, takes only constants and displays of constants, so a generator passed to a model call stays rejected. So `lib.upload("f", 1)` is admitted for `upload(name: str, cb: Any)`, and `lib.upload("f", progress)`, `lib.upload("f", [progress])` and `lib.upload("f", xs.append)` are rejected. A starred argument `*x` may fill every positional parameter from its position on, and so may each later positional argument; `**x` may fill every parameter. A mutating method call, e.g. `append`, an attribute or item store and `x += v`, on a value that the models give, through a name or a chain that the rules resolve, a model call that it holds, or a read of a name that may get a binding whose value holds a model call or a read of such a name anywhere, also through a subscript or an attribute, e.g. `y = x` or `n = c.nxt`, take only constants and displays of constants. So do an item store's key and a call of a mutating method through its builtin class, `list`, `dict` or `set`, for its first argument, e.g. `list.append(xs, f)`, and a `for`, `with` or comprehension target that stores into a value that the models give is rejected, e.g. `for c.a in [f]`. In a module that a model value may reach, a `setattr` call with a starred argument among its first three is rejected, whatever its receiver. A call or a write that the rules don't resolve falls to the analysis-based rule `model-callbacks`, which is unchecked in a module that a model value may reach. The rule relies on the class rules: a program subclass of `int`, `float`, `complex`, `bool` or a model class is rejected (`computed-base`), and so is any use of `bytes` and `bytearray` (`unmodelled-builtin`, `raw-memory`); a program subclass of `str` defines no name that `str` has and no `__call__` (`mro-bypass`). So a value at a scalar position can't be called as program code. The other dunders of a `str` subclass, e.g. `__index__`, and a callable that the program stores in an object that the library holds fall under the half of item 5 that stays a trust | by design | the syntactic rules | CGEN-10 | CGEN-10 |

The analysis-based rules, which are by design; the verdict lists each that only PyLate v0 decides as unchecked:

| Rule | What it is about | Checked by | A finding rejects as | Enforces | Source |
|---|---|---|---|---|---|
| `first-write-after-init` | a first write of an attribute after the object is built, through a receiver that the syntactic rules don't decide, e.g. `self`, `cls` or an alias of a class, also of a builtin exception or a function object | never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects | `rigid-shapes` | SHAPE-1, CGEN-10 | POMAD §4.9 |
| `mutation-during-iteration` | a change to the keys of a dict or set inside a loop over it that the loop then takes another step after, where CPython raises RuntimeError; a change right before a `break` keeps the rule | never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects | `mutation-during-iteration` | CMPR-3 | CMPR-3 |
| `getitem-iteration` | iteration through `__getitem__` without `__iter__` | never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects | `getitem-iteration` | none | POMAD §5.5 |
| `typed-dict-shape` | a TypedDict operation that changes the declared shape | never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects | `typed-dict-shape` | none | POMAD §4.9 |
| `class-member-write` | a write or delete of a class object's attribute after its class statement, through a receiver that the syntactic rules don't resolve | never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects | none | SHAPE-1 | SHAPE-1 |
| `instance-kind-change` | a write to an instance attribute that changes its kind | never checked: the verdict always lists it as unchecked, and a later stage must check it | none | SHAPE-1 | POMAD §4.9 |
| `nan-key` | a float NaN as a dict key or a set element | never checked: the verdict always lists it as unchecked, and a later stage must check it | none | EQHS-4 | EQHS-4 |
| `comprehension-effects` | a comprehension whose iteratee or filters have side effects, or that changes its source | never checked: the verdict always lists it as unchecked, and a later stage must check it | none | CMPR-2, CMPR-3 | CMPR-2; CMPR-3 |
| `computed-attribute-name` | a name of `getattr`, `hasattr` or `setattr` that the program computes, which must be one of finitely many literals, each of which the rules admit as a literal name on that receiver | never checked: the verdict always lists it as unchecked, and a later stage must check it | none | REFL-1, REFL-2, CGEN-4, SHAPE-3, SHAPE-4, SHAPE-6, EQHS-1 | REFL-1 |
| `starred-source` | a starred assignment target whose source isn't a builtin container: a tuple, list, dict, set, str or range | never checked: the verdict always lists it as unchecked, and a later stage must check it | none | UNPK-1 | UNPK-1 |
| `model-special-methods` | every operation on an instance of a PySpec model class that the syntactic rule `model-special-methods` doesn't check, e.g. on a variable that holds one, `{**C()}` or `range(C())`; and a read of an attribute through an instance of a model class or another value that the syntax doesn't resolve, e.g. `c.Inner.nope` after `c = lib.C()`; and every value that the program gets from such an instance, or from a value that a model function gives, after the call that gave it, e.g. `c.xs[0]` after `c = lib.C()`, also after a write through an alias such as `ys = c.xs` and `ys.append("s")`, and, for a model exception `e` that a handler catches, also as `except Exception as x`, `e.args`, `e.get()`, a field such as `e.code`, and `e` passed on; and a read of a key that may be missing from a dict whose model type is a TypedDict, e.g. `lib.get()["Count"]`, and every operation on such a dict that may see a key that the TypedDict doesn't declare, e.g. iteration over its keys or values, `items()`, `len`, `"k" in r`, and `r[k]` for a key `k` that it doesn't declare | nothing yet: a module that the program's imports connect, in either direction, to a module that imports a PySpec model module, or, when the program uses PySpec models, to a module with code that outside code may call with a model value, or to a module with a bare `raise` outside an `except` body, lists it as unchecked, since a model value may reach it, and so does a module that another program module imports; a later stage must check it there. Any other module gets it as checked: no model value reaches it | none | CGEN-10 | docs/PythonToDyn.md §11, The admission rule for PySpec models |
| `model-callbacks` | a call that the syntactic rule `model-callbacks` doesn't resolve to a model, e.g. a method call through a variable that may hold a model value, `c.on(handler)`, and a write whose receiver may be a model value but isn't resolved, e.g. `c.on_done = handler`, which may hand the library a program callable | nothing yet: a module that the program's imports connect, in either direction, to a module that imports a PySpec model module, or, when the program uses PySpec models, to a module with code that outside code may call with a model value, or to a module with a bare `raise` outside an `except` body, lists it as unchecked, since a model value may reach it, and so does a module that another program module imports; a later stage must check it there. Any other module gets it as checked: no model value reaches it | none | CGEN-10 | docs/PythonToDyn.md §11, The admission rule for PySpec models |
<!-- end of admission rules -->

A finding of PyLate v0 rejects only when PyLate v0 finds it certain. For
`mutation-during-iteration`, PyLate v0 must find that CPython raises RuntimeError whenever it runs
the loop: the loop runs its body at least once, and every path through the body's first run changes
the number of keys, e.g. `for k in d: d["new"] = 1` with a `d` that is certainly not empty and has
no key `"new"`. Nothing proves that PyLate v0 sees every raise, so such a rejection may also hit a
program that raises before it reaches the loop. A change on some paths only, e.g. inside an `if`, a
change that may keep the number of keys, or a loop over a dict that may be empty, is only possible,
and doesn't reject the program.

The pass's list of builtins (`StrataPython/Admission/Builtins.lean`) is the one list of the
pipeline: it holds the builtin functions, classes, methods and data attributes, and the members of
CPython's modules, that a program may name, each with its source and, for a callable, the forms of
a call that it admits. Later stages must hold implementations keyed by it, not lists of their own,
and each must check that it covers the list. The list covers the names that a program reads;
operators, protocols, class creation and annotations are covered by assumption (L) only. An
admitted verdict rests on two trusted assumptions of §6.10's list, items 6 and 7, each an
obligation of the later stages that own it:

- (L), owned by the Dyn-to-Core lowering: Every IR operation, with the calls it makes implicitly,
  must reach StrataCore either as an over-approximation of every CPython behaviour it can have, or
  as an assertion that always fails. The behaviour covers its result with its aliasing, every
  exception it can raise, and every change to the state that it, the code it runs, or code that it
  leaves to run later can make, as StrataCore represents that state, lengths and contents
  included.
- (F), owned by every stage whose correctness is stated against the semantics (the analysis, the
  residual, ref-to-reg's facts, and the lowering): No stage may treat a gap of the semantics as a
  run that stops, or as an operation that may give any result, raise any exception or make any
  write and then lets the run go on. The code at a gap may also install code that runs later, at
  any point of the run: e.g. after `gc.callbacks.append(cb)`, CPython runs `cb` during a later
  garbage collection. At a gap, a stage that reports checks reports a check that fails there (the
  lowering: an assertion that always fails, as (L) allows). A stage that changes the program keeps
  the gaps: every run of its input that reaches a gap reaches a gap in its output too. A fact that
  a stage assumes or proves after a gap holds only for the runs that reach it without passing a
  gap, as after any failing check, and no claim about a whole run holds unless every gap is proved
  unreachable. (F) is about gaps of the semantics only. A point that the lowering can't represent
  is (L)'s: an over-approximation of every CPython behaviour there, including code that the
  operation leaves to run later, or an assertion that always fails. An admitted program leaves no
  such code: admission rejects the ways to install it, e.g. `gc`, `atexit`, `weakref` and
  `__del__`, and items 4 and 5 of §6.10 trust outside code and the library.

Some reads that the list doesn't cover are admitted because they raise, as PyLate v0 models it:

- A read of a name that isn't bound when the read runs raises UnboundLocalError for a local of the
  function that reads it, the reads of a comprehension that CPython inlines included, and NameError
  for a free variable, a global or a module-level name. Such a name is one that no scope binds, one
  that its scope binds only later or on other paths, or one that CPython deletes before the read,
  e.g. an `except` clause's name after the clause. This doesn't cover a builtin that the list
  doesn't hold (`unmodelled-builtin`), a dunder (`unmodelled-dunder`), a class body (`class-body`),
  or, in a package's `__init__`, the name of one of its submodules, which importing that submodule
  binds (`rebinding`).
- A read of an attribute that no type of the program's type set, no program class and no class of
  the PySpec models has raises AttributeError. A name that the program writes as an attribute
  anywhere, also by `setattr(o, "n", v)`, a dataclass's annotated field, inherited ones included,
  and a name that a model class declares count as names that an object may have. This covers a plain
  read and `getattr(o, "n")`, but not a read in a program with a computed `getattr` or `setattr`
  (below), or in a module that a value that a model gives may reach: the pass rejects them. A model
  lists the methods and class attributes of its library's classes (`faithful-models`), not the
  attributes that the library sets on an instance, so such a value may have the name. A builtin
  value that outside code passes to a root function has no instance attribute but those that the
  table of types lists for its class (§6.10, *Outside code*), so this covers it too. A program with
  a root function whose parameter's annotation admits a builtin type that the set lacks, e.g.
  `x: object`, gets the same rejection, as an extra one that the claim doesn't rest on.
  `getattr(o, "n", d)` and `hasattr(o, "n")` raise no AttributeError: they keep CPython's meaning,
  the default or the attribute's value, and False or True, and are admitted, also when no type has
  `n`, and in each of these programs.
- In a program that accesses an attribute by a computed name, i.e. with a `getattr`, `hasattr` or
  `setattr` whose name isn't a string literal, what the member rules claim about each access by a
  computed name, about the values that a computed read gives and the objects that a computed write
  changes, and about the reads, calls and writes that follow, e.g. `c.replace()` on the code object
  of `getattr(f, "__co" + "de__")` or `k.m()` after `setattr(k, "m" + "", g)`, rests on
  `computed-attribute-name`, which the verdict lists as unchecked in every module. A program with
  such a `getattr` or `setattr` also gets an extra rejection: a plain read, or a `getattr` with a
  literal name and no default, of a name that no type of the program's type set and no program class
  has. A computed `hasattr` doesn't add it, since it gives only a bool and writes no attribute.
- A call of a method on a receiver whose type the syntax doesn't show may raise TypeError or
  AttributeError, or run a fitting method of a program or model class, or any entry of the list of
  that name whose signature binds the call. Under (L), the lowering must over-approximate the call
  by all of these outcomes.

The member rules read the value of a call of a model function whose declarations all return one
builtin type, e.g. `str`, as a value of that type, with the promotions of the models' element
types: a `float` may be an `int`, a `complex` a `float` or an `int`, and a `bytes` a `bytearray` or
a `memoryview`, which then join the program's type set. Such a value may also be an instance of a
library subclass of its type, which `model-element-types` (§6.10) requires to override none of the
members and special methods that the rules admit on the type; `enum.IntFlag`, `enum.IntEnum` and
`enum.StrEnum` don't satisfy it (`a160_model_int_subclass`). A call of `json.loads`, `json.dumps`, `sys.getrecursionlimit` or
`sys.get_int_max_str_digits` gives one of the types of its entry in the list of builtins
(`Admission.callTypes`), whatever the model declares: a model that narrows `json.loads` to `dict`
doesn't make `json.loads(s).keys()` admitted, since CPython's `json.loads` may give a list
(`r251_stdlib_call_types`, `r285_stdlib_call_narrowing`, `a158_stdlib_call_results`). A call of a
member of `sys` or `json` must bind the PySpec signature
of one of its declarations.

#### Annotations as specs

Later stages read every annotation as a spec, so `annotations` checks every one. This includes
those that CPython 3.12 doesn't evaluate: an annotated assignment inside a function body, and the
dotted name that a string annotation spells, e.g. `"Node"` or `Optional["Node"]`.
The strings among the arguments of `Literal[...]` and in `Annotated`'s metadata aren't read as
forward references: they are values. A `Literal` argument must be a constant. `Annotated`'s
metadata must be a constant, a name or a module's attribute, so that it runs no code. A subscript
counts as `Literal` or `Annotated` by what it resolves to, not by its spelling.
Each name or attribute chain in a type position must stand for a class, a model class, an
admitted typing member or an alias of one, bound once. A bare special form, e.g. `Optional`, is no
type, also as an argument, e.g. `list[Optional]`. A PySpec model's type alias isn't read as a type
yet (`unmodelled-member`).
A string that spells a dotted name gets the checks of that name, as if the name stood there: with
`E = Tuple[()]`, `x: "E"` is rejected as `x: E` is. `typing.get_type_hints` reads a string in the
module of the annotation, so a string in the value of an alias that another module binds isn't
followed (`unmodelled-member`).
A list is a type expression only as `Callable`'s parameters, and `...` only there or as the second
of exactly two arguments of a tuple type, as in `tuple[int, ...]`. A tuple is one only as a
subscript's arguments. So `List[[int]]`, `Optional[...]`, `List[(int, str),]` and `Literal[()]`
are rejected. A subscript of a class that declares no type parameters, e.g. `K[int]` for
`class K(list)`, isn't modelled. `Required[...]` and `NotRequired[...]` may stand only at the top
of an item of a TypedDict class, also inside `Annotated`'s first argument or `ReadOnly[...]`.
An annotation that CPython 3.12 doesn't evaluate may read a name that the module binds after it,
e.g. a class defined after the function. The name stands for that single top-level binding,
which may run after the function, or never. A consumer must not read it in the module's globals
at the point of the declaration. An annotation that CPython 3.12 evaluates must read names bound
before it.
A parameter's constant default must be a value of its annotation read as a spec, with the
promotions of PEP 484 (`bool` to `int`, `int` to `float`): `IntAlias = int` then
`def f(x: IntAlias = "a")` is rejected (`annotations`). `default-annotation` checks the same
default against PyLate v0's own reading of the annotation.
An annotated assignment's constant value must be a value of its annotation read as a spec too, at
any level and also for `self.x: T = c`: `x: int = "a"` is rejected. So must each constant value of
a str key of a dict display that an annotated assignment gives a TypedDict of the program, e.g.
`t: TD = {"x": "a"}` when `TD` declares `x: int`, and each constant that a call gets for an item
when it names such a class by its class statement, an import or a module's attribute, e.g.
`TD(x="a")`.
A later stage may assume an annotation only of a constant that the pass checks this way.
A stub's return annotation is a contract (CGEN-10). The annotations of a root function's
parameters hold when outside code calls it, by the trusted assumption *Outside code* (§6.10's
list, item 4), and the PySpec models' declared types hold by items 8 to 10 of that list. Every
other annotation is a spec that a later stage must check, not assume: e.g. `x: int = f()`,
`t: Optional[TD] = {"x": "a"}`, the keys of a dict display for `t: TD`, a parameter's annotation
at a call in the program, a return annotation, or a field declaration.
A model class in `|` or under a subscript relies on `faithful-models` (§6.10's list, item 8), which
covers its metaclass.

#### The admission rule for PySpec models

A PySpec model stands for a library, so a program must not depend on what the model doesn't
define. The pass checks this with a table of what each model class defines
(`StrataPython/Admission/ModelTable.lean`), built from the PySpec declarations of the models.

These rules rest on the four trusted assumptions about PySpec models of §6.10's list, items 5 and
8 to 10 (`library-runs-no-program-code`, `faithful-models`, `library-finalizers` and
`model-element-types`), which nothing checks. They
bear on the admitted verdict as well as on the hints.

`faithful-models`: a PySpec model describes its library faithfully, as §12.9's assumptions say, so
a model class, with its model bases, lists every method and class attribute that the library's
class has. In detail:
- the MRO that the model gives a model class, restricted to the classes that the model names
  (model classes and standard-library classes), is the library's MRO of that class restricted to
  the same classes. For the library's `class C(X, A)`, where `X` has no model and derives from the
  model class `B`, the library's MRO is `C, X, B, A, object`, so the model must declare
  `class C(B, A)`, whose MRO is `C, B, A, object`. The model `class E(B, Exception)` doesn't
  satisfy it for the library's `class E(Exception, B)`: the library's MRO puts `Exception` and
  `BaseException` before `B`, so CPython's `E.add_note` is `BaseException.add_note`, not
  `B.add_note` (admission test `a159_model_mro_order`, which the pass admits);
- a model module lists every name that the library's module binds;
- a model class's metaclass is the library's: `type`, or, when the model class's MRO holds
  `abc.ABC`, `typing.Protocol` or a class of `collections.abc`, that class's metaclass (PySpec has
  no `metaclass=`);
- a library subclass of a model class that the model doesn't declare adds no member (special
  methods and `__getattr__` included), and every member that it overrides keeps the model's
  declared type and contract. So the rules read a value that the model declares as `C` as an
  instance of `C` or of a model subclass of `C`.
- No value that the library returns, raises, or stores in an object that it hands out reaches a
  module object through any chain of attribute reads, items or iteration, including an exception's
  `__context__` and `__cause__`. CPython 3.12's own `warnings.catch_warnings`, whose `_module`
  holds the warnings module, and `logging.config`, whose exceptions chain through `__context__` to
  an AttributeError whose `obj` is a module, break this assumption. The pass reads no model of
  either module, since both are CPython's (CGEN-9), so it rejects programs that use them
  (`r248_model_of_warnings`, `r160_model_exception_context_chain`). A model of another library
  whose objects hold a module doesn't satisfy it either: the pass admits `w._module` for a model
  object `w` when a model class declares `_module` (`a156_model_object_attribute`).

`library-finalizers`: a library class's finalizer has no effect that the program can observe. The
IR's semantics never frees an object, so it never runs a finalizer (`__del__`).

`model-element-types`: §12.9's *Model values* and *Model returns*, the trust of the element types
of the values that the models give, the same one that the IR's lowering of the models rests on.
Its wording is item 10 of §6.10's list.

An admitted verdict rests on `model-element-types` too, and the verdict says so: `py.admission`
lists the three assumptions under `trustingModels` for every module that a model value may reach
(§6.10). The pass counts these element types as closed only on this trust, never as exact classes:
an element of a `List[float]` may be an `int`, so `.hex()` on it may raise AttributeError. A part
that the program wrote needs no trust: it is a value that the program already held, whose type the
rules follow, so CGEN-10 holds for it anyway. No fact of the admission pass carries the element
types: a module that a model value may reach gets no fact besides `py.admission`, which
`StrataPythonTestExtra/AdmissionTest.lean` checks for every test. A stage that relies on them, the
admission rules included, cites this assumption. Only a conformance test that calls the real library
and checks its returns at depth can keep the assumption honest, and there is none yet. A known
violation: real boto3 responses carry the key `ResponseMetadata`, which none of the output
TypedDicts of Ergo's boto3 models declares. Under this assumption that key may be present, and its
value is open; the generator should declare it.

The rules are:
- `C.extra`, where no model class of `C`'s MRO defines `extra` before a standard-library class,
  is rejected (`model-names`), and so is `getattr(C, "extra", None)`, which reads `C.extra`.
  `type`'s data descriptors, such as `__name__`, count as not defined.
  A field that a model class declares, e.g. `fetch: int`, stops the lookup and counts as not
  defined: it may have a value in the class body, which hides a base's `fetch`.
- A model class may appear only as a callee (`C(...)`), as the base of an attribute read
  (`C.name`), in an annotation, as an `except` type, as a class that `isinstance` or
  `issubclass` tests against, or as a class base. Any other use, such as `k = C` or `f(C)`, is
  rejected (`model-names`), because the pass could no longer see `k.extra`. `C[int]` and
  `C().Inner` are rejected too. Importing a model class is not a use.
- A model type alias may appear only in an annotation (`model-names`), and even there the rules
  don't read it as a type yet (`unmodelled-member`, see "Annotations as specs").
- A name that a model imports from another module gets the by-design rule of the member that it
  imports, also through a chain of model imports, and so does a class variable of a model class
  that is bound to such a name, at any depth of nested classes and through model bases. For
  example, if the model of `lib` imports `sys.setrecursionlimit` as `sr`, then `lib.sr(10)`,
  `from lib import sr` and, for a model class `C` with `K = sr`, `lib.C.K(10)` are rejected
  (`introspection`), as `sys.setrecursionlimit(10)` is. A class variable bound to a builtin that
  the by-design rules deny, e.g. `K = eval`, gets that builtin's rule. A model class whose MRO, or
  a class nested in a class of its MRO at any depth, binds such a class variable is rejected
  wherever the program names it other than as the base of an attribute read, e.g. in
  `except lib.E as e`: a read through an instance, `e.K`, reaches the member too
  (`r250_model_class_variable_denials`). An instance may also reach the program without its class
  named, e.g. in `except Exception as e`, through a model base class, or as a root function's
  argument. So while the models have such a class, every module that a model value may reach is
  rejected (`r283_model_denial_unnamed`, `r284_model_denial_base`).
- A model class whose MRO the pass can't compute, e.g. one with a standard-library base such as
  `enum.Enum`, which the pass doesn't model, is rejected wherever the program names it, also as
  the base of an attribute read (`model-names`): the pass doesn't know what its instances read.
  So is every model class whose MRO holds a class in which such a class is nested, at any depth.
  And while the models have such a class, every module that a model value may reach is rejected,
  as above (`r301_model_unknown_mro`).
- A model function or method may only be called (`model-names`). Any other use, e.g. `call(lib.f)`,
  `[lib.f]` or `lib.f.cache`, would give code that the rules don't see a value that the model
  doesn't describe.
- A value that may be a program callable, passed to a model call or written into a value that the
  models give, is rejected (`model-callbacks`), since the library may call it (§6.10, item 5). In
  each overload that a call of a model function, method or class may pick:
  - A scalar parameter takes any argument: its declared type has only literals, `None`, `int`,
    `float`, `complex`, `bool`, `str`, `bytes`, `bytearray` and model classes without a metaclass of
    their own, with no type arguments, and the IR's requires clause tests it.
  - A schema-closed parameter, whose type at every depth is such a scalar, a `List`, `Sequence`,
    `Dict` or `Mapping` of schema-closed types, or a TypedDict of schema-closed members, takes a
    display whose parts the types of their positions take, since the requires clause tests every
    element, key and value (§12.3). A TypedDict position takes only a dict display whose keys are
    literal strings that it declares, since the clause doesn't test the other keys. It also takes
    the name of a list or a dict of scalars that a function binds once to a display, or of a dict
    that it binds once to a dict comprehension, and passes from its own body (a module-level name
    takes only constants, `r293_model_module_name`),
    writes only in statements before the call's own, in the function's body and outside every
    loop around the call,
    and reads elsewhere only by pure reads, anywhere, lambdas included, where the name itself
    stands in the position, so that no write hides in them (`r292_model_hidden_writes`): the
    whole argument of `len` or the first argument of `isinstance`, an iteration, an operand of a
    chain of `in` and `not in` that is the chain's last or whose next operand is a constant or a
    display (the next operand's `__contains__` receives it and may keep it, as in `xs in b` or
    `"a" in xs in b`, `r295_model_contains_operand`; `a173_model_chained_in`), a subscript load, or a call of
    `keys`, `values`, `items`, `get`, `count`, `index` or `copy`. A name bound once to a dict
    comprehension passes only at a parameter whose every part with type arguments is a mapping,
    e.g. `Optional[Dict[str, bool]]` but not `Union[List[str], Dict[str, bool]]`
    (`a175_model_dict_comprehension_names`, `r299_model_dict_comprehension_names`). No read gives
    a name or another call the container, a view or a copy of it: a scalar read (a subscript load, or `get`, `count`
    or `index`) stands only in a comparison, a `not`, `and` or `or`, or a test, and a view or a
    copy (`keys`, `values`, `items` or `copy`) only as an iteration's source, a comparison's operand
    or a whole statement. A read inside a comprehension counts only if an eager builtin, e.g.
    `all`, consumes the comprehension at once (`a171_model_dict_reads`; `r291_model_dict_escapes`
    rejects a copy bound to a name, a view passed to `print`, and a generator expression). Inside
    the call, the name passes only at the call's argument positions: an argument, a keyword
    argument's value, or an element of a display argument, through displays only, and never inside
    `*x` or `**x`. Any other occurrence inside the call counts as one outside it, so
    `take(d, keep(d))` and `take(d, [stash([d])])` are rejected (`r300_model_call_escapes`). A
    TypedDict's `Required`, `NotRequired` and `ReadOnly` members are read as their types. So
    `report(total, failed, streaming)` for `report(total: int, failed: List[str], streaming:
    List[str])` and `call(region, {"TableName": name})` are admitted (`a170_model_schema_arguments`),
    and an undeclared key, a TypedDict by name, a list written after the call, also in the call's
    own statement, e.g. `xs.append(f) if lib.g(xs) else None`, which runs `lib.g(xs)` first, and a
    list of lists by name are rejected (`r289_model_schema_callbacks`).
  - Any other parameter, e.g. one whose type holds `Any`, `object`, a type variable, `Callable`,
    `Exception` or a lazy type, takes only constants and displays of constants. So a generator
    passed to a model call stays rejected: a lazy type is an open parameter. So `lib.upload("f", 1)` is
    admitted, and `lib.upload("f", progress)`, `lib.upload("f", [progress])` and
    `lib.upload("f", xs.append)` are rejected (`r286_model_callbacks`,
    `a167_model_callback_constants`). An exception carries any objects in its `args` and
    attributes (`r287_model_callback_exceptions`).

  `*x` and `**x` reach every parameter that they may fill. A mutating method call, e.g. `append`, an
  attribute or item store and `x += v`, on a value that the models give, through a name or a chain
  that the rules resolve, or through a read of a name that may get a binding whose value holds a
  model call anywhere, take only constants and displays of constants (`buf = lib.get_buffer();
  buf.append(done)` is rejected). So does a call of a mutating method through its builtin class,
  `list`, `dict` or `set`, for its first argument, e.g. `list.append(buf, done)`, and so does an
  item store's key, e.g. `f` in `d[f] = 1`. A `for`, `with` or comprehension target that stores into
  a value that the models give is rejected whatever it binds, e.g. `for c.a in [f]`
  (`r337_model_written_program_values`).
  Such a binding is an assignment, chained or not, an annotated or augmented assignment or a walrus
  whose value holds one, e.g. `lib.mk()`, `[lib.mk()]`, `lib.mk_list()[0]` or `wrap(lib.mk())`, and
  a `for`, a comprehension or a `with` whose iterable or context does; every name of its target
  counts. A call counts whatever its declared result: a value declared `int` or `str` may be an
  instance of a library subclass that takes attributes, so `x = lib.count(); x.a = f`,
  `setattr(lib.count(), "a", f)` and `lib.count()[0] = f` are rejected. A binding whose value may be
  or hold a read of such a name counts too, e.g. `y = x`, `y = [x]`, `n = x.nxt` or `for y in x`. An
  augmented assignment counts too: a library subclass of a declared builtin may add a reflected
  method that the builtin lacks, e.g. `__radd__` on a subclass of `str`, so `x = ""; x += lib.name()` may give
  `x` the library's object. The rule reads a name's bindings in any order, so each line of
  `total += lib.count(); total += lib.count()` is rejected even when `count` gives an `int`, and so
  is one such line alone.
  A read gets the bindings that CPython 3.12 resolves it to, so a binding of the same name in
  another scope doesn't change it, and a read in a class body gets the class's bindings and the
  module's (`r329_model_value_reads`). In a module that a model value may reach, a `setattr` call
  with a starred argument among its first three is rejected, whatever its receiver
  (`r326_model_setattr_value`). A call or a write that the rules don't resolve, e.g.
  `job.run(progress)` for a variable `job`, falls to the analysis-based rule `model-callbacks`,
  which is unchecked in every module that a model value may reach
  (`a168_model_callbacks_unresolved`). The rule relies on the class rules: a program subclass of
  `int`, `float`, `complex`, `bool` or a model class is rejected (`computed-base`), and so is any
  use of `bytes` and `bytearray` (`unmodelled-builtin`, `raw-memory`). A program subclass of `str`
  defines no name that `str` has and, like every program class whose MRO holds a builtin class
  other than `object`, no `__call__` (`mro-bypass`, `r288_call_on_builtin_subclass`). So a value at
  a scalar position can't be called as program code. A plain program class may define `__call__`
  (`a169_program_call`). The other dunders of a `str` subclass, e.g. `__index__` or `__str__`, fall
  under the half of §6.10's item 5 that stays a trust.
- `p.q`, where `p.q` is a model submodule, is that submodule only if a top-level statement before
  it loads `p.q` (`import p.q`, `from p.q import x` or `from p import q`), and the model of `p`
  doesn't bind `q`; otherwise it is rejected (`model-names`). A package's attribute names its
  submodule only once something loads the submodule, and a package that binds `q` while it runs,
  e.g. by `from .q import q`, keeps that binding.
- A name whose bindings don't agree on whether it stands for a model module or class, e.g.
  `from lib import C` and `C = 5`, is rejected (`model-names`). So is a name that some binding,
  in any scope, ties to a model, if a function stores it through `global`, if it is a local, or
  if the module doesn't bind it at module level.
- A write to an attribute of a model class, such as `C.x = 1`, is rejected (`rigid-shapes`).
- A stub that returns a model class, such as `def f() -> C: ...`, is rejected (`stub-contract`)
  unless the types of the fields that `C` and its model bases declare are closed: no `Any`,
  `object`, lazy type such as `Iterator[int]` or generic without type arguments, and no name that
  the table doesn't declare as a class or a type alias, such as a type variable. The classes that
  `C`'s class variables name, its nested classes and its model subclasses must be closed too. A
  base other than `object` or a model class, or a class variable bound to anything else, makes `C`
  open. A model class in a stub's parameter annotation needn't be closed.
- A value that a model gives the program must have a closed type too (`model-contract`, CGEN-10):
  a call of a model function or method whose return type is open, e.g. `Any`, `object` or a
  missing annotation, is rejected, and so is a call of a model class that a stub couldn't
  return, e.g. `lib.A()` when `def f() -> lib.A: ...` is rejected. A return type `None` counts
  as open too, because the IR states nothing about the value that such a call gives: `r = lib.f()`
  is rejected for `def f() -> None`, but `lib.f()` alone, whose value the program discards, is
  admitted. `None` in a union, e.g. `-> int | None`, is closed: the IR states the union. A model
  class is open when a method's return type is, `None` included, as well as for the reasons
  above. The string arguments of a call pick
  among a function's overloads: `connect("storage")` needs only the overload that admits
  `"storage"`, and a call that no literal decides needs all of them. A read of a field of a model
  exception that `except ... as e` caught, e.g. `e.response`, is rejected when the field's type
  is open. A read of a field whose type is closed falls to `model-special-methods` (below).
- Below the top level of a value that a call returns or of a field's value, whether a model's type
  is open is decided the same way for both: the type is open when something that it can hold is
  open, as for the stub rule above. The element types of a generic, e.g. the `int`s of a
  `List[int]`, and the values of a TypedDict's declared keys count as their declared types by the
  trusted assumption `model-element-types`; the IR states none of them. At the top level, the two
  positions differ. A returned value needs a test in the IR's return clause, so `None` alone,
  `Any` and an atom without a test are open. A field's value needs nothing from the IR: a
  TypedDict field rests on the trust alone, since the IR records it as `{expr = "TypedDict"}`,
  which states nothing (§12.10). A field whose type nests type arguments deeper than 16 levels,
  where the IR's record of it stops, is open too. That is a conservative choice, which soundness
  doesn't need.
- A TypedDict in a model is closed in its declared keys when the types of their values are closed,
  e.g. `TypedDict('R', {'Name': Required[str], 'Count': NotRequired[int]})`, also as a field's
  type. This rests on the trusted assumption `model-element-types`: the dict has every required
  key, and each declared key's value has its declared type, but keys that the model doesn't
  declare may be present, with values of any type. A key that may be missing (`total=False` or
  `NotRequired`) is allowed, so a read of it may raise KeyError: PyLate v0 lets `t["Count"]` raise
  KeyError for a TypedDict parameter `t`. For a dict that a model gives, the analysis-based rule
  `model-special-methods` covers its reads, and every operation on it that may see a key that the
  TypedDict doesn't declare: iteration over its keys or values, `r.items()`, `len(r)`, `"k" in r`,
  and `r[k]` for a key `k` that it doesn't declare. A later stage checks it. A TypedDict in a
  program's stub stays open.
- The pass decides whether a model value's type is open at the call that gives the value to the
  program, such as `lib.f()` or `lib.C()`, and never counts a later read of what the value holds
  as closed. The trust covers only the parts that the library made. For example, with a model
  class `C` that declares `xs: List[int]` and a method `get_xs` that returns it:
  ```python
  c = lib.C()
  c.xs.append("s")
  last = c.get_xs()[-1]  # "s", if the library's get_xs returns self.xs
  ys = c.xs
  ys.append("t")
  first = c.xs[0]  # "t", if c.xs was empty
  ```
  CGEN-10 holds for `"s"` and `"t"`: they are values that the program already held. But they
  keep the type that the program gave them, so the pass doesn't count `c.get_xs()[-1]` or
  `c.xs[0]` as an `int`. Each read is an operation on a model value that the syntactic rules don't
  check, so it falls to `model-special-methods`. The program may also have written a value before
  it reaches a parameter that a model class annotates, or the field of a caught model exception,
  e.g. `e.code`, since the library raised the exception. There the pass only rejects a declared
  type that is open. A closed one counts for nothing: the value, and every read of what it holds,
  falls to `model-special-methods` too. The later stage that checks `model-special-methods` must
  treat any program write that may reach the value, through an alias, a call that receives it, or
  a stored reference, as a write, before it relies on a declared element type. Tests pin these
  programs (`StrataPythonTest/Admission/admission_tests/a101_model_element_types.py`), and so do
  programs in which a value that the program stored reaches a field or a later return of a model
  method or function, directly, through an alias, an argument or a stored reference (`a102` to
  `a109` in the same folder). With a stand-in library, CPython 3.12 raises AttributeError or
  RuntimeError in each of `a102` to `a109`: the value that the program stored keeps its own type.
- A program class whose base is a model class is rejected (`computed-base`, not yet), so no
  program class shares an MRO with a model class. This also rejects `super().extra` in a
  subclass of `C`, and class keywords such as `class Mine(C, flag=1)`. If subclasses of model
  classes are ever admitted, these must stay rejected:
  - a subclass that overrides, with a descriptor such as a property, a field that the model
    declares or an attribute that the model's clauses read;
  - a subclass that defines `__getattribute__`, `__getattr__`, `__setattr__` or `__delattr__`.
    It reads or stores attributes elsewhere than `py.instanceState` and `py.attrLoc` say, so the
    frames and the check of `OLD` (§12.4) would be wrong;
  - a class that derives from `C` and from `type` or `types.ModuleType`. It makes classes or
    modules that are instances of `C`, and the frames don't hold their attributes (§12.5).
- `vars(c)` and `c.__dict__` are rejected for every object (`dynamic-code`, `rigid-shapes`), an
  instance `c` of a model class included.
- An operation that CPython performs through a special method of an instance of a model class
  may run a method that the model doesn't define. CPython looks the method up on the type, so the
  model's synthesized `__getattr__` never runs. The rules find the method as CPython does. It is
  the method that CPython looks up first: `bool(C())` needs `__bool__` even when `C`'s model
  defines `__len__`, and `1 + C()` needs `__radd__`. Where CPython uses several methods, each one
  counts: `with` uses `__enter__` and `__exit__`. CPython walks the instance's MRO, and the first
  class whose own dict holds the name answers. That class must be a model class: a class without
  a model, such as `object` or `dict`, stops the walk. An overloaded method and an implicit
  `__hash__ = None` stop it too, and count as not defined.
  - On a fresh instance, such as `len(C())`, `next(C())`, `{C(): 1}` or `print(C())`, which calls
    `str`, the pass rejects the operation when the method isn't defined (`model-special-methods`).
    It checks exactly these operations (`Admission.Model.Operation.checkedByPass`): every binary
    operator and comparison, on either side, and `divmod`; `len`; `iter`, `for`, a
    comprehension, `a, b = x`, `async for` and `next`; `in` on either side, also
    `C() in [a, b]`; subscript read, write and delete; a call; `with` and `async with`; truth
    tests (`if`, `while`, `assert`, `not`, `and`, `or`, a conditional expression, `bool`); `hash`
    and use as a dict key or a set element; `str`, `print`, `repr`, `ascii`, `format` and
    f-strings; `int`, `float`, `complex`, `bytes`, `abs`, `round`, `reversed` and `callable`;
    `list`, `tuple`, `sorted`, `set`, `frozenset`, `sum`, `enumerate` and `zip` of it, and `*x`;
    unary `-`, `+` and `~`; attribute assignment and deletion (`C().x = 1`, `del C().x`);
    `await`; and the descriptor protocol of an instance stored as a class attribute
    (`__set_name__`, `__get__`, `__set__`, `__delete__`). `s % C()` and `str(C(), encoding)` are
    always rejected: the methods that they use depend on the format or the encoding.
  - Every other operation on an instance of a model class is the analysis-based rule
    `model-special-methods`, which no analysis checks yet: the verdict lists it as unchecked, and
    a later stage must check it. Examples are an operation on a variable that holds an instance,
    one inside a builtin or a container, as `sorted([C(), C()])` compares with `<` and
    `[C()] == [C()]` compares the elements, `xs[C()]`, which calls `__index__`,
    `isinstance(C(), Iterable)`, and `{**C()}` or `range(C())`. A standard-library
    module without a model, such as `copy`, is rejected anyway (CGEN-9). The same rule covers a
    read of an attribute through an instance of a model class, or through another value that the
    syntax doesn't resolve, e.g. `c.Inner.nope` after `c = lib.C()`. It also covers every value
    that the program gets from an instance of a model class, or from a value that a model
    function gives, after the call that gave it, e.g. `c.xs[0]` or `c.m()` after `c = lib.C()`,
    and `lib.f()[0]`. For a model exception `e` that a handler catches, these are `e.args`, the
    result of `e.get()`, a field such as `e.code`, and `e` passed on, also when
    `except Exception as x` catches it. And it covers a read of a key that may be missing from a
    dict whose model type is a TypedDict, e.g. `lib.get()["Count"]`, which may raise KeyError, and
    every operation on such a dict that may see a key that the TypedDict doesn't declare.

#### The admission rules for scripts that call AWS through `call_boto3`

A script that calls AWS only through `call_boto3`, a function that the program running the script
provides, reaches the pipeline after a call rewrite: each `call_boto3(service_name="…", operation_name="…", …)` becomes a
call of a function of a PySpec model of that operation, which the rewrite imports at the start of
the module, after any module docstring and `from __future__` imports. `StrataPython/Admission/AwsScript.lean` checks the rewritten module next to the admission
pass, with these rules, each on the AST alone (so far only the tests call it; the verify command
will call it next to `Admission.check`):

| Rule | Rejects |
|---|---|
| `call-boto3-reference` | the identifier `call_boto3` anywhere (`AstWalk.identifiers`): a reference that the rewrite left, so the script would reach the function that the program running the script provides |
| `aws-sdk-import` | an import that names `boto3` or `botocore`, also when a model of it is given |
| `script-shape` | a module body other than imports, then top-level defs with distinct names, then the bare call `main()`; a def of `main` other than `def main():` with no parameters, defaults, decorators, type parameters or return annotation, and the identifier `main` anywhere else; a helper (any other def) with parameters other than plain positional ones, a default, a decorator, a type parameter, an annotation, a name that starts and ends with `__`, or a def, class, lambda, generator expression, type alias, annotated assignment or loop inside it; a helper's name anywhere but at its def and as the callee of one call in `main`, with exactly its positional arguments, none starred, and no keywords, outside any def, lambda, generator expression, class, type alias or annotated assignment inside `main`; and `yield`, `yield from` or `await` |
| `literal-attribute-name` | `getattr`, `hasattr` or `setattr` other than as a callee with a str constant as the attribute's name, and `delattr` |
| `output-channel` | a name of a builtin that writes output or exits with a message: `print`, `input`, `open`, `breakpoint`, `SystemExit`, and `site`'s `help`, `exit`, `quit`, `copyright`, `credits` and `license` |

So, in an admitted script, no code reads, calls or rebinds `call_boto3`, the script reaches AWS
only through the rewritten calls, `main` is bound once by its def and called once, by the module's
last statement, and each helper is bound once by its def and used in the source only by its one
call in `main`.
These claims also rest on rules of the admission pass, which reject the other ways to reach a
module's names: e.g. `globals()`, `vars()`, `__globals__`, `__dict__`, frames, `sys.modules`,
`__import__`, the `builtins` module, attribute names spelled with a dunder, `global` and
`nonlocal`, and a def that rebinds a builtin. `StrataPythonTestExtra/AdmissionAwsScriptTest.lean`
pins both checks' verdicts on each such construct (`StrataPythonTest/Admission/aws_scripts/`), so a
change of the admission pass that admits one fails the test.

PyHard's verdict also rests on the call rewrite for one fact: the script itself doesn't import the
AWS models, so every import of them in the module is the rewrite's own. The AWS models exist only
for verification. If the script imported them itself, the import would fail when the script runs,
but PyHard would verify the script as if the import worked. Neither check can tell the rewrite's
import from one that the script wrote. PyHard's call rewrite gives the fact: the AWS models' module
is named `_pyhard_aws`, and the rewrite refuses an original script with any identifier that starts
with `_pyhard_`, import paths and aliases included. It inserts its own import only when it rewrites
a call. A caller that checks a module that another tool rewrote must establish the same fact
itself.

The script also writes output only through the functions of its task model, on four conditions:
- verification proves that no exception escapes `main`;
- the admission pass rejects the other ways to write output, e.g. `sys.stdout`, `sys.stderr`,
  `logging` and `warnings`; the corpus pins each one, so a change of the admission pass that admits
  one fails the test;
- the program that runs the script ignores warnings (CPython writes some warnings to stderr, e.g.
  for `~` on a bool or an invalid escape in a string);
- the only models are the task model and the AWS models, because a model of another module may
  stand for code that writes output.

Neither check can establish the last two conditions. In PyHard, the program that runs the script
ignores every warning while it compiles and runs the script. The verify command will give the checks
only the models that the runtime lists: its task models and the module of AWS models that the call
rewrite imports. The runtime is a folder of files that PyHard pins by their sha256: the task models,
the AWS data from which PyHard generates the AWS models, and a manifest that lists them.

The `script-shape` rule guarantees one call of each helper in the source, but not that this call is
still in the IR. The inlining stage (`StrataPython/Dyn/Inline.lean`) inlines each helper at that
call. It checks its own conditions on the IR and refuses a script that breaks one, e.g. a script
whose only call of a helper is in a handler that the translator drops as unreachable, or whose
`main` holds a lambda or a nested def, which become functions of their own.

A comprehension can't hold a `try`, so a script that handles each element's error separately does
it in a helper:

```python
def table_names(region):
    try:
        page = _pyhard_call_dynamodb_ListTables(region_name=region, params={"Limit": 10})
    except Exception:
        return []
    return [name for name in page.get("TableNames", [])]

def main():
    ...
    listings = [(region, table_names(region)) for region in regions]
```

## 12. Contracts and PySpec models

PySpec (`StrataPython/Specs/`) describes a library without its code. A PySpec model is a Python
module whose functions have no body. A function's contract is made of `assert` statements and
the decorators `@requires`, `@admit`, `@admit_raise`, `@ensures` and `@modifies`. A class may
have the decorators `@invariant` and `@exhaustive`. A module may declare ghosts with
`ghost(...)`. `Specs.lean` reads a model into an array of `Signature`s. This section gives the
rules by which a translation from PySpec represents each construct of that array in Dyn. It
builds on Dyn's contracts (`docs/Dyn.md` §1: *Contracts*, *Extern functions*,
*Frames*, *Ghost state*) and on Python's operations for contracts (§2). It does not lower
anything to Strata Core.

The translation from PySpec (§12.13) comes with changes to PySpec: those that `py.invariants`
needs (§12.6), and those that make what `Specs.lean` drops visible to the translation (§12.7).
The admission work provides the admission rules of §12.11, the model's part included. This
section left two questions to the translation, which §12.13 answers:

* What the translation does when names from two model modules clash. For example, a function
  `put_item` of the module `servicelib.Storage` and a method `put_item` of a class `Storage` of
  the module `servicelib` would both be `@servicelib.Storage.put_item` (§12.1).
* Whether an `@admit` on an overload stub rejects the model, as ToLaurel's `unsupportedAdmit`
  does, or becomes a `free ensures` clause that applies only when the dispatch argument is the
  stub's literal.

*PySpec's meaning* of a clause is the CPython 3.12 meaning of the Python source that it came
from, except where `Specs.lean` already fixed another meaning. For example, `Specs.lean` turns
both `x == None` and `x is None` into one form, and that form means identity. A declared type
means what PEP 484 says: the values that a type checker accepts for it. For example, `x: float`
accepts an `int`.

**The direction rule.** Nothing checks a model's clauses against code, so they are trusted.
Each rule below therefore errs in one direction only:

* A `requires` clause may be stronger than PySpec's meaning, never weaker. A weaker one would
  make the model's `free ensures` clauses trusted at calls that the modeler never covered.
* A `free ensures` clause may be weaker than PySpec's meaning, never stronger.
* A frame may be larger than PySpec's meaning, never smaller. A smaller one would let a consumer
  assume that a location keeps its value where the library may change it.

The exceptions are the trusted modeling assumptions of §12.9.

### 12.1 The model module

* **Module.** A model module, such as `servicelib.Storage`, is a Dyn module of the same name.
  It holds an extern for each function and method, its ghosts, and its module body
  `@|servicelib.Storage.<module>|`, a defined function. A verifier takes the model's modules
  together with the program's, and the program's `py.importModule("servicelib.Storage")` runs
  the module body. The model stands for the library, as PySpec already assumes.
* **Module body.** It is a module body as §5.2 describes. It sets `__name__`, but not `__doc__`:
  the model's docstring isn't the library's, so the module's `__getattr__` makes `__doc__` an
  unknown value, as for any name that the model leaves out. It binds each function's global
  cell to `py.mkClosure[[]](@servicelib.Storage.f, "f", "servicelib.Storage")`. It builds each
  class with `__build_class__` (§6.7). It binds the module's `__getattr__` (below). It binds
  each name that the source imports from another model module, such as `from .Storage import
  Storage`, with `py.importFrom`. It binds no name that the source imports from the standard
  library, such as `Dict` from `typing`: the module's `__getattr__` makes such a name an
  unknown value.
* **The module body never raises.** This is about the IR module body that the translation
  writes. An exception there would make all code after `import servicelib` unreachable to a
  verifier. So the body uses only the names that the model defines, the builtins and other
  model modules. The translation rejects a model whose body would need anything else, such as
  an unresolved base or class variable. An import cycle between model modules rejects the
  model too: a `py.importFrom` of a name that the other module has not bound yet would raise
  `ImportError`. The IR module body evaluates no annotations: PySpec reads them as the types
  of a stub file, so an annotation such as `-> C` inside the class `C` means `C`, although
  CPython would raise `NameError` evaluating it there.
* **What PySpec reads.** The model's module body must not run code that PySpec doesn't read,
  since that code could raise, such as `1 // 0`, or change what the model means, such as
  `setattr(typing, 'Unpack', dict)`. So PySpec rejects:
  * an expression statement at module level, other than a constant or a `ghost(...)` form;
  * an expression statement in a class body, other than a constant;
  * a value of a class field other than an int, bool, float or `None` literal, such as
    `x: int = f()`;
  * an assignment whose value has a `|` that CPython can't evaluate, such as `"Foo" | int`
    or `None | None`;
  * a binding of a name that PySpec reads as its own form, such as `requires` or `ghost`, or of
    `Exception`, which a class base reads as the builtin.
  * a private name `__x` in a class body, which CPython renames to `_C__x`, as a name, an
    attribute, a `def`, `class` or parameter name, or in an annotation or a default, also in
    the body's functions and lambdas;
  * an argument of a `ghost(...)` form or a contract decorator that runs at import, but that
    PySpec doesn't read: a `**` mapping, an argument after the first that is neither a lambda
    nor a constant, or a default value of a lambda's parameter, such as
    `@requires(lambda x=f(): x > 0)`;
  * a `|` in a ghost's `type=` that CPython can't evaluate, as in an assignment;
  * a name in an annotation, a default, a decorator or a base in a class body that the class
    body bound before it: after `K = B`, CPython reads `def get(self) -> K` as returning a `B`,
    but PySpec reads the module's `K`;
  * an unquoted name of a class in its own body, or in the body of a class nested in it, when
    the name had a binding before the class statement, such as a builtin or an import:
    in `class TimeoutError(Exception)`, CPython reads `-> TimeoutError` as the builtin, but
    PySpec reads the model class; `-> "TimeoutError"` names the model class in both;
  * an import of a module that PySpec models itself, such as `typing`, when the search path has
    its own module or package of that name, as a source or a compiled file, which CPython
    imports instead.

  PySpec reads annotations as a stub does (PEP 484), so an annotation that only raises at
  import is accepted. For example, `def clone(self) -> C` in the body of `class C` raises
  `NameError` in CPython 3.12 when `C` has no earlier binding, and PySpec reads it as returning a
  `C`. The `init=` of a function's `@ghost`, other than a constant, runs at import, but PySpec
  reads it when the function is called, so PySpec records it as a dropped clause.

  The rules on a binding of PySpec's own forms and on private names are known completeness
  gaps. They reject a model of a library that defines such a name itself, such as `requires`
  in `importlib.metadata`, and a model class with private members.
* **Function or method.** It is an extern that takes `(%args.0 : py.Value, %kwargs.0 :
  py.Value)` and returns `base.Except(py.Value, py.Value)`, as a translated function does (§3).
  The method `put_item` of the class `Storage` of the module `servicelib.Storage` is
  `@servicelib.Storage.Storage.put_item`. A method's receiver is position 0 of `%args`.
* **Class.** It is a class body function, such as `@|servicelib.Storage.Storage.<body>|`, which
  binds `ns` from its first argument, as a translated class body does (§6.7). Like a translated
  class body, it first stores `__module__`, a read of `__name__`, and `__qualname__`, such as
  `"Storage"`. Then it stores in `ns` the synthesized `__init__` and `__getattr__` (below), and
  then, in source order, its methods' closures, its fields' values, its class variables and its
  nested classes; PySpec records where each one is. The class body must bind each name only
  once, so that the class's facts and its namespace agree. A field's value, as in `x: int = 0`,
  must have the field's type, and the field's name must not be a dunder name such as
  `__slots__`. A class variable `X = Y` reads `Y` as CPython's class body does: from the
  namespace as bound so far, then the module's globals, then the builtins. The class body
  carries the class's facts (§12.10).
* **Nested class.** A class nested in a class, such as `_Exceptions` in the class `Database` of
  the module `servicelib.Database`, is built in the outer class's body, as CPython builds it,
  and stored in the outer class's namespace. Its `__qualname__` is `"Database._Exceptions"`. Its
  name is its real path, such as `servicelib.Database.Database._Exceptions`, in its functions'
  names and in facts. Generated code reads it through its outer class: the outer class's entry
  in its module's dict, and then `py.attr(outer, "_Exceptions")`.
* **Overloaded methods.** An `@overload` method inside a class, `__init__` included, is not a
  dispatch, and PySpec gives it no procedure. The class body binds its name to a synthesized
  extern, such as `@servicelib.Storage.Storage.m`, with no clause and no frame. So a call of it
  accepts any arguments, returns an unknown value and may change any location. That is weaker
  than the stubs' contracts, so it is sound. Binding nothing would be unsound: `obj.m` would
  then find a model base's method `m`, and a consumer would trust that method's contract. Under
  `@exhaustive`, the class's `__getattr__` accepts the name too (below). A contract on such a
  stub, or an `assert`, `if` or `for` in its body, rejects the model, since nothing would carry
  it.
* **A name defined twice.** Two plain definitions of one method name in a class reject the
  model: `Specs.lean` reports "C.m is already defined".
* **A stub's `__init__`.** It is a method like any other: `Specs.lean` reads its parameters, its
  asserts and its decorators. Its `self.f = self._C()` assignments declare fields (§12.10), and
  they are not part of its contract. ToLaurel gives it its own procedure too, but neither Laurel
  front end checks that procedure's contract at any call yet. The card "Laurel front ends: Check
  model constructor contracts" tracks this.
* **Synthesized `__init__`.** When neither the class's stub nor a model base's stub defines
  `__init__`, plainly or as overloads, the class gets a synthesized extern `__init__`. When a model
  base's stub defines one, the class inherits it, as CPython does, and gets none. An overloaded
  `__init__` is bound as *Overloaded methods* says, not to a synthesized `__init__`, whose frame
  would leave out the stubs' `@modifies` targets. The synthesized `__init__` accepts any arguments
  after its receiver. Like every method, it has its receiver's presence clause, `requires "'self' is
  required"` (§12.2), and its receiver's declared type (§12.3). Its clause `free ensures
  "synthesized __init__ of 'C'"` says that it returns `None` when it returns, and its frame is the
  model frame (§12.5). Without it, `Storage("x")` would raise `TypeError`, since `object.__init__`
  takes no arguments, and make the code after it unreachable.
* **Unmodeled names.** The module body binds a module `__getattr__` (PEP 562), and each class
  body stores a class `__getattr__`. Each is a synthesized extern with no `ensures` clause and
  the frame `writes()`. They cover a module's names and an instance's names: a name that the
  model does not define, such as `servicelib.extra` or `obj.extra`, is an unknown value, as
  PySpec makes it. Without them, `servicelib.extra()` or `obj.extra()` would raise
  `AttributeError` in the model, even where the real library has the name.
* **Names that `__getattr__` does not cover.** A class's own names, such as `C.extra`, and names
  read through `super()`, such as `super().extra`, are not covered. CPython looks a missing class
  attribute up only on the metaclass, and `super()` looks a name up only in the class
  dictionaries along the MRO, so neither calls the class's `__getattr__`. So in the model, both
  raise `AttributeError`, even where the real library has the name. By §12.9, the library has
  such a name only through a class without a model or through the metaclass. A synthesized metaclass
  with a `__getattr__` would cover `C.extra`, but it is unsound: a model class with an ABC base
  would get a metaclass conflict, and `type(C) is type` would be false. A program that reads
  such a name is not admitted (§12.11), and the model raises `AttributeError` there, as
  `ContractModelTest` pins.
* **`@exhaustive`.** It is not a decorator that the class statement applies. It gives the
  class's `__getattr__` the clause `requires "Unknown method of 'C'"`. It holds when the name
  is defined and is one of the fields that the class or one of its model base classes declares,
  or the name of an overloaded method of one of them: `py.isDefined(name)`, and then
  `py.strIsOneOf(name, names…)`. So an unlisted name is an obligation of the caller, as V1's
  static error is, never a trusted `AttributeError`.
* **Overloads.** The overloads of a module function `connect` become one synthesized extern
  `@servicelib.connect`. Overloads of a method are not dispatched (*Overloaded methods*,
  above). PySpec doesn't read an `@overload` stub's body, so an `assert`, `if` or `for` in it,
  at any depth, rejects the model. So does a stub whose first parameter isn't positional or
  has another name than the first stub's. Step 4 drops each stub's presence and type clauses of
  the parameter named like the first stub's first parameter, and the dispatch argument reads
  that name, so such a stub would lose the clauses of its own parameter of that name. A base
  whose first parameter isn't positional or has another name rejects the model too: calls bind
  to the base at run time, so with stubs `put(kind: Literal["a"])` and a base `put(mode: str)`,
  `put(mode="a")` meets the base's clauses but not the dispatch on `kind`. Let `v`
  be the dispatch argument, `py.argOf(%args.0, %kwargs.0, 0, paramName,
  py.undef(paramName))`. When the module has no
  non-overload `connect`, the extern has, in this order:
  1. the binding clause of §12.2, once and with no condition, when all the stubs have the same
     parameters;
  2. the presence clause of §12.2 for the dispatch parameter, so that the next clause tests a
     value that is defined;
  3. the dispatch clause, `requires "'connect' called with unknown string"`, which is
     `py.strIsOneOf(v, lit₁, …)`;
  4. for each stub `i`, its clauses for its own parameters, each as a `requires` clause that
     applies only when `v == litᵢ`: its binding clause, unless it came first, then its presence
     clauses, its declared types, its schemas and its preconditions, as §12.2 orders them. The
     dispatch parameter's presence and type are steps 2 and 3, so they are not repeated. Each
     clause reads a parameter with `py.argOf` at the stub's own position and name, and its
     message is the stub's message with " for 'litᵢ'" added, such as `"'region' is required for
     'storage'"`. These clauses rely on the dispatch clause, which made `v` an exact `str`.
     ToLaurel drops a stub's preconditions; keeping them is stronger, so it is sound;
  5. for each stub, `free ensures "overload of 'connect' for 'litᵢ'"`: on `ok r`, if `v ==
     litᵢ`, then `r` passes the test of a return type for `Cᵢ` (§12.3), with `Cᵢ` read as
     *Class identity* says. Then the stub's schema clauses (§12.3, *Return schema*) and its
     `@admit` clauses, each applying only when `v == litᵢ`, with " for 'litᵢ'" after its
     message;
  6. after every other `free ensures` clause, the `@admit_raise` clauses (§12.3): the base's,
     when there is one (below), with no condition, then each stub's, applying only when `v ==
     litᵢ`, with " for 'litᵢ'" after its message;
  7. the frame: the three regions that start the model frame (§12.5), `py.instanceState`,
     `py.reachLoc(%args.0)` and `py.reachLoc(%kwargs.0)`, then every stub's `@modifies`
     targets. Each target applies only when `v == litᵢ`, as the stub's clauses do, and gives
     `py.instanceState` otherwise, which the frame already holds. So at a call that another stub
     covers, it reads no parameter that the call may lack. ToLaurel drops these targets;
     dropping them would make the frame too small, which is unsound.

  When the module also has a non-overload `connect`, that function is the base, and its contract
  comes first. The extern then has the base's `requires` clauses, in the order of §12.2 and with
  no condition; then steps 2 to 4, where a stub's binding clause is left out when the stub's
  parameters are the base's; then the base's `free ensures` clauses, with no condition; then
  steps 5 and 6. Its frame is the base's frame (§12.5) plus every stub's `@modifies` targets,
  each applying only when `v == litᵢ`, as in step 7.

  Nothing says whether the result is a new object.
* **Type alias or imported name.** It has no declaration. It resolves names in declared types
  (§12.3) and in `isinstance` (§12.4).
* **Module ghost.** A ghost `g` is a ghost `@|servicelib.Storage.<ghost>.g|` that holds a
  `py.Value`. The `<ghost>` segment keeps its name apart from every function's name.
  * A literal initializer is a region that returns the literal. A float literal is the double
    nearest to its decimal, as Python's `float(s)` gives.
  * Every ghost's invariant starts with `py.isDefined(v)`: a ghost holds a Python value, never
    `py.undef`, also after a call that may change it and when it has no initializer.
  * The declared type adds to the invariant, by the rule for a return type (§12.3), only when
    every atom of its declared type gives `py.isInstance(v, py.stdClass(m, n))` or
    `py.is(v, None)`. Any other atom adds nothing. Such an atom has no test, such as `Any` or
    `BinaryIO`, or it is a model class. Nothing checks yet that the program never rebinds a
    model class's global (§12.9), and an invariant must hold in every state. For example,
    `type=BinaryIO` and `type=Union[int, BinaryIO]` add nothing, and neither does a ghost
    without `type=`.
  * A model whose initializer the declared type does not accept is rejected, as ToLaurel's
    `ghostInitializerError` does. Otherwise the invariant would contradict the initial value.
* **Function-level `@ghost`.** It is not represented: no contract can name it. But CPython
  evaluates its `init=` when it imports the model, so an `init=` other than a constant rejects
  the model (`dropped-clause`), on every definition of the name, also one that a later
  definition replaces, and on an overload stub.

### 12.2 Parameters and the order of the `requires` clauses

* **Parameter.** A parameter `x` at position `i` is `py.argOf(%args.0, %kwargs.0, i, "x", d)`.
  `i` is -1 for a keyword-only parameter. `d` is `py.noneLit` for `= None`, and `py.undef("x")`
  for no default. In an `ensures` clause, the parameter is read inside `base.old`, so that it is
  the argument as given, even if a frame covers `%kwargs`.
* **Parameters that reject the model.** A stub with a `*args` parameter, a positional-only
  parameter, or a type comment on a parameter rejects the model: `Specs.lean` reports an error
  for each. This includes a stub `__init__(self, *args, **kwargs)`.
* **`**kw: Unpack[TD]`.** Used as a value, it is `py.extraKwargs(%kwargs.0, names…)`, with
  `names` the named parameters, and it is read inside `base.old` in an `ensures` clause. So
  `kw["F"]` is `py.getItem` of that dict. Its closed keys are `py.dictKeysWithin(%kwargs.0,
  names…, fields…)`, with `fields` those of `TD`. It gets no test of its declared type, since
  `py.extraKwargs` gives a dict.
* **Any other `**kw`.** A `**kw` without a type rejects the model: PySpec reports "**kwargs
  requires type annotation". A `**kw: Any` is accepted, and gets no test. A `**kw` of any other
  type that is not a TypedDict rejects the model, as ToLaurel's `kwargsExpansionError` does, and
  so does a `**kw: TD` without `Unpack`, since `TD` would then be the type of each value.
* **The order of the `requires` clauses.**
  1. `requires "arguments bind to 'f'"`, which is `py.bindsTo(%args.0, %kwargs.0, nPos, varKw,
     names…)`. A method's name is qualified by its class, as in `'Storage.put_item'`.
  2. For each parameter without a default, the receiver included, `requires "'x' is
     required"`, which applies `py.isDefined` to `py.argOf(…, "x", py.undef("x"))`.
  3. For each parameter, the receiver included, its declared type (§12.3), as `requires
     "declared type of parameter 'x'"`.
  4. For each parameter, its schema (§12.3), as `requires "schema of parameter 'x'"`. For a
     `**kw` with a TypedDict, its closed keys follow, as `requires "keywords of 'f' are
     declared"`.
  5. The preconditions: the body's `assert`s, then the `@requires` lambdas, in PySpec's order.

  Each later clause relies on the earlier ones. `py.argOf` and `py.extraKwargs` give CPython's
  binding only once `py.bindsTo` holds, and an `ensures` clause relies on all the `requires`
  clauses. Until clause 2 has held, a value that may be `undef` is used only by `py.isDefined`.
* **Precondition.** A body `assert` or a `@requires` is `requires "<message>" { … }`, with the
  assert's message as the message, and an f-string's expression parts written as their source
  text. A precondition without a message, such as a `@requires`, is named `"precondition i"`,
  with `i` its position among the preconditions, counted from 0, as ToLaurel names it.
* **`if c:` and `else:` around asserts.** Each assert's clause is `implies c P` or `implies (not
  c) P`, written with branches (§12.4).
* **`for` around asserts.** Each assert gives one quantifier (§12.4).

### 12.3 Postconditions and types

* **`@admit`.** It is `free ensures "admitted postcondition of 'f'"`. It cases on the result: on
  `error`, the clause is `true`, so the model may raise. This differs from ToLaurel, where a
  model never raises. It relies on the program keeping the model's declared types and
  changing the library's state only through model calls (§12.9).
* **`@admit_raise`.** `@admit_raise(lambda exc, p₁, …: P)` states what holds when a call raises,
  with `exc` bound to the raised exception, such as `isinstance(exc, Exception)`. It is `free
  ensures "admitted postcondition of 'f' on a raise"`: on `ok`, the clause is `true`; on
  `error(e)`, it is `P` with `exc` bound to `e`. It may read parameters, ghosts and `OLD`, as
  `@admit` may. The extern lists these clauses after all its other `free ensures` clauses, in
  source order; in an overload set, the base's come first, then each stub's (§12.1, step 6). The
  model is rejected when the clause reads `result` or applies `OLD` to `exc`, when the function
  has a parameter named `exc`, or when its module has a ghost named `exc`. A body that is the
  literal `False` says that the call never raises; its clause's `error` arm is `false` and runs
  no operation, a form that a consumer can recognize. Any other body that is false, such as `not
  True`, is not that form, and neither is a stub's `False`, which applies only under `v ==
  litᵢ`. As for `@admit`, a body that PySpec can't read faithfully is left out with a warning.
  The clause is trusted (§12.9).
* **`@ensures` on a model.** It is rejected, as ToLaurel does.
* **Return type.** It is `free ensures "return type of 'f'"`, before the `@admit` clauses, so
  that they may rely on it. It relies on the program keeping the model's declared types (§12.9,
  *The program keeps the declared types*). ToLaurel puts it after them. On `ok`, it is the
  coarse test of the declared type (below); the type's schema follows in separate clauses
  (*Return schema*). There is no clause for `-> None`.
  An atom without a test makes the whole union `true`, which is weaker, so it is sound. A
  Literal atom is tested as its class: `py.isInstance(v, py.stdClass("builtins", "str"))`, or
  `"int"`. A `bytes` atom accepts `bytes`, `bytearray` or `memoryview`, as PEP 484 promotes
  them, which is weaker than the parameter's test, so it is sound. A class atom is tested with
  `py.isInstance` alone, except for a model class `C`: it gives the pair,
  `py.typeIsSubclass(result, C)` and then, only if it holds, `py.isInstance(result, C)`. This is
  a trusted assumption (§12.9). It is what lets a call of a method on the result meet that
  method's receiver test (below). So a proof that a call on the result meets that receiver test,
  too, relies on *Model returns* and on the program keeping the declared types (§12.9). For a
  binary operator's or a comparison's special method, such as `__add__`, `__radd__` or `__eq__`,
  and for `__length_hint__`, the test also holds when the result is `NotImplemented`,
  `py.isInstance(result, py.stdClass("types", "NotImplementedType"))`. Such a method may return
  it whatever its declared type: an operator's method for an operand that it doesn't handle,
  after which CPython tries the other operand's method, and `__length_hint__` for no hint.
* **Return schema.** After the clause of the return type come `free ensures "schema of return
  type of 'f': PATH"` clauses, one for each member of a TypedDict, element of a sequence and
  entries of a mapping in the result, at every level, before the `@admit` clauses. Each states
  the coarse test of the declared type at its position, as the return type's clause does, under
  the presence tests, class tests and quantifiers on its path; a required member's clause also
  states that it is present. A position whose type has no test, such as `Any` or `None`, gets no
  clause, except a required member, whose clause states only its presence. `PATH` names
  the position: `Regions` is the result's member `Regions`, `Regions[]` each of its elements,
  `Regions[].RegionName` that member of each element, and `Tags{}` the entries of a mapping. For
  `-> Out` with `Out = TypedDict("Out", {"Regions": NotRequired[List["Region"]]})` and `Region
  = TypedDict("Region", {"RegionName": NotRequired[str]})`, the clauses are:

  | `PATH` | Clause, in Python's notation |
  |---|---|
  | `Regions` | `"Regions" in result` implies `isinstance(result["Regions"], list)` |
  | `Regions[]` | `"Regions" in result` implies `all(isinstance(x, dict) for x in result["Regions"])` |
  | `Regions[].RegionName` | `"Regions" in result` implies `all(("RegionName" in x` implies `isinstance(x["RegionName"], str)) for x in result["Regions"])` |

  A clause repeats the presence tests and the quantifiers of its path. Of its ancestors' type
  tests, it repeats only the class tests that the first two rules below add, where an ancestor
  may also be `None` or `NotImplemented`. It needs no other: by *Model values* (§12.9), the
  ancestors have their types. One clause per position keeps
  each assumption small for a verifier, where one clause over n optional members has up to 2ⁿ
  cases. These rules bound the clauses:
  * Every alias at a position is followed first. A position has children only when its type has
    exactly one atom other than `None`. When it has other atoms, as an `Optional` does, the
    children hold only where that atom's class test holds. Any other union has no children: a
    value that passes the class tests of two atoms may be of either.
  * For a special method that may return `NotImplemented` (above), every clause holds only where
    the class test of the type's atom holds.
  * An alias that its own path already followed has no children there, so a recursive type gives
    finitely many clauses.
  * A position whose type is behind more than 16 aliases gets no class test, since the declared
    type's test follows at most 16 aliases, and it gets no children.
  * The levels stop at 8, and the clauses at 256 per return type. The positions are expanded
    level by level, and a level stops as soon as the bound is reached.
  * A member counts as required only when PySpec reads it so.

  Each stop gives fewer clauses, and past 16 aliases a clause may also lose a class test. A stop
  never gives `false`. Both are weaker, so they are sound. A clause reads
  only the result, its own binders and, for a model class, the class's global (*Class
  identity*), never a parameter, a ghost or `OLD` (an overload stub's guard reads the dispatch
  argument, §12.1). `CheckProps.lean` proves both facts. The clauses rely on *Model values*,
  *Model returns* and *Return schemas*, and on the program keeping the declared types (§12.9).
* **Declared parameter type.** Each atom gives a test:

  | Atom | Test |
  |---|---|
  | `int` | the class `int`; a `bool` passes too |
  | `float` | `float` or `int` |
  | `complex` | `complex`, `float` or `int`, PEP 484's numeric tower |
  | `bytes` | `bytes` only: in Python 3.12, PEP 688 ends the promotion of `bytearray` and `memoryview`, so accepting them would be weaker than the declared type |
  | `str`, `bool`, `bytearray`, `dict`, `Exception` | its class |
  | a model class, or a class of another model module | that class, read from its module's dict when the clause runs (*Class identity*, below) |
  | `None` | `py.is(v, None)` |
  | a Literal | `py.strIsOneOf` or `py.intIsOneOf` |
  | a TypedDict | `dict`, and the TypedDict's schema |
  | `List`, `Sequence`, `MutableSequence` | `list`, `collections.abc.Sequence`, `collections.abc.MutableSequence` |
  | `Dict`, `Mapping`, `MutableMapping` | `dict`, `collections.abc.Mapping`, `collections.abc.MutableMapping` |
  | `Generator` | `collections.abc.Generator`, with no element test, since iterating would consume it |

  * A test against a class `C` is `py.typeIsSubclass(v, C)` and then, only if it holds,
    `py.isInstance(v, C)`. The pair is stricter than `isinstance` (§2). A union of classes is
    one such test on a tuple of classes. This form is used for a parameter's declared type and
    its schema, and for a model class in a return type (above) or in an overload's clause
    (§12.1). Any other atom of a return type, a ghost's invariant and `isinstance` use
    `py.isInstance` alone.
  * `Any` anywhere in the union means no test.
  * A parameter with a `None` default passes when it is `None` or passes the test.
  * The receiver's declared type is its class `C`: `py.typeIsSubclass(self, C)`, with `C` read
    as *Class identity* says. It holds at a call `obj.m(…)` when `type(obj)` is `C` or a
    subclass of `C`. It has no `py.isInstance`, since a method is looked up on `type(obj)`, not
    on `obj.__class__`.
  * An atom without a test, such as `BinaryIO` or an imported name that resolves to no class,
    is dropped from its union, which is stronger, so it is sound. A type made only of such atoms
    gives `false`, and the clause's message says that the declared type has no runtime test, as
    in "declared type of parameter 'f' (BinaryIO) has no runtime test".
* **Schema.**
  * `List[T]`, `Sequence[T]` and `MutableSequence[T]`: `py.allIn(v)`, whose body tests `T` on
    the element.
  * `Dict[K, V]`, `Mapping[K, V]` and `MutableMapping[K, V]`: `py.allItems(v)`, whose body
    tests `K` on the key and then `V` on the value. `Any` has no test, so the schema of
    `Dict[str, Any]` tests only that each key is a `str`.
  * A TypedDict: each required key is in it, and the value of each key that is present passes
    its type. A member written `Required[T]` is required, and one written `NotRequired[T]` is not.
    Any other member is required when `total=` is `True`, its default. This is CPython 3.12's
    `__required_keys__`. PySpec reads only the functional form, `TypedDict("X", {...})`. It
    rejects these wrappers anywhere else, as PEP 655 requires of type checkers, and rejects a dict that gives a key
    twice instead of choosing one of its values.
  * Element types nest: `Dict[str, List[str]]` tests each value as a list of `str`s.
  * The clauses that PySpec writes test less for a part of the type that PySpec keeps as a name,
    such as an imported TypedDict: they test it only by its class (§12.9, *The program keeps the
    declared types*).
  * For a `str`, a `range` or a mapping that is not a dict, the quantifier raises, so the clause
    is `false`, which is stronger, so it is sound.
* **Class identity.** A clause reads a model class from its module's dict when it runs, with
  `py.getOptionalItem` of `py.moduleDict(module)`, the key `py.strLit(name)` and the fallback
  `py.undef`, and then `py.requireDefined`. A nested
  class is read through its outer class, as §12.1 says. A program that rebinds
  `servicelib.Storage.Storage` changes what the clauses test, as it would for a library that
  looks its classes up at call time. A library that bound the class earlier, as
  `from m2 import C` does, still returns instances of the old class, so the program must not
  rebind it (§12.9).

### 12.4 Expressions

* **Names.** A name is a quantifier's binder, else `result` or `exc` in a clause that binds them,
  else a parameter, else a module ghost. A parameter with the name of a ghost that the contract
  mentions rejects the model, as ToLaurel's `ghostShadowedByParam` does. A parameter is read as
  §12.2 says, a ghost is `base.refGet` of its cell `ghost @|m.<ghost>.g|`, and a binder is its
  region's parameter.
* **Literals.** They are `py.intLit`, `py.boolLit`, `py.noneLit` and `py.floatLit`.
* **Operators.**
  * `d[k]` is `py.getItem`, and `"k" in c` is `py.in(py.strLit("k"), c)`.
  * `len(x)` is `py.len`.
  * A comparison or `in` is the matching `py.*` comparison, except for `None` (below).
  * The arithmetic is `py.add` to `py.pow`, and `py.uSub`.
  * `compile(p).search(s) is not None` is `py.reSearch(p, s)`.
  * `and`, `or`, `not` and `implies` test each operand with `py.truthy`, and combine the
    results with branches, in Python's order.
  * Each raising operation's failure goes to the clause's failure block.
* **Quantifiers.**
  * `all(… for x in xs)` is `py.allIn(xs)`, and `any(…)` is `py.anyIn(xs)`.
  * `for k in d` and `for k in d.keys()` are `py.allItems(d)`, which ignores the value.
  * `for v in d.values()` is `py.allItems(d)`, which ignores the key.
  * `for k, v in d.items()` is `py.allItems(d)`, and `any` is `py.anyItems(d)`.
  * A guard `if G` is a branch in the body. Under `all`, the body gives `true` when `G` does not
    hold.
  * A binder that shadows its collection, as in `all(len(Keys) >= 1 for Keys in Keys)`, needs
    nothing: the collection is evaluated outside the body.
* **`result`.** It is the `ok` value of the clause's argument. The translation rejects a model
  that uses `result` in any clause other than an `@ensures` or an `@admit`.
* **`OLD(e)`.** `base.old` covers the old part: the largest subexpression around `OLD(e)` that
  uses neither `result`, nor the raised exception `exc` (§12.3, *`@admit_raise`*), nor a value
  that the clause reads after the call, outside `OLD`. A
  quantifier's binder may be used in the old part (`docs/Dyn.md` §1, *`old` in
  `ensures` clauses*). For example:
  * `len(OLD(xs)) == len(xs) + 1` compares `old { len(xs) }` with `len(xs) + 1`;
  * `allocated == OLD(allocated) + 1` compares `allocated` with `old { allocated + 1 }`;
  * `len(OLD(d)["k"])` is `old { len(d["k"]) }`.

  The operation that combines the old part with a value read after the call runs after the
  call, on the object that the old part gave. So the old region ends with `py.isImmutableScalar`
  of its value. When that holds, the region returns `ok` of the value. Otherwise, it returns
  `error` of the value, so `base.old` fails and the clause takes its failure value, which is
  `true` in a `free ensures` clause: the clause assumes nothing. For example, for a list `xs`,
  `OLD(xs) == xs` is represented, and it assumes nothing. The check applies only to PySpec's
  `OLD`, not to a parameter that a clause reads inside `base.old` (§12.2).

  An `OLD`'s old part may read only *covered state*, which the frame covers at every call
  (§12.5). Covered state is:
  * what a `@modifies` target names, and what is rooted at it, such as a ghost's contents when
    `@modifies` lists the ghost;
  * what an argument reaches, the receiver included, along a path of items and declared fields
    (§12.10), when declared types show that every object on the path is neither a class nor a
    module. For example, `len(OLD(xs))` reads covered state for a list parameter `xs`, and so
    does `OLD(self.count)` for a declared field `count`.

  A class variable is not covered, nor is any other attribute of a class or a module, such as a
  module global, nor the contents of a ghost that `@modifies` does not list. A model is rejected
  when an `OLD`'s old part reads any state outside covered state. Reading a parameter itself
  (§12.2) is not a read of state. For example, `allocated == OLD(allocated) + 1` in
  `GhostOld.py` is accepted, since `@modifies(lambda: allocated)` lists the ghost. For a ghost,
  ToLaurel's `ghostOldWithoutModifies` rejects the model too. The frame keeps other state
  unchanged, so a clause such as `self.total == OLD(self.total) + 1`, where `total` is a class
  variable that `@modifies` does not list, would assume `false` at every call.
* **`isinstance(x, T)`, with `T` a bare name.** `T` is resolved in the model's scope, as CPython
  resolves it when the lambda runs, and the test is `py.isInstance`:
  * a parameter or a binder named `T` rejects the model;
  * a class that the module defines at its top level is that class (*Class identity*, §12.3);
  * a name of a class that is nested only inside another class is unresolved, which rejects the
    model: a lambda's body does not see a class's scope, so CPython 3.12 raises `NameError`;
  * an imported name is `py.stdClass(module, name)` for a class of the standard library, and
    that model's class for another model module; anything else rejects the model;
  * a type alias is its definition if that is a class or a union of classes. A TypedDict, a
    Literal or a generic rejects the model, since CPython raises `TypeError` for them;
  * a name of `builtins` is `py.stdClass("builtins", T)`;
  * anything else rejects the model.
* **`x is None` and `x == None`.** PySpec has one form for both, and it is `py.is(x, None)`; `x is
  not None` and `x != None` are `py.isNot(x, None)`. `compile(p).search(s) is None` is the
  negation of `py.reSearch(p, s)`. This differs from CPython only for a class whose `__eq__` says
  that an object equals `None`.
* **`s.f`, `s["f"]` and `kw["f"]`.** PySpec has one form for all three, which is an item or an
  attribute:
  1. `s` is the `**kw` parameter: an item of the `**kw` dict.
  2. In a `requires` clause: an item, since `Specs.lean` allows no attribute read there.
  3. `s` is declared as a TypedDict or a `Dict` or `Mapping` with `str` keys: an item. If `f` is
     an attribute of `dict`, such as `keys` or `get`, the model is rejected.
  4. `s` is declared as a model class, or is the parameter of an invariant, whatever its name:
     an attribute, `py.attr(s, "f")`. If the class or one of its bases lists `__getitem__`, the
     model is rejected.
  5. Otherwise, such as for `Any`, a union, or a type that cannot be computed, the model is
     rejected.

  The subject's type is computed as ToLaurel's `specTypeOf?` computes it. In cases 1 to 4, the
  other reading would raise in CPython, except for one case: a model class that is not
  exhaustive and has an unlisted `__getitem__`, subscripted with a string literal in an
  `@admit` or in a `@modifies` target.
* **`x == "A" or x == "B"`.** PySpec has one form for it, `enumMember`. In a `requires` clause,
  at a positive position, it is `py.strIsOneOf(x, "A", "B")`, which is stronger than `==` for a
  class with its own `__eq__`, so it is sound. Elsewhere, such as under `not` or in the condition
  of an implication or an `if`, and in every `free ensures` clause, it is the chain of `py.eq`
  in Python's order, which is the source's meaning. The other stricter tests of §2 follow the
  same rule: `py.intIsOneOf`, and `py.typeIsSubclass` followed by `py.isInstance`. The one
  exception is a model class in a return type, whose pair a trusted assumption covers (§12.3,
  §12.9).
* **`x != "A"`.** PySpec has one form for `x != "A"` and `not (x == "A")`, which differ for a
  class with its own `__eq__` or `__ne__`. At a positive position of a `requires` clause, both
  must hold: `not py.truthy(py.eq(x, "A"))`, and then `py.truthy(py.notEq(x, "A"))`. Elsewhere,
  either one suffices. Each choice is the stronger one where the direction rule needs it.

### 12.5 Frames

* **The model frame.** Every function and method that the model declares has `writes`, with
  these locations, each as one frame region: `py.instanceState` first, then
  `py.reachLoc(%args.0)` and `py.reachLoc(%kwargs.0)`, then the locations of its `@modifies`
  targets.
  * `py.instanceState` holds every attribute, other than `__class__` and a cell object's
    `cell_contents`, of every object that is neither a class nor a module, and `py.reachLoc` of
    the value of each such attribute, at the call.
  * `py.reachLoc(obj)` holds every location, other than a `__class__`, of `obj` and of every
    object that `obj` reaches at the call through what objects store, but no attribute of a
    class or a module (§2), and it neither holds nor follows the contents of a cell object,
    however the cell object is reached.
  * A class's own dict, read through `__classdict__` (§6.7), has no locations of its own: its
    entries are its class's attributes. So for such a dict `h`, `py.itemLoc(h, k)` is the entry `k`
    of the class's namespace: the class's attribute `k`, unless the metaclass keeps that attribute
    in a data descriptor (such as `__name__`). `py.objLoc(h)` is `py.objLoc` of the class, which
    holds that entry either way, and neither `py.reachLoc` nor `py.instanceState` holds its
    entries.
  * So the two argument regions hold everything that an argument reaches, the receiver
    included, such as the position of a file or of an iterator that the call receives. An
    `int`, a `str` or another immutable scalar reaches nothing, so it adds nothing.

  A synthesized `__getattr__` has `writes()`, since looking a name up changes nothing (§12.9).
  An overloaded method's extern has no frame, and an overload's extern has the frame of §12.1.
  No model has a `reads` frame.
* **Targets.** A target adds the locations that the model frame may not hold already. A target
  names an object or a slot. A slot is a place that holds a value, such as an attribute, an
  entry or a ghost's cell. The *containers* of a target are the objects that its path reads a
  slot from: for `self.backend.registry`, they are `self` and `self.backend`.
  * A parameter `x` names an object. It gives `py.objLoc(x)`, every location of `x`. This adds
    the attributes of `x` when `x` is a class or a module, which `py.reachLoc` does not hold.
  * Every other target names a slot. When declared types show that every container is neither
    a class nor a module, the argument regions already hold the slot and what its value
    reaches. The target then gives its own location only if computing it needs no raising read,
    and nothing otherwise. For example, `@modifies(lambda self: self.items)` gives
    `py.attrLoc(self, "items")`, and the frame covers `self.items.append(x)` anyway.
    `@modifies(lambda d: d["a"]["k"])`, for a parameter `d: Dict[str, Dict[str, int]]`, gives
    nothing, since its own location would need a raising read of `d["a"]`. The declared types
    are those of the parameters, which their clauses test, of the fields (§12.10), which the
    program must keep (§12.9, *The program keeps the declared types*), and of the
    ghosts, which their invariants state.
  * Otherwise, the target gives its own location, and `py.reachLoc` of the value that the slot
    holds at the call. That region reads the value with raising reads, whose failures go to a
    block that ends in `unreachable`, and it fails where the slot is empty at the call, so that
    the whole frame states nothing. For example, `@modifies(lambda self: self.backend.registry)`,
    where the field `backend` has no declared type, gives both regions: `self.backend` may be a
    class, whose attributes no argument region holds.
  * The own location of `p.f` is `py.attrLoc(p, "f")` or `py.itemLoc(p, "f")`, by the rule for
    `s.f` in §12.4. Where that rule cannot decide, the target gives both: a larger frame is
    sound, while a clause would be rejected there.
  * The own location of `d[k]`, with a key that is not a literal, is `py.objLoc(d)`, which is
    larger, so it is sound.
  * A ghost `g` gives `base.cellLoc` of the ghost's cell, and `py.reachLoc` of the object that
    the ghost holds, a read that cannot fail. A target rooted at a ghost, such as `g["k"]` or
    `g.f`, gives these two too. Its containers start at the ghost's object, and it gives its own
    location and its value's region by the two bullets above, with the ghost's region in place
    of the argument regions.
  * The own location of any other target, such as `x["a"]["k"]` for a parameter `x: Any`, is a
    region that computes it with raising reads, whose failures go to `unreachable`.
  * A consumer that cannot show that a region's raising reads succeed at a call treats the call
    as one that may change any location (`docs/Dyn.md` §1, *Frames*).
  * A bare name that is neither a parameter nor a ghost rejects the model.
* **Abstract containers.** A target may be rooted at a parameter that is declared with an
  abstract container type, such as `Mapping`, `MutableMapping`, `Sequence` or `MutableSequence`.
  Then that parameter's declared type is tested as the matching built-in class, `dict` or
  `list`, so that `py.itemLoc` and `py.objLoc` name the parameter's own storage. A region that
  applies `py.itemLoc` to an object that may not be a dict is not well defined, so the call may
  change any location unless the consumer shows that the object is a dict.

### 12.6 Class invariants

`@invariant(lambda self: P)` is recorded, never enforced. The class body carries the fact
`py.invariants`, a list with one entry per `@invariant` decorator, from top to bottom. An entry
has one of two forms.

* **A predicate**, `{fn = @|m.C.<invariant>.i|}`, where `i`, the entry's position in the list, is a
  numeric segment.
  The invariant is a small defined function of the model module, `(%self.0 : py.Value) ->
  base.Bool`, whose body is `P` as written. The invariant's parameter, whatever its name, is
  `%self.0`.
  * If `P` names module ghosts, the function's parameters after `%self.0` are the contents of
    those ghosts, in their declaration order, and the entry is `{fn = @…, ghosts = [ghost
    @|m.<ghost>.g|, …]}`, in the same order.
  * `P` uses the forms of a `free ensures` clause (§12.4), so the predicate means what the source
    states, up to the modeling assumptions of §12.9.
  * A failure in `P` goes to `unreachable`.
  * The translation emits only operations whose effect is not `writes`. The checker does not
    check this, since the function is an ordinary function.
* **An untranslated text**, `{source = "lambda self: self.x >= 0", untranslated = true}`: the
  whole lambda as it is written, recorded when the translation cannot turn `P` into Dyn. Each
  rule of §12.4 that would reject the model records the invariant as its source text instead.

**Meaning.** An entry `{fn = @f, ghosts = [g₁, …, gₙ]}` is a predicate only when `@f` takes
`1 + n` parameters of type `py.Value` and returns a `base.Bool`. Its parameter at position `k`
after `%self.0` receives the contents of `gₖ`, and the translation lists the ghosts in their
declaration order. Any other entry states nothing: a consumer assumes nothing from it, and a
check of it fails, as for a region that the consumer cannot show well defined. From a predicate,
a consumer likewise relies on nothing that it cannot show well defined. This representation does
not say where a class invariant holds, and a program may change an instance's attributes. So a
consumer assumes a class invariant nowhere. Nothing calls these functions. A predicate that
receives a ghost's contents as a parameter does not use the ghost, which only contracts may do.

Here, from `StrataPythonTest/Dyn/contract_models/invariant_untranslated.dyn`, the class `C`
has a predicate entry and an untranslated entry, whose source text has a line break and a string
literal:

```
func @|m.C.<body>|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
  #[py.bases = ["m.Base"]]
  #[py.fields = [{name = "kind", trustedType = "builtins.str"}, {name = "request", trustedType = {expr = "TypedDict"}}]]
  #[py.invariants = [{fn = @|m.C.<invariant>.0|}, {source = "lambda self: (self.kind\n  != \"x\")", untranslated = true}]]
  …
}
func @|m.C.<invariant>.0|(%self.0 : py.Value) -> base.Bool {
  entry.0(%self.0 : py.Value):
    jump ^start.0()
  start.0():
    %count.0 : py.Value = py.attr(%self.0, "count") ^fail.0()
    %int.0 : py.Value = py.intLit(0)
    %ge.0 : py.Value = py.gtE(%count.0, %int.0) ^fail.0()
    %ok.0 : base.Bool = py.truthy(%ge.0) ^fail.0()
    ret(%ok.0)
  fail.0(%e.0 : py.Value):
    unreachable
}
```

**Changes to PySpec.** `py.invariants` holds every invariant that a model's author wrote, since
PySpec makes three changes (§12.13). A lambda whose one parameter is not named `self` is accepted,
with that parameter as `self`. A lambda with no parameter, or with two or more, rejects the model.
And PySpec keeps each invariant's source text, in `ClassDef` and in its Ion form, so that a
condition that it cannot translate can be recorded as text.

### 12.7 What PySpec dropped, and what cannot be represented

* **A dropped precondition or `@modifies` target.** `Specs.lean` drops an `assert` that it
  cannot translate (`pySpecDroppedAssertion`), and a `@requires` or `@modifies` lambda that it
  cannot translate. Either rejects the model. A dropped precondition would make the model's
  `requires` clauses weaker than its source, and a dropped target would make its frame too
  small. Either would make the `free ensures` clauses trusted at calls that the modeler
  excluded. For example, `Specs.lean` has no form for a string literal in an ordering, so it drops
  `assert x > "a"`, and the model is rejected. `Specs.lean` records each dropped clause in
  `FunctionDecl.dropped` (§12.13).
* **A dropped `@admit` or `@admit_raise`.** It only weakens the model, so the model is not
  rejected.
* **A clause that the translation cannot represent.** It rejects the model. The translation
  never drops a clause, as ToLaurel does not drop an `@admit`. An invariant that the translation
  cannot represent is recorded as its source text instead (§12.6).

### 12.8 An example

`acquire` of `StrataPythonTestExtra/Specs/dispatch_test/servicelib/GhostOld.py`, abridged:

```python
ghost(name="resources", type=Dict[str, int])
ghost(name="allocated", type=int, init=0)

@modifies(lambda: resources)
@modifies(lambda: allocated)
@admit(lambda name, result: name in resources)
@admit(lambda name, result: allocated == OLD(allocated) + 1)
def acquire(name: str) -> None: ...
```

Its second `@admit` clause and its frame are:

```
    free ensures "admitted postcondition of 'acquire'" {
      post.1(%r.1 : base.Except(py.Value, py.Value)):
        base.Except.case[py.Value, py.Value](%r.1) ^ok.1() ^raised.1()
      ok.1(%result.1 : py.Value):
        %allocated.0 : py.Value = base.refGet[py.Value](ghost @|servicelib.GhostOld.<ghost>.allocated|)
        %old.0 : py.Value = base.old[py.Value, py.Value] ^fail.2() {
          old.1():
            %allocated.1 : py.Value = base.refGet[py.Value](ghost @|servicelib.GhostOld.<ghost>.allocated|)
            %int.0 : py.Value = py.intLit(1)
            %add.0 : py.Value = py.add(%allocated.1, %int.0) ^propagate.0()
            %scalar.0 : base.Bool = py.isImmutableScalar(%add.0)
            branch(%scalar.0) ^scalar.0() ^mutable.0()
          scalar.0():
            %res.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
            ret(%res.1)
          mutable.0():
            %res.2 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%add.0)
            ret(%res.2)
          propagate.0(%exc.1 : py.Value):
            %err.0 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.1)
            ret(%err.0)
        }
        %eq.0 : py.Value = py.eq(%allocated.0, %old.0) ^fail.2()
        %ok.4 : base.Bool = py.truthy(%eq.0) ^fail.2()
        ret(%ok.4)
      raised.1(%exc.2 : py.Value):
        ret(true)
      fail.2(%e.2 : py.Value):
        ret(true)
    }
    writes({
      loc.0():
        %l.0 : base.Loc = py.instanceState
        ret(%l.0)
    }, {
      loc.1():
        %l.1 : base.Loc = py.reachLoc(%args.0)
        ret(%l.1)
    }, {
      loc.2():
        %l.2 : base.Loc = py.reachLoc(%kwargs.0)
        ret(%l.2)
    }, {
      loc.3():
        %l.3 : base.Loc = base.cellLoc[py.Value](ghost @|servicelib.GhostOld.<ghost>.resources|)
        ret(%l.3)
    }, {
      loc.4():
        %resources.1 : py.Value = base.refGet[py.Value](ghost @|servicelib.GhostOld.<ghost>.resources|)
        %l.4 : base.Loc = py.reachLoc(%resources.1)
        ret(%l.4)
    }, {
      loc.5():
        %l.5 : base.Loc = base.cellLoc[py.Value](ghost @|servicelib.GhostOld.<ghost>.allocated|)
        ret(%l.5)
    }, {
      loc.6():
        %allocated.2 : py.Value = base.refGet[py.Value](ghost @|servicelib.GhostOld.<ghost>.allocated|)
        %l.6 : base.Loc = py.reachLoc(%allocated.2)
        ret(%l.6)
    })
```

The frame's regions give, in order, `py.instanceState`, what the arguments reach, the cell of the
ghost `resources`, what the dict that it holds reaches, the cell of the ghost `allocated`, and what
the object that it holds reaches. The whole model is
`StrataPythonTest/Dyn/contract_models/ghost_old.dyn`.

### 12.9 Trusted modeling assumptions

Besides the trust base (`docs/Dyn.md` §1, *The trust base*), a model trusts
these assumptions. Some of them are about the program, not the library: *The library runs no
program code*, *The program keeps the declared types*, *The program changes the library's state
only through model calls*, the reading of `x == None` as identity, and the quantifier over a
container subclass. The admission rule `model-callbacks` checks one half of *The library runs no
program code*; no stage checks the rest yet. §12.11 lists the admission rules that will check
some of them.

* The model module stands for the library: its body, its classes and their facts (§12.1).
* Outside code imports the `pyhard` module that PyHard ships, `Python/pyhard/pyhard.py` (§6.11,
  "Loop invariants"), before the program starts, as the tests' tracers do. So the program's import
  finds it in `sys.modules` and runs no Python frame, wherever it runs, and no other file named
  `pyhard` is loaded in its place. The build doesn't install `pyhard` yet; the tests load it from
  `Python/pyhard`. Importing it binds the marker names that the import lists, and has no other effect that
  the program can observe. The model of `pyhard` in the Python semantics stands for this module
  (§6.11); what the program does to the import system (`sys.modules`, `__import__`) the semantics
  runs, or stops with a gap. Each call of `loop_invariant(f)` is one call of a Python function that
  pyhard defines. The call takes one frame and no C recursion level, returns `None` without calling
  `f`, and no profile, trace or monitoring hook sees it (today `import sys` stops the semantics with
  a gap, so no program sets one). That frame never makes CPython raise where the semantics gives a
  result: the semantics stops with a gap past 900 of the program's Python frames, the module's
  included (`pyDepthLimit` in `StrataPython/Dyn/Sem/Concrete.lean`), and the assumptions of §13
  keep CPython's limit at 1,000 and leave at most 97 Python frames below the program, so the
  marker's frame is one of the 3 that remain within that limit.
* A model class's stub, with the stubs of its model bases, lists every method and class attribute
  that the library's class has, including those that it inherits from library bases that the
  model leaves out, such as the `__getattribute__` of such a base. So a model base answers for a
  name that a subclass's stub doesn't define, as CPython's lookup along the MRO does (§12.1,
  §12.11). For example, when `C`'s stub omits `close` and `B`'s stub defines it, the model trusts
  that the library's `C` doesn't override `close`, so `C().close()` gets `B.close`'s contract.
  A base that the model leaves out counts as a library base, whether or not it comes from the
  standard library, so the stub must list what the class inherits from it. For example, when the
  library has `class C(io.IOBase, B)` and the model has `class C(B)`, CPython's `C().close` is
  `_io._IOBase.close`, so `C`'s stub must list `close`. This doesn't cover the standard-library
  classes that the model's own MRO has, such as `object` or a `dict` base that the stub names:
  the admission rules count their names as not defined (§12.11).
* When neither the class's stub nor a model base's stub defines `__init__`, the library's
  `__init__` accepts any arguments after its receiver, returns `None`, and changes only what the
  model frame allows, as the synthesized one says. An unmodeled name is an unknown value whose
  lookup changes nothing, as the synthesized `__getattr__` says (§12.1).
* Instantiating a model class goes through the `__new__` that the model's bases give.
* `isinstance` and `issubclass` on model classes, and reading `obj.__class__` on model
  instances, behave as for `type` and `object`.
* Defining a program subclass of a model class runs no library code.
* A generator argument's element type is not tested (§12.3).
* A clause reads a model class when it runs (*Class identity*, §12.3).
* A quantifier over a container subclass that overrides iteration ranges over the container's
  storage, not over what its iteration yields (§2).
* `x == None` is read as identity (§12.4).
* A model function or method whose declared return type is a model class `C` returns an
  instance of `C` or of a subclass, by its own type (PEP 484's meaning of the annotation). The
  same holds for each model class of a union return type, such as `Optional[C]`. So the clause of
  a return type, and the clause of an overload, test the result with `py.typeIsSubclass` too
  (§12.1, §12.3).
* In an `@admit` or a `@modifies` target, `s["f"]` on an instance of a model class that is not
  exhaustive is the attribute `f`, even if the class has an unlisted `__getitem__` (§12.4).
* The model frame. A model call changes only `py.instanceState`, what its arguments reach, as
  `py.reachLoc` of `%args.0` and of `%kwargs.0` says, and the locations of its `@modifies`
  targets. `py.instanceState` holds every attribute, other than `__class__` and a cell object's
  `cell_contents`, of every object that is neither a class nor a module, and everything that
  such an attribute reaches at the call, as `py.reachLoc` says. So a model call changes none of
  the following, unless `@modifies` lists it:
  * an attribute of a class or a module (a module global), however it is reached;
  * an object's `__class__`;
  * a ghost;
  * a local variable, or a variable that a closure captures. The model frame holds no cell
    object's contents, so no argument and no attribute reaches such a variable, not even through a
    function's `__closure__`;
  * an element, a key or a value that an object stores, unless an argument, or an attribute of
    an object that is neither a class nor a module, reaches that object at the call.

  For example, a list that only a local variable holds keeps its elements, unless the call
  receives the list, as an argument or inside one. So does an instance of `class L(list)` that
  no attribute and no argument reaches.
* *The library runs no program code* (§6.10, item 5, `library-runs-no-program-code`). A model call
  runs no code that the program defines. So the program gives the library no callable, such as a
  bound method like `results.append`, and no generator that the program defines; the other places
  that speak of a generator argument mean one that the library made. The admission rule
  `model-callbacks` checks this half: a parameter that may hold a callable takes only constants and
  displays of constants, and a schema-closed container parameter only the displays and the names
  that §11 admits. And the library runs no program code through an
  object that it receives or holds: no method that a program class defines, and no callable
  stored in the object. That excludes a method that a program subclass
  of a model class overrides, a method or special method of a program subclass of a built-in
  class, such as `lower` of a `str` subclass or `__hash__` of a key, a property, `__getattr__`, or
  a finalizer (`__del__`) when the library drops the object. Such code can change a module global,
  a class attribute or a closure cell, which the model frame says the call doesn't change. It can
  also give the library values of other types: for `class S(str)` whose `lower` returns `5`,
  `norm(S("A")) -> str`, which returns `s.lower()`, returns `5`. No stage checks this half yet.
* A library changes no state through a weak reference, a memoryview or a class's own dict (the
  dict that `__classdict__` gives, §6.7), however it reaches that dict. Nor does it change state
  through a cell object, however it reaches the cell object (through a function's `__closure__`,
  or as an argument), or through an object that it reaches only through a cell object's contents.
  Through a cell object, a library can change a variable that a closure captures without calling
  the closure. The model frame holds no cell object's contents, so it doesn't allow this change.
* A library changes no program function's `__defaults__`, `__kwdefaults__` or `__code__`, and
  adds, replaces or removes no entry of the dict that a program function's `__kwdefaults__` holds,
  which the next call reads (§5.4).
* An overload stub's `@modifies` targets describe only the calls that select the stub (§12.1).
* *Model values.* When a model function or method returns a value, or the library stores a value
  in a model field, each part of the value that the library made, at any depth, is at that
  moment an instance of the type declared at its position (by `isinstance`, so subclasses are
  allowed, but a library subclass of a builtin type overrides none of the members that the
  admission rules admit on it, §6.10), with the return test's promotions (§12.3): a `float` may be an `int`, a `complex` a
  `float` or an `int`, a `bytes` a `bytearray` or a `memoryview`, and a `Literal` any value of
  its class. So every element of a `List[int]` is an `int`, `True` included; every element of a
  `List[float]` is a `float` or an `int`, as botocore gives a JSON `1` for a double; every value
  of a `Dict[str, List[int]]` is a `list` of `int`s, as the return schema states (§12.3); and an
  element of a `List[Literal["A", "B"]]` may be any `str`, as botocore gives an enum value that
  the model doesn't list. The trust says nothing about a part that the
  program wrote or passed to the library, through any alias: such a part keeps the type that the
  program gave it. Positions typed `Any`, a type variable, or a lazy type (`Iterator`,
  `Generator`, `Iterable`, dict views) stay open. A TypedDict has every required key, and each
  declared key's value has its declared type; keys that the model doesn't declare may be
  present, and their values are open. The trust says nothing about a value after the program or
  the library changes it. After a later model call, a part that the call's frame doesn't hold
  keeps its value; the trust says nothing about a part that the frame holds.
* *Return schemas.* The schema clauses of a return type (§12.3) state *Model values* and *Model
  returns* at every position of the result, at the moment the call returns: a TypedDict part has
  every required key, and each declared key that it has holds a value of the key's declared
  type; each element of a list part, and each key and value of a dict part, has its declared
  type. A part whose declared type is a TypedDict, a `List`, `Sequence`, `MutableSequence`,
  `Dict`, `Mapping` or `MutableMapping`, and that is a dict or a list, answers `in`, `[]`,
  `.get` and iteration from its own storage, as an exact `dict` or `list` does, so that what the
  clauses state through `in` and `[]` is what the program reads through `.get` or a loop. Keys
  that the TypedDict doesn't declare may be present, with any value. For a model that a
  generator writes from a service's API description, such as an AWS Smithy model, this is the
  trust that the service answers in the shape that its description declares, as the client
  delivers the answer: for a client that delivers JSON, timestamps and blobs are strings, every
  part of an answer is an exact `dict`, `list`, `str`, `int`, `float`, `bool` or `None`, and a
  member that the description marks required, and marks neither with a default nor as
  client-optional, is present, although the client doesn't check it.
* *Model returns.* Whatever the program passed to the library before, each value that a model
  call returns, and each value that a declared model field holds before and after each model
  call, and when the program reads it, has its declared type at every position, except the parts
  that the program itself wrote into a value that crosses the library boundary (*The program
  keeps the declared types*). A value has its declared type as *Model values* reads it, and, at
  a position whose type is a model class `C`, `type(v)` is `C` or a subclass of `C`, as the
  return test reads it (§12.3). A model whose library can return or keep a program-supplied
  value of another type is a wrong model, and fixing it is the modeler's duty. For example, a
  class `Box` has a field `xs: List[int]`, its `add(x: Any)` appends `x` to `xs`, and its
  `first() -> int` returns `xs[0]`. Then `add` must declare `x: int`.
* *The program keeps the declared types.* The following rely on the program keeping the model's
  declared types: the return types of the model's functions (§12.3) and overloads (§12.1), their
  return schemas (§12.3), the `@admit` and `@admit_raise` clauses (§12.3), the fields'
  `trustedType` facts (§12.10), and the frames and the check of `OLD`, which use the fields'
  types (§12.4, §12.5). Here a value has its declared type when it passes the test of a
  parameter of that type that §12.3 describes, also where the clauses that PySpec writes test
  less (see below). So for a model class `C`, `type(v)` is `C` or a subclass of `C`, and
  `Mock(spec=C)` is not one. The program keeps the declared types when:
  * it writes a model object's fields only with values of their declared types, by any means,
    such as `setattr`, `__dict__` or `vars()`;
  * it binds or deletes no attribute of a model class, methods included, by any means, such as
    `C.n = "s"`, `C.first = lambda self: "s"`, `del C.first`, `setattr`, `delattr` or
    `vars()`, and binds no name that the body of a model class binds, other
    than a method, in a subclass, such as `class Sub(C): n = "s"` or
    `class Sub(Database): _Exceptions = Other`;
  * it rebinds or deletes no name of a model module, by any means, such as `m2.C = int`
    (*Class identity*, §12.3), `lib.DEFAULT = "s"` or `setattr(lib, "DEFAULT", "s")`, and
    binds or deletes no attribute of a module that the library's code uses, `builtins`
    included, such as `json.loads = f`, nor replaces the library in `sys.modules` or through an
    import hook;
  * it makes instances of model classes only through the model's own constructors and
    factories, not through `C.__new__(C)`, `object.__new__`, `copy.copy`, `copy.deepcopy` or
    `pickle`, which give an instance whose fields the library never set;
  * no program code that touches the library's state or a value that crosses the library
    boundary runs concurrently with a model call, in another thread or in a signal handler;
  * the arguments that it passes have their declared types at every depth. The parameter's
    clauses test this at the call (§12.2), but not:
    * the fields of a model object, the receiver's included;
    * the elements of a generator;
    * the parts of a type that PySpec keeps as a name: a name that the model imports or reads
      from an imported module (such as `shapes.Inner`), a quoted name that the module defines
      only below the place that quotes it (a function's annotation, an alias or a TypedDict, the
      TypedDict's own name included), and an alias of these. The clauses test such a part only by its class, such as `dict` or `list`, and not
      its members, elements or entries. For example, when the module `shapes`
      defines `Inner = TypedDict("Inner", {"Name": str})`, a model with `from shapes import
      Inner` and `def put(item: Inner) -> None` lets the call `put({})` pass the clauses;
  * it writes into a value that it passed to the library, or that the library returned or
    holds, through any alias, only values of the declared types. For example, after
    `c.set_xs(xs)` and `xs.insert(0, "s")`, `c.first() -> int` returns `"s"`;
  * it shadows no model field with a property or another descriptor, and defines no
    `__getattribute__`, `__getattr__`, `__setattr__` or `__delattr__` in a subclass of a model
    class (§12.11);
  * it assigns no `__class__` of an object that the library made or holds, and no `__bases__`
    of a model class.

  For example, after `c.xs = "s"`, `c.get_xs() -> List[int]`, which returns `self.xs`, returns
  `"s"`, but the IR assumes a `list`. No stage checks any of this yet. The IR still assumes
  these clauses after every call, and its frames use the fields' types. So it is an open
  obligation: a verifier's result can be trusted only after a check of the program has
  discharged it.
* *The program changes the library's state only through model calls.* An `@admit` clause states
  what the library does, and that depends on the library's own state. So a program write of a
  value of the declared type can make the clause false. For example, for `used() -> int` with
  `@admit(lambda self, result: result <= self.capacity)`, the library's `used()` returns
  `len(self._items)`. When `c` holds three items and the program sets `c.capacity = 0`, `used()`
  returns `3`, but the IR assumes `3 <= 0`. A
  write to the library state that a ghost stands for does the same to a clause that reads the
  ghost. So an `@admit` clause relies on the program writing no field of a model object, and no
  other state that the library keeps, other than through model calls. No stage checks this yet.
* *Raising exits.* An `@admit_raise` clause (§12.3) is a trusted claim about the library's
  raising exits, as an `@admit` clause is about its returns. It relies on the same two
  assumptions about the program as an `@admit` clause: *The program keeps the declared types*
  and *The program changes the library's state only through model calls*. The trust of *Return schemas* that each part of an answer has
  an exact class doesn't cover a raised exception: it may be an instance of a subclass, such as
  botocore's `ClientError`, so a clause tests its class by `isinstance`. A claim about what a
  call raises holds only when nothing interrupts the run, such as a signal; the call stays
  within CPython's recursion limits, which CPython checks at the call itself, before the
  callee's code runs; memory doesn't run out; nothing that the program's runner installs, such
  as a trace, profile or audit hook, raises at an arbitrary point; and, for a function that
  prints, printing works: its output stream is open and writable, and its encoding can write the
  text. A clause that says a call never raises, `lambda exc: False`, is the modeler's claim
  that, under these assumptions, the call returns.
* The IR's semantics never frees an object, so it never runs a finalizer. A library class's
  finalizer (`__del__`) has no effect that the program can observe (`library-finalizers`, §6.10).

### 12.10 Facts in a model

A model has no code to check its facts against, so a consumer that uses them trusts them, but
only as far as §12.9 (*Model values* and *Model returns*) says, and only if the program keeps
the declared types (§12.9). For example, a field's `trustedType` holds before and after each
model call, but not for a part that the program wrote into it (*The program keeps the declared
types*). A class body's facts are those of §6.7, with these differences:

* `py.fields` is always present, `py.bases` is present when the class has bases,
  `py.initFields` is present when the stub's `__init__` assigns fields, and `py.invariants`
  (§12.6) is present when it has invariants. A model states no other key.
* A field is `{name = "x", trustedType = E}`, with `default = V` when the class body gives it
  a literal value, as in `x: int = 0`. Its `trustedType` is the model's trusted fact. A
  translated class's field record (§6.7) never has `trustedType`: its `annotation` is the
  annotation's text, which nothing checks. `py.fields` holds the fields that the class body
  declares. A field from `self.f = self._C()` in a stub's `__init__` is in `py.initFields`
  instead, as `{name = "f", trustedType = E, in = @…__init__}`, apart from `py.fields`, because no code
  states it. PySpec gives it the type `m._C`, with `m` the module, whatever
  class `_C` belongs to. The translation resolves `_C` as `self._C` resolves it: in the
  namespace of the class, then in those of its model bases in MRO order, where it is a nested
  class or a class variable bound to a class. The field's type is that class's real path. A
  model in which `_C` resolves to no class is rejected. For example, `self.exceptions =
  self._Exceptions()` in the class `Database` of `servicelib.Database` has PySpec's type
  `servicelib.Database._Exceptions`, and gives `{name = "exceptions", trustedType =
  "servicelib.Database.Database._Exceptions", in = @servicelib.Database.Database.__init__}`.
* Names are fully qualified, such as `"builtins.int"`, since PySpec has resolved them. A nested
  class's name is its real path (§12.1). A translated class's facts are written as the source
  writes them (§6.7).
* A TypedDict atom, which the notation of §6.7 cannot write, is `{expr = "TypedDict"}`, which
  states nothing.

Every other part of a fact follows §6.7, including its rule that a flag appears only when it is
true.

### 12.11 Programs that admission rejects

For some programs, the model may answer differently from the library. For example, when a model
class `C` defines none of `__len__`, `__iter__`, `__getitem__` and `__bool__`, `len(C())` and
`iter(C())` raise `TypeError` in the model, and `bool(C())` is `True`. The admission pass
provides the whole rule for such programs: the facts that it needs from the model, such as the
names and the special methods that each model class defines, and the check of the programs.
Section 11 gives the rule, in
[The admission rule for PySpec models](#the-admission-rule-for-pyspec-models): what the pass
rejects, and what it leaves to the analysis-based rule `model-special-methods`, which a later
stage must check. The translation that §12 describes assumes a program that the pass admits,
with that rule checked.

### 12.12 The hand-written models

`StrataPythonTest/Dyn/contract_models/` holds models written by hand by these rules: one for
each of seven PySpec fixtures, and four written for the test.
`StrataPythonTestExtra/ContractModelTest.lean` reads each one against `Py.env`, which checks it,
and compares the printed module with the file without its comment lines. It also checks that one
change to each file is rejected with its rule's message, and that every predicate entry of
`py.invariants` has its predicate's parameters, that `PyCanonical.runModule` accepts every model,
and that ref-to-reg accepts every model and changes none. With CPython 3.12, it checks that the names that
a model class defines leave `C.extra` and `super().extra` raising `AttributeError`, `len(C())`
and `iter(C())` raising `TypeError`, and `bool(C())` true (§12.11).
Each file's first comment names its fixture, or says that the file was written for the test.
For a fixture, it also says where the model is stronger or weaker than ToLaurel's translation of
the same fixture.

### 12.13 The translation from PySpec

`StrataPython/Dyn/PySpec/` translates PySpec models by the rules above. `Load.lean` reads a
model module, every model module it imports, and every module that its types name when PySpec
wrote it (`M.C` after `import M`), with PySpec's front end and a fresh cache of its Ion files.
`Resolve.lean` builds one table of the set, and `Mro.lean` computes the MRO of its classes.
`Check.lean` turns each clause into a checked form, in which every decision of §12.4 is made, and
`Emit.lean` writes that form as blocks. `Contract.lean` assembles each extern's contract, and
`Module.lean` the module bodies, the class bodies with their facts, the ghosts, the overloads and
the invariant predicates.
`lake exe pydyn pyspec SEARCH_PATH MODULE` prints the modules of a set.

The translation is all or nothing: any rejection rejects the whole set, so no module refers to
one that is missing. Each rejection has a rule ID, such as `dropped-clause` or `old-uncovered`,
and a message that names the declaration. Signatures from an Ion file without PySpec's current
format version are refused, since an older PySpec may not have recorded what it dropped.

The module body must never raise (§12.1), so a class statement that CPython can't run rejects the
model:

* `class-mro`: CPython can't order the class's bases, as for `class Z(X, Y)` with `X(A, B)` and
  `Y(B, A)`;
* `class-base`: a standard-library base other than a class of `builtins` that accepts
  subclasses, such as `bool` or `typing.Protocol`, since the body reads it with
  `py.qualifiedRef` (§2);
* `class-bases`: two standard-library classes other than `object` in the MRO. This is stronger
  than CPython, which accepts some pairs, such as two exceptions with the same layout;
* `unbound-base` and `rebound-base`: a base of the module that isn't bound yet when the class
  statement runs, or whose name the module binds more than once;
* `unresolved-name`: a class variable that reads a name that isn't bound yet;
* `init-field-class`: a field from `self.f = self._C()` whose `_C` names no class as §12.10
  resolves it, or another class than the table's `m._C`;
* `field-two-types`: a field that the class body declares with two different types, or that
  the stub's `__init__` also assigns, with another class than the declaration's;
* `field-value`: a field's value that doesn't have the field's type, or a field with a value
  and a dunder name;
* `rebound-name`: a name that the class body binds more than once, e.g. a method whose name a
  class variable takes;
* `special-binding`: a class variable, a nested class or a field that binds `__init__` or
  `__getattr__`, which the translation builds from a method or synthesizes.

Two declarations that give the same IR name reject the model: `duplicate-name` within a module,
and `name-clash` across the set's modules, such as a function `put_item` of `servicelib.Storage`
and a method `put_item` of a class `Storage` of `servicelib`. A contract on an `@overload` stub of
a method rejects the model with `overload-method-contract`. An `@admit` on an overload stub of a
module function is a `free ensures` clause that applies only when the dispatch argument is the
stub's literal, after the stub's return-type clause (§12.1, step 5).

A few forms that PySpec reads have a CPython meaning that the IR's form doesn't give, and each
rejects the model:

* `condition-value`: `and`, `or`, an implication, a regex search, `x == "A" or x == "B"` or
  `x != "A"` where a value is needed, as in `(x or 3) == result`, where CPython gives an
  operand, a match object or the result of `__ne__`. The last two are also rejected under a
  `not`, an `and`, an `or` or a quantifier whose result is used as a value, as in
  `(not (x != "A")) == result`, since their bool depends on the reading;
* `shadowed-builtin`: a call of `len`, `isinstance`, `all`, `any` or `compile` when the module
  binds that name, as `len = int` does;
* `duplicate-binder`: a quantifier that binds one name twice, as `for k, k in d.items()` does;
* `overload-dispatch`: two overload stubs with the same literal, whose clauses would contradict,
  or stubs, or the base, that name their first parameter differently (§12.1, *Overloads*);
* `init-subclass`: a model class that declares `__init_subclass__`, as a method or a class
  variable, which runs library code when a subclass is defined.

PySpec records each clause that it could not read faithfully (`FunctionDecl.dropped`): a clause
that it couldn't translate, an assert whose meaning depends on what it doesn't read, and a
clause with a call that means something else in CPython, such as `len(s, x=1)`, `len(s)` where
`len` is a parameter, or `compile(p)` without `from re import compile`. After a skipped
statement that can bind a name or change an object, every later assert is recorded. If a loop
body holds such a statement, every assert of that body is recorded too. A recorded assert,
`@requires`, `@ensures` or `@modifies` rejects the model. A recorded `@admit` or `@admit_raise`
only weakens it: PySpec leaves it out, even where it translates, so that ToLaurel doesn't assume
it either.

PySpec reads the names of the `typing` module in annotations by syntax only, with no other name
resolution:

* `Optional[T]` reads as `Union[T, None]`, and `Optional` with more than one type is an error.
* `typing.X[...]` reads as `X[...]` only through a name that `import typing` binds, such as
  `typing` or the `t` of `import typing as t`. A subscript through any other module name is an
  error.
* A typing name is a name that `import typing` or `from typing import ...` binds. Any other
  binding of it, before or after the import, at the module's top level or in a class body,
  rejects the model, e.g. `def List(): ...` with `from typing import List`. Repeating the same
  typing import is not another binding, and neither is a field without a value, `List: int`.
  The rule doesn't rely on PySpec reading the bindings in source order.

After some rebindings, PySpec keeps an earlier meaning of other names: after a `def` or a
class-body binding of a builtin type name or of a model class, and after a rebinding of another
module's alias. For example,
after `import import_test.service.module as m` and `m = 0`, PySpec still reads `m.ServiceClass`
as that module's class, where CPython raises `AttributeError`. `SpecsTest` pins this case
(`rebound_module_attr`), and a method named `dict` before `-> dict` (`method_named_dict`).

`StrataPythonTestExtra/PySpecDynTest.lean` translates each set that
`StrataPythonTest/Dyn/pyspec_models.txt` lists, and compares each module with its golden in
`StrataPythonTest/Dyn/pyspec_models/`, and checks that `PyCanonical.runModule` accepts it, as it
accepts the translator's modules. For a rejected set, it compares the rule IDs with the list, and
the rejections with their messages with a golden there.

## 13. Semantics

`StrataPython/Dyn/Sem/` gives each `py.*` operation a rule that
does what CPython 3.12 does
(`Rules/`, over the generic protocols of `Proto/`), as `docs/Dyn.md` §4 describes. A rule that
reaches a case the semantics doesn't model yet stops the run with a gap, whose message names the
case, e.g. `built-in chr is not modelled yet` or `import of module sys is not modelled yet`. A gap is
never a wrong result: the run stops there. Outside the known differences of §13.4 and the bugs of
§13.5, a run that doesn't stop with a gap gives CPython's result.

That claim trusts these assumptions about the CPython run:
- the default limit of 4,300 digits for converting an `int` to and from a `str`: no
  `sys.set_int_max_str_digits`, no `PYTHONINTMAXSTRDIGITS` and no `-X int_max_str_digits`;
- the default recursion limit of 1,000: no `sys.setrecursionlimit`;
- that outside code calls a root function, or imports the program's module, with at most 97
  Python frames and at most 94 C recursion levels below it, as measured on CPython 3.12.15, the
  runtime the package tests against. Outside code is the code that runs the program, and a root
  function is a function of the program that outside code calls. The claim relies on this bound,
  and the semantics' own limits leave room for it:
  - Python frames: the 97 include importlib's frames. The semantics counts the program's frames
    from its start, the module's included, and stops with a gap past 900. So up to
    1,000 (CPython's limit) − 900 = 100 frames may run below the program; the bound of 97 leaves the
    other 3 unused, as a spare margin. Every native function and module must charge at least CPython's
    Python-frame count, at call time and at import time.
  - C levels: the 94 are counted beyond the levels of running the program's module as a script,
    and include importlib's (5 per import), 2 per call from C into Python, and 3 for exec or eval.
    The semantics counts C levels from the program's start and stops past 9,000, 995 below
    CPython's limit. Up to 901 of those go to the comparisons of dict and set keys, which it
    doesn't count (next item), and 94 remain for the levels below the program;
- that the model counts no fewer C levels than CPython, except for the comparisons of a dict's or
  a set's keys, which the 995-level margin covers: corpus programs check the count for each kind
  of call, but nothing proves it;
- that the natives of `typing`, `dataclasses` and the named tuples, which run as Lean code, charge
  at least CPython's Python-frame count, as the item on outside code above requires: at every call
  into program code they count at least CPython's Python frames, the 32-frame check at the entry of
  each of their functions, other than the methods that recurse through their operands, covers
  CPython's own frames, and the ports charge the frames that grow with nested arguments where they
  run them. The `gap_depth_*` programs of `StrataPythonTest/Dyn/sem_modules/` check it, at CPython's
  own raising depth with 100 frames below, for the natives and callback paths that they cover, but
  nothing proves it;
- no `-O` (so `assert` statements run and `__debug__` is `True`; §6.10, item 1);
- that no warning filter turns a warning into an error when CPython compiles a program module, as
  item 11 of "The trusted assumptions of an admitted verdict" (§6.10) says;
- that the `pyhard` module is the one that PyHard ships, imported before the program starts, as
  §12.9 says: the model of `pyhard` (`Modules/Pyhard.lean`) stands for it;
- in a run with model modules (§13.3), that each SDK module of the set is imported before the
  program starts, so that its import in the program runs no Python frame and none of the
  module's own body, whose effects, such as its output, the model doesn't run; and that the set
  meets its writer's duties (`RunModels`), which say when the model's reading of an import is
  what CPython does with the real SDK, and whose counter-examples the programs of
  `StrataPythonTest/Dyn/model_premises/` pin:
  - it lists a name only if the SDK module binds it to one callable object for the whole run and
    reading it has no effect, and a call of the name's adapter does what a call of that object
    does, so that what an adapter returns doesn't show the adapters' module either, as the
    `__module__` of a class or a function that the adapters' module defines does; in boto3,
    `DEFAULT_SESSION` is no such name, as the first `boto3.client` call rebinds it, and since
    `boto3.client` makes a new class at each call, its adapter breaks the duty if it makes
    instances of one class, of which `type(a) is type(b)` is true for two clients where CPython
    says false;
  - it lists a module only under its own `__name__`, as a module of the exact type `module` that
    no other name of the set names: not `os.path`, whose module is `posixpath`, nor a module whose
    object is of a subclass of `module`;
  - it lists a dotted module only if its package binds the module's last name to it for the whole
    run: CPython's import sets that attribute when it first imports the module, before the
    program starts, and sets nothing at a later import, so a package whose body then rebinds the
    name keeps its own value;
  - the SDK's import leaves everything that the program can observe as the body of the adapters'
    module leaves it, or, with no body, as the run's start makes it: not an SDK whose import sets
    a built-in;
  - it lists a class only if the SDK's objects that the models give as its instances are of
    exactly that class, which the SDK makes once for the run; and a method only if it is a plain
    function of the class, whose read on an instance has no effect and gives the function bound
    to the instance, with an adapter that does what a call of the function does with the instance
    first; and a fresh SDK instance has no entry of its own `__dict__` for a method that its class
    declares (no-shadow);
  - where a run's model modules list SDK classes, two listed class keys do not denote one SDK class
    object (no key re-exports another's class);
- enough memory, so that no `MemoryError` is raised;
- the platform's `libm` for a float `**`, whose result the model takes from the host's `pow`;
- a 64-bit CPython on a little-endian machine whose C `long` has 64 bits (Linux or macOS, not
  Windows): the widths of `Py_ssize_t`, C `int` and C `long` (e.g. where `sum` leaves its `int`
  phase, and the bounds of an `OverflowError`), the hash modulus 2^61 − 1, and the byte order of
  `utf-16` and `utf-32` without a byte order mark.

It also trusts one contract that the semantics follows, which a run checks only in part. The
semantics's primitives (`StrataPython/Dyn/Sem/Dom.lean`) have writes that may only target objects
made since the operation's first activation started, by the operation or by code that it called
(`PyNew`). An activation is one run of the rule, from its operands or from a resumed step, so the
contract lets a later activation write an object that an earlier one made. A rule that reads the
store's size when its activation started checks a stronger condition: its own writes stop with a
model-invariant gap at an object older than the current activation. Code at `PyM σ .writes true`
doesn't read the start and doesn't check the contract, so for it the contract is trusted: a rule at
the `writes` level that runs without the start, and the body of every built-in, which
`callBuiltin` runs there even for a rule that read its start.

Each rule stays within its operation's declared effect (`docs/Dyn.md` §1), which
`#py_rule_theorems` proves in `StrataPython/Dyn/Sem/TableCert.lean`; the typed operations' rules
that are not pure functions (§14.3) are proved within `writes`. At every level, no update of a
rule changes an existing object's class, a tuple's contents, or a function's code and captures
(`Frozen`, the effects' `step`): a primitive that changes a payload takes a proof that it keeps a
tuple's, which `keeps_tuples` gives by default, and one that it keeps a function's code and
captures, which `keeps_code` gives by default. So the semantics never reassigns an existing
object's `__class__`, nor a function's `__code__`, `__defaults__` or `__kwdefaults__`, which CPython
allows. `Frozen` is one relation for every update of every rule: modelling one of those assignments
means weakening it, or making it tell the operation apart, for every rule and every proof that reads
it.
A rule written once over the record can change the world only through the record's primitives, and
the record has no writing primitive at `calls`: it runs a built-in only through `callBuiltin`,
inside a call bracket. The core asks a language that uses call brackets to keep four rules on the
bracket's marker, `Depth.bracket` (`docs/Dyn.md` §4). Python keeps them so:
- The marker changes only at the edges of a call, no other update reads it, and every function
  that a call runs, runs with the marker lowered. `#py_part_writers` checks this on every
  definition of this package that the table reaches, outside the primitives that change or keep
  the marker (`Prim.bracketed`, `Prim.callClosureT`, `withDepth`, `withPyDepth` and `depthGet`),
  the bracket itself, and the effects' statement (`spec` and the proposition `Within`):
  - such a definition doesn't name `Depth`'s instance, or the class field that hands it to a rule,
    by its name, a `match`, an eliminator or a raw projection;
  - it doesn't name the world's constructor, the marker's field or the bracket's test of it;
  - it doesn't name the request that calls a closure;
  - it isn't `opaque`, `partial`, `noncomputable`, `@[implemented_by]`, `@[extern]` or an axiom.

  `spec`'s field `inCall` reads the marker, so it is forbidden too.

  Most rules can reach the marker only through the record's instances, and the types of the
  definitions they run show this. `#py_rule_shapes` checks that every rule except `mkClosure`
  and `mkClosureWithDefaults` runs a definition that is generic in its monad, applied at
  `PyM` with the record's instances only. Its type names neither the world nor the marker, and it
  reaches the world only through those instances. A rule's region handles are `#[]`, its operation's
  own, or an array literal of `regionHandle r inp out`s, each written out for one of its operation's
  regions `r`, with `inp` and `out` that don't work at the rule monad; `regionHandle` is in the list
  below. Lean has no theorem for this: it rests on the type checker and on the check, and is
  trusted.

  The rest is the code below the rule monad: the record's instances at `PyM` and the primitives
  they use, the monad's own operations, the runners, those two rules, and the propositions and
  types they are stated with. Only the walk
  checks the marker in that code. `#py_part_writers` lists these definitions, and a `#guard_msgs`
  test pins the list, so that a new one fails the build and is named there. Two things are trusted
  here, and no theorem proves them: that the walk finds every write and read of the marker in this
  code, and that the walk's choice of which definitions are below the rule monad is right.
- An edge changes nothing that `same` guards, and `callClosureT` lowers the marker for the call.
  `Prim.bracketed_restores`, `Prim.callClosureT_restores` and
  `Prim.callClosureT_restores_withDefaults` prove that each edge sets only the depth, and that
  `callClosureT` lowers the marker for the call;
  `Prim.withDepth_keeps_bracket` and `Prim.withPyDepth_keeps_bracket` prove that the depth counts
  keep it.

Inside a bracket a region doesn't run: the bracket stops the run with its gap there.

### 13.1 Running a program

`pydyn run FILE.py [--fuel N]` translates the file as module `__main__`, runs its body, and prints
its trace (`StrataPython/Dyn/Sem/Run.lean`):

```
--- stdout <n>
<the n characters that the program printed, exactly, then one newline>
--- outcome
ok                         (or: raised <ExcType>: <str(exc)>, then "  cause <ExcType>" or
                            "  context <ExcType>" for each link of the exception's chain)
--- globals
<name> = <value>           (sorted by name; no dunder names but __name__, __doc__ and
                            __annotations__)
```

A value prints as its `repr` for `None`, `bool`, `int`, `float`, `str`, `bytes`, `range` and
`slice`. Lists, tuples, dicts, sets and frozensets print in full, a set's members sorted. A class
prints as `<class 'Q'>`, and any other object as `<T object>`. A gap prints `--- gap <message>`
and ends the trace: in place of the outcome, after the outcome's header (and after a line
`raised <ExcType>` when the exception's type is known, which CPython's outcome must match), or in
place of the first global that can't be printed. An exception's text is written on one line, as
`trace.py` writes it: each backslash doubled and each line break written as `\n`, so that two
different texts never give the same line. Any other text with a line break, such as the name of an
exception's type, stops the trace with a gap, since it could forge a section's header. A run out of
fuel prints `--- out of fuel`.

`pydyn run` refuses a file that isn't UTF-8, even when its coding line makes it valid Python, e.g.
`# coding: latin-1` followed by a latin-1 byte: it stops with exit code 1 and the message "Tried
to read file ... containing non UTF-8 data", where CPython runs the program
(`StrataPythonTestExtra/NonUtf8SourceTest.lean` pins this limitation).

### 13.2 The differential test

`StrataPythonTestExtra/SemDiffTest.lean` runs every program of three suites with `pydyn run`, and
compares its trace with CPython's, which `StrataPythonTest/Dyn/trace.py` prints in the same form.
The suites are the corpus, `StrataPythonTest/Dyn/dyn_tests/`, with its verdicts in
`StrataPythonTest/Dyn/sem_expected.txt`, the test programs, `StrataPythonTest/tests/`, with
their verdicts in `StrataPythonTest/Dyn/sem_tests_expected.txt`, and the programs of the library
modules' models, `StrataPythonTest/Dyn/sem_modules/`, with their verdicts in
`StrataPythonTest/Dyn/sem_modules_expected.txt`. Each program gets a verdict:

```
<name> | agree                  (the two traces are equal)
<name> | gap | <message>        (the run stops with a gap, or the translator rejects the program)
<name> | known | <reason>       (a difference or a bug documented in §13.4 or §13.5; the run's own
                                trace is pinned in NAME.known.trace)
<name> | syntax                 (the translator and CPython both report a syntax error)
```

A run that stops with a gap must agree with CPython up to the gap, with both of CPython's traces
when its two runs differ. A gap right after the output
needs only a beginning of CPython's output. A later gap needs the whole output, and the sections
before the gap, to be CPython's. The test fails on any other difference, on a run out of fuel, on
a fault, on a model-invariant gap, on an internal error of the translator, and on any change of
verdict or of a known difference's trace. CPython's traces are goldens, `NAME.cpython.trace` beside
the `NAME.py` of the corpus and of the models' programs, and in `StrataPythonTest/Dyn/test_traces/` for the test programs; the
golden of a test program that the translator rejects is a fixed line, since it is never compared.
A CPython run that doesn't end within 60 seconds has a fixed golden too. Then the semantics runs
the program with a fuel of 1,000,000 steps, and its run must run out of fuel or stop with a gap:
the verdict is a gap, and the outputs are not compared.
CPython runs each program twice, with `PYTHONHASHSEED` 0 and 1. If the two traces differ, the
golden holds both, with each address replaced by `0x?`, and the semantics must stop with a gap on
the program. `SEM_UPDATE=1` rewrites the goldens and the verdicts. `StrataPythonTest/Util/SemDiff.lean`
gives the verdict of one program, for other differential tests with their own programs.
`StrataPythonTestExtra/HasattrUserTest.lean` compares `hasattr` on built-in and user-made values
with CPython 3.12, over 1422 generated cases.

Three more sources of programs use the same verdicts. `StrataPythonTestExtra/PylateDiffTest.lean`
runs PyLate's scenarios, as programs that `StrataPythonTest/Dyn/differential/pylate_programs.py`
writes; `StrataPythonTestExtra/GeneratedDiffTest.lean` runs 500 programs that
`differential/gen_programs.py` generates from a fixed seed, each of which calls the built-in
library; and `StrataPythonTestExtra/CpythonOracleDynTest.lean` runs the test methods of CPython's
own regression suite that `StrataPythonTest/cpython_oracle/` selects, with its verdicts in
`cpython_oracle/verdicts_dyn.txt`. `differential/mutants.py --run` checks the tests themselves:
it makes one small wrong change to a rule at a time (for example, `max` keeping the last of equal
items), and records in `differential/mutants_results.txt` the first program whose trace or
verdict changes. It takes about ten minutes per mutant, so it is a manual command;
`StrataPythonTestExtra/MutantsTest.lean` checks in the build that each mutant still applies and
is recorded as caught.

### 13.3 What is modelled

- The values `None`, `bool`, `int`, `float`, `str`, `bytes`, `tuple`, `range`, `slice`,
  `Ellipsis` and `NotImplemented`, with their hashes, their arithmetic and their comparisons.
  `int.__pow__` and `int.__rpow__` take a modulus, as CPython's `long_pow` does, with
  `Arith.intSlotPowMod`. `ArithProps.lean` proves it equal to `a ** b % c` for `b ≥ 0`, and, for a
  negative `b`, to `x ** -b % c`, where `x` is the inverse of `a` that a search of `[0, |c|)` finds.
  `float.__pow__` and `float.__rpow__` with a modulus stop with a gap, and so does every call of the
  built-in `pow`.
- Lists, dicts, sets and frozensets: the displays and the operations that make them, item access,
  slices, unpacking, `in`, and the operators on them. A walk over a set whose order may differ
  from CPython's (a set display of constants, or a set built from one) stops with a gap: iteration,
  `pop`, `repr`, and a comparison that may run user code. A walk of a dict by position (`==`,
  `repr`, an iterator) stops with a gap at a change of its keys where CPython may move its entries:
  a resize of a dict with a deletion and more than 5 entries, the conversion of a table of `str`
  keys at the first other key after a deletion, and any change in a dict whose layout may differ
  from CPython's (a copy that dropped holes, after `popitem`, an object's `__dict__`). `==` of an
  object's `__dict__` with more than one attribute stops with a gap, since CPython walks its class's
  shared keys. An operator or comparison of a plain user object with a built-in value whose type's
  own slot may accept it (a `mappingproxy`, a `ModuleSpec`) stops with a gap. A dict or set
  lookup stops with a gap after a false comparison that may run user code, since CPython's table
  layout then decides what is compared next, and how often. It goes on instead when no other key
  of the dict may share the probe's hash and the probe and every key of its hash compare without
  running user code: values of the kinds listed in the first item of this list (a NaN excepted),
  built-in types and functions, tuples and slices of such values, and instances of a dataclass
  that hold such values in their compared fields, when: the class's own generated `__eq__` and
  `__hash__` compare them; every class of its MRO but `object` is a user class with no slots of
  its own (`__slots__ = ()` is fine); no class of it but `object` defines `__getattribute__`,
  `__getattr__` or `__class__`, or has an attribute under a compared field's name other than a
  value of the kinds listed in the first item of this list; `NotImplemented` is the built-in constant; and every compared field is
  in the instance's own `__dict__`, which, like each class's namespace, holds no key of a user class
  and no symbolic hash value (`structuralKeys` in `StrataPython/Dyn/Sem/Concrete.lean`).
- The dict views (`dict_keys`, `dict_values`, `dict_items`, exactly those classes): `len`,
  `bool`, `in`, the binary and in-place operators and the comparisons call the class's own table
  entries, which the built-in library's parts fill, as CPython's C slots, in `binary_op1`'s and
  `do_richcompare`'s order; so does a read of the views' `mapping`, through its own hook name,
  which a call of the getset descriptor doesn't reach. An entry without a body stops with a gap,
  and so does a view against an operand whose operators the semantics doesn't model, such as a
  `mappingproxy`. Every other built-in binary or comparison slot that the semantics takes as
  `NotImplemented` without calling it gives `NotImplemented` for a view in CPython, as
  `StrataPythonTestExtra/ViewPartnersTest.lean` checks; the sequence slots and `%` of `str`,
  `bytes`, `tuple` and `list` are called.
- Global names, as the entries of their module's namespace dict, with the fallback to `builtins`, and
  closures with their cells.
- Calls of function objects, with positional and keyword arguments and `*` and `**` arguments.
  `**` builds a new dict and leaves the operand unchanged.
  These stop with a gap: a keyword that isn't a `str` given to anything but a Python function
  or a bound method, since CPython's error depends on the built-in; a keyword that is an
  instance of a subclass of `str`, which CPython accepts; and an argument error of a built-in
  method bound to an instance of a subtype, which CPython names by the method's type in a
  method call and by the type of `self` when the bound method is called later, which the IR
  doesn't show.
- `print`, with `sep` and `end`, and `repr`, `str`, `ascii` and `format` (`PyObject_Repr`,
  `PyObject_Str`, `PyObject_ASCII`, `PyObject_Format`) in f-strings and messages: the built-in
  values, the containers with CPython's `[...]` for a list met again inside its own `repr`, and a
  user `__repr__`, `__str__` and `__format__`; and the format spec language of `int`, `float` and
  `str`. These stop with a gap: a `repr` that shows an address (`object.__repr__`, functions,
  modules, methods); a tuple met inside the `repr` of a tuple with the same items, which the
  semantics can't tell from the same tuple; and a dict whose entries may move during its `repr`, as
  for the dict walks above.
- printf-style `%` for `str` and `bytes` (`PyUnicode_Format`, `_PyBytes_FormatEx`): every
  conversion, flag, width and precision, `*`, and `%(key)`, with CPython's errors. Where CPython
  3.12 warns (an `__int__` or `__index__` that returns an instance of a strict subclass of `int`, a
  `__float__` that returns one of `float`), it stops with a gap, and so does a `%b` of an object
  with the buffer protocol.
- `import builtins` and `from builtins import name`. The import of any other module runs the body
  that a part of the built-in library gives for it, or the hook of a model module of the run, and
  stops with a gap while neither gives one. `import __main__` and `from __main__ import x` give the
  script's own module (§5.2); every other import of a translated module stops with a gap.
- Model modules. A run may give the semantics a set of model modules, an SDK's modules such as
  `boto3`, each with the names the program reads from it, each with its adapter: a function of the
  adapters' module `<model adapters>`. Its name is no dotted name of identifiers, so no `import`
  statement names it, and every other way to a module by its name (`__import__`, `importlib`,
  `sys.modules`) stops with a gap, as a rule that adds one must keep it doing for that module: the
  program can neither import it nor name its globals. Before the first step, the run's start
  checks the set, refuses a set that holds a module of the program or a package above one, a
  module, class or method name that is not made of ASCII identifiers, a subset of Python's, or a
  name with a control character or a line separator, which would break a line of the trace, and
  an adapter name that is no function of that module with Python's calling convention (the
  function of a `def` without defaults: the code of a `def` with a default takes its defaults
  first, §5.3) or that names two of them, makes each adapter's function object, and records each attribute's value
  in the world's model table, which no rule writes, as the check of the rules' writers shows
  (`TableCert.lean`). The inlining stage and the comprehension-effects check see only the program,
  which reaches its own module only by `import __main__` (§5.2). So the start also refuses an
  adapters' module that names `__main__`, a module below it or a module of the program in an
  import, a reference to a member, a namespace dict or a global load, one that names a module there
  by anything but a constant, and one that holds a code pointer to a function outside the adapters'
  module. It then runs the adapters' module's body, if there is one, as CPython
  imported the SDK first; since the SDK counts as imported before the program starts, what the
  body prints is no output of the program. A body that raises or stops, a body after which the
  module's dict holds or has held a key that is not an exact `str`, a body after which the module binds an
  adapter's name to anything but its function of that name, and a program whose
  entry is a function of the adapters' module, run nothing. The module table then holds the
  adapters' module, under its name, which no `import` names. A model module's first import makes a
  module with `__name__` and those names, each bound to its value from the table. The semantics
  never runs the SDK, so it trusts the set to meet its writer's duties, which the list of
  assumptions above gives (`RunModels`). A model attribute's value is a value of its own: a call
  of it calls its adapter; it can be stored and passed, and it is itself at every read, so that
  `x in [x]` is true; and every use that looks at it, such as `str`, `==`, `hash`, `isinstance`
  or `is` with any other value, stops with a gap, since the model doesn't know the SDK's object,
  which another attribute may name too, as `boto3.Session` and `boto3.session.Session` do. The
  gap names the attribute where the use reaches the model's own check of the value; a built-in
  that the model doesn't have, such as `format` or `id`, and the trace's text of an uncaught
  exception that holds it stop with their own gap first. A read of any other name of the module
  stops with a gap, never `AttributeError`, and so does a write, by `setattr` or by
  `object.__setattr__` and `object.__delattr__`, which stop with that gap on every module. The
  set holds each module's parent packages, and after `import a.b` the package `a`'s attribute `b`
  is the submodule, as the writer lists `a.b` only if `a` binds it so. A model module never
  shadows `typing`, `dataclasses`, `pyhard` or a module of the program, and its import charges no
  frames. With no model module and no class, the start does nothing; each first import of a module
  reads the world's model table once.
  The set may also declare classes of its modules, each with the base `object`, and with the
  methods that the program reads from its instances, each with its adapter. The start makes each
  class once, by the models' one maker, before the adapters' module's body runs; no module binds
  it, and the typed environment's class tests (`pyc.typeIs`) read it from the table, never from a
  module's global, which a program may bind. A program meets an instance only as an SDK call's
  result. A read of a declared method on an instance is the method of its adapter bound to the
  instance, with no effect: a call of it calls the adapter with the instance first, and `is` on two
  reads of one method stops with a gap where their instances are one object, and answers no where they are two;
  on reads of two different methods it answers no. `==` of two such methods compares their instances
  and their functions, as CPython does: two reads of one method on one instance are equal, on two
  instances not; `==` of two different declared methods on one instance stops with a gap, since the
  set doesn't say whether the SDK binds one function under both names. `==` of such a method and a
  method of another function stops with a gap too, since CPython compares their functions first, by
  the other function's `==`, which may run code. `is` answers for the class and its instances alike:
  each is identical to itself and to nothing else. Every other look at the class or an instance, such
  as its type, `str`, `==`, `hash`, truth, a write or any other attribute, stops with a gap that
  names the class, since the model doesn't know what the SDK's object answers. Whoever writes the
  set lists a class only if the SDK's objects that the models give as its instances are of exactly
  that class, which the SDK makes once for the run; and a method only if it is a plain function of
  the class, whose read on an instance has no effect and gives the function bound to the instance,
  with an adapter that does what a call of the function does with the instance first. A fresh SDK
  instance has no entry of its own `__dict__` for a method that its class declares: the read
  gives such an entry before the class's function, as Python's lookup does (no-shadow). Apart from
  that duty of each class: where a run's model modules list SDK classes, two listed class keys do
  not denote one SDK class object (no key re-exports another's class). A class with a base other
  than `object` is refused.
- Classes: `__build_class__` and `type.__new__`, with the metaclass, the MRO by C3 or by the
  metaclass's own `mro()` (a result in a form that the model doesn't support stops with a gap), `__slots__`,
  `__set_name__` and `__init_subclass__`; instances made by `object.__new__`; `super`,
  `property`, `classmethod`, `staticmethod` and `isinstance`. A class whose namespace holds
  `__classcell__` or `__classdictcell__` and whose bases have no C3 order stops with a gap (§6.7).
  A write or a deletion of a class's
  `__new__` after its creation stops with a gap: it changes the class's `tp_new` by rules that
  depend on the class's history, so in the model a class's `tp_new` is set only at its creation;
  after a write to a class's `__bases__`, the model finds, for the class and for each of its
  subclasses, the `__new__` that CPython's `tp_new` runs, or stops with a gap.
  A write to a class's `__bases__` checks the new bases and computes the new MROs of the class
  and of each of its subclasses, as CPython does, with a metaclass's own `mro()` where there is
  one; when a computation raises, the write is undone. Whether CPython recomputes a subclass that
  the program can no longer reach depends on when the collector removes it, so the run's oracle
  chooses at each subclass whose recomputation a program can observe. It chooses at a subclass that
  the program can still reach too, where CPython always recomputes it: telling the two apart would
  need a scan of the store, so the model keeps these extra runs, and a proof over this semantics
  must hold on them too. While the write runs, a lookup on a class that it has
  recomputed stops with a gap, since CPython's type slots still follow the old MRO there. So does
  a write to a special name of a class that the write has reached (the class written, or a
  subclass), or of a class below which, through the lists of subclasses, the write has recomputed
  an MRO (the class written stays in its old bases' lists while the write runs): CPython then
  recomputes the slots of the recomputed class along its new MRO, and they stay so when the write
  is undone. The write also stops with a gap when it reaches a subclass that another write
  to `__bases__`, inside the first one, has moved away: CPython still recomputes that subclass's
  MRO, but it doesn't update its type slots at the end of the write. It stops with a gap, too,
  when it recomputes a class whose MRO holds a built-in type other than `object`, such as `list` in
  `class L(A, list)`, or a class of a model of a module, and when a class on its MRO holds, in its
  dict, a built-in type's slot wrapper under a name that two type slots share, such as
  `__getitem__ = tuple.__getitem__` in a class body. In these cases, CPython can compute a type slot
  that shares its special name with another slot, such as `__mul__` for the `*` of numbers and of
  sequences, from both slots' values before the write, which the class dicts don't show.
  It stops with a gap as well when, at the end of a write that succeeds, a class on the final MRO
  of the class or of a subclass has a namespace key whose type isn't `str`: CPython then looks up
  the name of every type slot along that MRO, where such a key may run its own `__eq__`.
  A metaclass's own `mro()`, the class's or a subclass's, may give a class
  CPython's method-cache tag through the written class's new bases only. CPython's writes to the
  classes after the written class in its old MRO may then not reach that cache. And CPython's
  recomputation of a class whose metaclass has its own `mro` clears only that class's own tag.
  CPython's later writes to the classes of that class's old MRO, the class included, may then not
  reach the caches of its subclasses. So while the `__bases__` write runs, a write to the namespace
  of one of these classes stops with a gap: an attribute write, or a read of its never-set
  `__annotations__`, which writes the namespace. When the `__bases__` write raises, the gaps at the
  classes after the written class in its old MRO stay for good if a metaclass's own `mro()` ran
  during the write. The gaps at the classes of a recomputed class's old MRO stay for good unless
  each direct subclass of that class was recomputed after it.
  A class namespace with a key that isn't exactly a `str`, such as an `int` or an instance of a
  `str` subclass, stops `type.__new__` with a gap. CPython compares such a key with the names
  that it adds to the namespace or looks up there, when it makes the class or a subclass and when
  a program later writes or deletes a special name such as `__eq__` or `__bases__`, and the
  comparison may run the key's own `__eq__`.
- Attributes: descriptors, instance dicts and slots, and a user `__getattribute__`,
  `__getattr__`, `__setattr__` and `__delattr__`. A function's `__annotations__` that was never
  set, or was deleted or set to `None`, and a class's `__annotations__` that its own namespace
  doesn't hold, are a new empty dict at their next read, which the function or the class's
  namespace keeps, as in CPython 3.12. These reads call a body under their own hook name, as a read
  of the dict views' `mapping` does, since they write. The read on a class whose namespace the model
  doesn't hold as CPython's dict (a model class whose writes stop with a gap, or a C type such as
  `types.GenericAlias`) stops with a gap. A write or a deletion of an attribute of a module object
  stops with a gap, through `m.x = v`, `del m.x`, `object.__setattr__` or `object.__delattr__` (also
  as `type(m).__setattr__`).
- The dunders of user classes for the operators, comparisons, truth, `hash`, item access and `in`,
  tried in the order of CPython's slots. CPython reads both classes' slots of a binary operator
  before it calls a dunder, so the operator stops with a gap when, before its second dunder call,
  a dunder or a descriptor's `__get__` that it ran has changed either operand's class, the left
  operand's class's entry for the forward dunder, or the right operand's class's entry for the
  reflected dunder (`s660_rebound_dunder`). A change by the last dunder that it calls gives no gap:
  what CPython reads after that call (a sequence's concatenation or repetition, and the type names
  for its TypeError), the model reads after it too (`s865_operator_late_reads`).
  A comparison of a float
  with an instance of a subclass of `int` whose absolute value is at least 2**48, and whose
  comparisons or `__neg__` are not `int`'s, stops with a gap too, since CPython may call them
  there. So does a bytes concatenation with an instance of a subclass of `bytes` whose class
  defines `__buffer__` or `__release_buffer__`, since CPython reads both operands through the
  buffer protocol (`s661_bytes_buffer`).
- Classes and attributes stop with a gap where the descriptor protocol depends on more than a
  value's built-in part: an instance of a subclass of `property`, `classmethod` or `staticmethod`
  (and their `__init__` on one), a class whose metaclass defines `__get__`, `__set__` or
  `__delete__`, a class call or a `__class_getitem__` that a metaclass's own attribute hooks may
  answer, an instance dict from a base other than the best base, `object.__getattribute__` of
  anything but a plain instance, an immediate or an object whose state is opaque, an unbound `super` object, an unset `classmethod` or
  `staticmethod`, `__build_class__` called with a function that is not a class body, and an
  in-place `+=` or `*=` on an instance of a subclass of `list`. A message with a class name
  longer than 50 bytes of UTF-8 stops with a gap too, since CPython cuts such names. So does C3's
  `TypeError` when a class that its message names has a metaclass with its own `__getattribute__`
  or `__name__`, or, for an MRO conflict, its own `__hash__`: CPython runs these while it builds
  the message.
- `type()` and `type.__new__` stop with a gap on bases that are a nonempty instance of a subclass
  of `tuple`, since CPython keeps that instance as the class's `__bases__`. They first make the
  model's checks of the name, the namespace, the metaclass and `__slots__`, so a program still
  catches their errors as in CPython. The gap comes before the checks of `__classcell__` and
  `__classdictcell__`, whose errors can run code that sees the class CPython has made by then, so
  an error of the MRO, such as a duplicate base, stops with the gap too. A class statement or
  `type()` also stops with a gap where CPython calls a method of an instance of a subclass of
  `tuple` or `list`: a result of `__mro_entries__` that is such an instance whose `__iter__` isn't
  `tuple`'s own, and `__slots__` that is such an instance whose `__iter__` or `__len__` isn't its
  built-in base's own. The errors of `object.__init_subclass__` read the class's `__qualname__`
  with the attribute protocol, as CPython does, and stop with a gap when that read, or the `str()`
  of an instance of a subclass of `str` that it gives, raises `AttributeError`, since CPython then
  names the method by its `repr`.
- A write or deletion of a class's attribute stops with a gap where the metaclass, or a class along
  its MRO, holds `object`'s own `__setattr__` or `__delattr__`, unless the metaclass's lookups of
  both names find `type`'s own. So does `type`'s `__setattr__` or `__delattr__` on an object that
  isn't a class.
- Exceptions: `raise` and `raise ... from` with an exception or `None`, `try`, `except` with a
  class or a tuple of classes, `finally`, a bare `raise`, and `with`. The built-in exception
  classes, made by calling them, with their `args`, their fields (e.g. `OSError`'s `errno` and
  the subclass that its `errno` selects), `str` and `repr`, `add_note` and the construction of
  `ExceptionGroup`. The `__context__` chain with CPython's cut of a cycle, and `__cause__` and
  `__suppress_context__`. These stop with a gap: the `SyntaxError` family,
  `UnicodeTranslateError`, a write to an attribute of `UnicodeEncodeError` or
  `UnicodeDecodeError` (their five fields read as CPython's members do),
  `ExceptionGroup`'s methods, a cause that is a class or neither an exception nor `None`, an
  exception class whose call gives an exception of another class, a raise of an exception whose
  class's metaclass defines `__subclasscheck__`, a class whose `__new__` comes from another
  built-in base than its `tp_new`, an `AttributeError` without `name` and `obj` that an
  attribute read raises, an exception whose class defines `__get__`, `__set__` or `__delete__`,
  the `str()` of an uncaught exception whose class defines `__str__`, and an uncaught exception
  whose report in CPython may run code of the program. The report prints the exception and the
  exceptions along its chain. A chain of more than 1,000 exceptions stops: CPython's printer
  recurses twice for each exception of the chain, and on a chain of several thousand it reaches
  the C recursion limit of a Linux release build (10,000) and prints the `repr()` of the exception
  instead, which may run code. A debug build, whose limit is lower, reaches it on a shorter chain.
  For each exception that it prints, these stop:
  - the `str()` of a chained exception whose class defines `__str__` or whose arguments aren't
    plain, and of one whose `str()` the semantics doesn't give (an exception group, an `OSError`,
    a `SyntaxError`, a Unicode error);
  - a read of its class's `__module__` that may run code: the class's metaclass is a user class,
    or its own `__module__` is an object, such as an instance of a subclass of `str`, whose `str()`
    CPython prints;
  - an exception group, and an exception that may have `print_file_and_line`;
  - notes that a user class of the exception's MRO may give (it defines `__notes__`, `__getattr__`
    or `__getattribute__`), notes read from an exception's dict that has a key that isn't a plain
    `str`, and notes that are neither a `tuple` or an exact `list` of values with a plain `str`,
    nor another value with a plain `repr` (a `range` and a `bytes` stop too);
  - the "Did you mean" suggestion of an exception of exactly the class `AttributeError` whose
    `dir(obj)` may run code (a user class that defines a hook, `__dict__` or `__class__`, a
    metaclass that is a user class, a module whose dict may hold `__dir__`, a dict with a key that
    isn't a plain `str`, a `super` object, a bound method by its function);
  - that of a `NameError` while `hasattr(self, name)` may run code for some object of the run (the
    model keeps no frame), or while a translated module's dict has a key that isn't an exact `str`,
    whose `repr()` the suggestion prints when it picks that name from the globals. So a run that
    ends in a `NameError` stops whenever an object of the run may run code in `hasattr`, e.g. after
    `import typing`, whose classes define `__getattr__`;
  - that of an `ImportError` whose module's `__spec__` or `dir()` may run code.

  A `SystemExit` stops when its `code`, whose `str` CPython prints, may be other than `None`, an
  `int`, a `float` or an exact `str`. A traceback is opaque: its attributes and `with_traceback`
  stop with a gap.
- Iteration: `for` loops, `iter` (with a sentinel too), `next` (with a default), `len` and `range`
  (with slicing and `range.__reversed__`), over the
  built-in containers and their iterators, user iterators and objects with `__getitem__`; and
  `[*x]`, `{*x}`, `a, b = x`, `a, *b = x`, `f(*x)`, `f(**m)`, `{**m}` and `x in y` over them, with
  CPython's order of calls, length hints and errors. An operation that loops over a user iterator
  for an unbounded number of items runs one `__next__` per activation and goes on with `again`;
  unpacking runs the `__next__` calls of its targets before a starred one in one activation. These
  stop with a gap: a loop over a user iterator inside another operation's step (`l[:] = it`, `l +=
  it`), the length hint of a dict iterator, a length hint beyond `2**28` (where CPython may raise
  `MemoryError`), a dict whose keys change at the same size during its iteration, an iterator whose
  class loses `__next__`, or an object whose class loses `__getitem__`, while a loop runs it.
  `iter` and `reversed` stop with a gap too on an object whose `__getitem__` is the slot wrapper of
  a built-in type outside its class's MRO, such as `__getitem__ = tuple.__getitem__` in a class
  body, where CPython fills `sq_item` from the class's history, and on a `types.UnionType` or
  `types.GenericAlias` object, whose `__getitem__` is a model class's slot wrapper.
- Comprehensions: list, set and dict comprehensions with their `for` and `if` clauses, as CPython
  3.12 runs them inlined (§6.8): `iter` of the first iterable, then a new list, set or dict, then
  each element added as `LIST_APPEND`, `SET_ADD` and `MAP_ADD` add it (a dict's key is hashed
  after its value is computed). Like a `for` loop, a comprehension over a user iterator runs one
  `__next__` per activation.
- The built-in library (`StrataPython/Dyn/Sem/Library/`): the constructors `int`, `float`,
  `bool`, `str`, `bytes`, `list`, `tuple`, `dict`, `set` and `frozenset`; the functions
  `getattr`, `hasattr`, `setattr`, `callable`, `issubclass`, `hash`, `abs`, `divmod`, `hex`,
  `any`, `all`, `sum`, `max`, `min`, `sorted`, `zip`, `enumerate` and `reversed`, with the objects
  that the last three make; all 47 methods of `str`, the methods of `list`, `tuple`,
  `range`, `dict`, `set` and `frozenset`; the dict views, with their `len`, `in`, comparisons,
  set operators and `mapping`; and `UnicodeEncodeError` and
  `UnicodeDecodeError`, which the codecs raise. Each rule follows its CPython 3.12 C function: the
  order in which it converts its arguments (the signatures come from CPython's own argument
  errors, `Library/Signatures.lean`), its fast paths for exact types, the user code that it runs
  and how often, its errors, and the order of the sets and dicts that it builds. A loop over a user
  iterator is a step machine, as for the operations. `list.sort` and `sorted` port CPython's sort
  (`StrataDyn/Util/Sort.lean`, which `StrataDyn/Util/SortProps.lean` proves returns a permutation
  of its input), with CPython's choice of comparison; keys that are all numbers or all `str`s take
  a stable merge sort that gives the same order. These stop with a gap, each pinned by a corpus
  program, or for the codecs by `StrataPythonTest/Dyn/Sem/Library/CodecsTest.lean`:
  - a wrong call whose message depends on how the method is called: on an instance of a subclass
    (`f = S('a').upper; f(1)` names the subclass), a keyword to a method that takes its arguments
    as one tuple (`'a'.find('a', x=1)`), and a wrong call of `enumerate`;
  - a looping built-in reached inside another operation, whose walk needs more than that
    operation's step, e.g. `sum([C()], u)` for a class `C` whose `__radd__` is `any` and a user
    iterator `u`: the addition inside `sum` calls `any`, which walks `u`;
  - a codec that CPython finds through the `encodings` package (only `utf-8`, `utf-16`, `utf-32`,
    `ascii` and `latin-1` are built in), the `namereplace` error handler, a decoding that gives a
    lone surrogate or meets an error after its handler gave one, and a `translate` table that
    maps to a lone surrogate;
  - `int()`, `float()`, `bytes()`, decoding with `str()` and a `UnicodeDecodeError` of an object
    with `__buffer__`, an attribute name that is an instance of a subclass of `str`, a key of
    `str.maketrans` that is an instance of a subclass of `int`, `issubclass()` of an object that
    has `__bases__` but is not a class, and `issubclass()` over tuples nested deeper than 100;
  - a call `str(x)` of the program's, with one argument by position, that gives an instance of a
    subclass of `str` whose class has an `__init__` of the program's: CPython 3.12 runs that
    `__init__` until the call site is specialised (`CALL_NO_KW_STR_1`), and skips it after.
    The same gap stops a call of `str` the program makes in any other form that passes one
    argument by position and no keyword, such as `str(*t)` or `str` as a key function; a built-in's
    own call, such as a property's getter or `type.__call__`, runs it, as `type_call` does;
  - a padding (`ljust`, `rjust`, `center`, `zfill`, `expandtabs`) or a `replace` whose result is
    longer than the model holds, where CPython may raise `MemoryError`;
  - `float()` of a hash whose number the model doesn't know, and an instance of a subclass of
    `int` made from such a hash;
  - a set difference with a dict whose comparisons may run user code, a list subclass extended
    by itself through a user iterator, and `^` of two items views while the second dict's keys
    change and it has deleted entries;
  - a subclass of `zip`, `enumerate` or `reversed`;
  - where CPython 3.12 warns: an `__int__` or `__index__` that gives a `bool` or an instance of a
    subclass of `int`, a `__float__` that gives an instance of a subclass of `float`, and
    `int()` of an object with `__trunc__`;
  - a dict built in the order of a set whose order may differ from CPython's (`dict.fromkeys(s)`),
    and the length hint of a forward dict iterator.
- The parameterized types `types.GenericAlias` (`list[int]`, from `__class_getitem__` of `list`,
  `dict`, `tuple`, `set` and `frozenset`, and `type[int]`) and `types.UnionType` (`int | None`, from
  `type.__or__`): their `repr`, `==`, `hash`, attributes, call, subscription, `__mro_entries__`,
  `isinstance` and `issubclass`. These stop with a gap: a call of either class, their `__new__`, an
  attribute write on an instance, `__iter__` and `__reduce__` of an alias, the `hash` and `==` of a
  union with an argument that is not a known value, and `__parameters__` of an alias with such an
  argument. A known value is `None`, `Ellipsis`, a `bool`, `int` or `str`, a class whose metaclass
  is `type`, an alias of `list`, `dict`, `tuple`, `set`, `frozenset` or `type` with known arguments,
  or a tuple or union of known values. `StrataPythonTest/Dyn/Sem/gen_modules.py` writes the names of
  the classes' `vars()`, which the models hold or stop with a gap on, and the programs that check
  the recursion limits of their nested `repr` and `==`.
- `import typing` and its names `TYPE_CHECKING`, `cast`, `overload`, `Any`, `Optional`, `Union`,
  `NotRequired`, `Required`, `TypeGuard`, `List`, `Dict`, `Set`, `Tuple`, `ForwardRef`, `TypedDict`
  and `NamedTuple`, ported from CPython's `typing.py`: subscription with its checks and messages,
  the subscription caches of 128 entries, the aliases' `repr`, `==`, `hash`, `|`, attributes and
  calls, and `isinstance` with a union. A class statement with the base `TypedDict` makes its class
  as `_TypedDictMeta.__new__` does: the bases' check, the annotations checked and merged with the
  bases', the required and optional keys and `__total__`; calling the class calls `dict`. A class
  statement with the base `NamedTuple` makes its class as `NamedTupleMeta.__new__` and
  `collections.namedtuple` do: the checks of the field names and defaults and their messages, a
  class of `type` with the base `tuple`, its `__new__`, `_make`, `_replace`, `__repr__`, `_asdict`
  and `__getnewargs__`, the field accessors (`collections._tuplegetter`), and the body's other
  names. Every other name of `vars(typing)` stops with a gap, and so do: a subscription with an
  argument that is not a known value (above, with `typing`'s objects added, and with classes whose
  metaclass is `type`, `typing._AnyMeta` or `typing._TypedDictMeta` and whose `__module__` is a
  `str`); a `str` argument of a subscription that is not a dotted name; a method of `typing`'s
  classes called on a value of another class, with its receiver as a keyword, or (`__getitem__`)
  with keyword arguments; a direct call of a special form's `_getitem` on values that are not known;
  an attribute hook called with a name that is not a `str`; a `typing` check of `isinstance` on a
  value whose `__class__` is not its class; `overload` of a function whose `__module__` is not a
  `str` or `None`; the functional forms `TypedDict("P", {...})` and `NamedTuple("P", [...])`; a
  `NamedTuple` class whose annotations are not a dict, have a name that is not a `str` or not ASCII,
  or a value that is not known, or whose own name is not ASCII, or with a base before `NamedTuple`
  that is not a class of `type`; a named tuple's `__repr__` whose class name is not a `str`, and
  `_asdict` whose `_fields` are not a tuple of `str`s; `_make` of an iterable other than a tuple or
  a list when it runs inside another built-in's step, where it can't suspend; a generated method of a named tuple whose class overrides `__iter__` or `_make`; a
  `TypedDict` class whose annotations are not a dict, have a name that is not a `str` or a value
  that is not known, whose own `__module__` is not a `str` while it has annotations, whose `total`
  is not a `bool`, or whose bases' keys are not sets; `_TypedDictMeta.__new__` with keywords other
  than `total`; subclassing an alias or a special form's class; subscribing an alias again; a write
  to the module, to its classes or to its objects (its functions included); and an import of
  `typing` after the program changed the builtins.
- `import dataclasses` and its names `dataclass`, `field`, `Field`, `FrozenInstanceError`, `replace`
  and `MISSING`, ported from CPython's `dataclasses.py`: `_process_class` in CPython's order with
  its checks and messages, the generated `__init__`, `__repr__` (with its guard against re-entry),
  `__eq__`, the orderings, `__hash__` by the `_hash_action` table, the frozen `__setattr__` and
  `__delattr__`, the docstring and `__match_args__`. The generated methods read `hash`, `type`,
  `super` and `NotImplemented` from the class's module at each call, as the source that CPython
  generates does. Every other name of `vars(dataclasses)` stops with a gap, and so do: the options
  `slots` and `weakref_slot`, an option that is not a `bool`, `field(metadata=...)`, the `repr` of a
  `Field`, a dataclass whose metaclass is not `type` or whose `__module__` is not a loaded module, a
  `str` annotation that names `ClassVar`, `InitVar` or `KW_ONLY` through a module, a field option
  that is not a `bool` (`hash` may be `None`), a field name that the generated source can't take
  (not an identifier, a keyword, `__debug__`, or a name that starts with `__dataclass_`), a
  docstring whose signature is not the generated `__init__`'s or `object`'s or whose class has a
  built-in base other than `object` before its first own `__init__`, an annotation whose class
  defines `__class__` or that is an instance of a `str` subclass, an `__annotations__` that is an
  instance of a `dict` subclass, a key of the class's namespace that is an instance of a `str`
  subclass or of a user class and whose hash, as stored or as `inspect.get_annotations`'s copy of
  the namespace computes it, is the hash of `"__dict__"` or `"__weakref__"`, a docstring annotation whose `__module__` is not a `str` or `None`, a change
  of the keys of the class's namespace or of `__dataclass_fields__` at the same size while the port
  walks them, `Field[T]`, a dataclass with `__abstractmethods__`, and the annotations of a generated
  method. A write to an attribute of its functions, or of the methods that `dataclass`
  generates, stops with a gap too.
- The Python frames of `typing`, `dataclasses` and the named tuples, which CPython 3.12 runs as
  Python code. A call of one of their functions first checks that 32 more frames fit below the
  semantics' limit of 900 Python frames: on arguments that aren't nested, CPython pushes at most 14
  frames above the caller inside one such call (for `dataclass` on a class with a `typing`
  annotation). The frames that grow with nested arguments, such as the hashes and reprs of nested
  aliases, are charged where the functions run them. The methods that recurse through their operands
  (the generated `__eq__`, `__hash__`, `__repr__` and order methods, the aliases' `__eq__`,
  `__hash__` and `__repr__`, a named tuple's `__repr__`) skip that check, since their own call
  already charges what CPython pushes. Program code that these functions run (a default's
  `__repr__`, a `default_factory`, a `__post_init__`, an iterator's `__next__`) runs at least at
  CPython's depth: the ports charge a frame for each of CPython's Python frames below it. A first
  import of `typing` charges 38 frames above the importing frame and of `dataclasses` 44, as on
  CPython 3.12 with `-S`; a later import charges none.
- CPython's recursion limit: nested comparisons, calls into Python and calls of built-in callables
  count toward it, at least as many levels as CPython counts, and a run stops with a gap when its
  count passes 9,000, 995 below CPython's limit, where CPython raises `RecursionError`. A call of a
  built-in callable counts one level (a class-method descriptor two), even where CPython counts
  none, except a built-in type's own C slot, which CPython's slot dispatch runs directly: a slot
  wrapper of a method that has a slot of its own.
- Warnings: the semantics emits no warning. A warning records itself in the module's
  `__warningregistry__`, which a program can read, so where CPython 3.12 warns, the semantics
  stops with a gap: `~` on a `bool` at run time, an `__index__` that returns a `bool` or an
  instance of a subclass of `int`, and the truth of `NotImplemented` (each a
  `DeprecationWarning`). The translator folds `~True`, `~False` and `~__debug__` written in the source,
  as CPython's compiler does (§6.3). The compiler's warning writes the registry of `sys` under
  `python FILE`, or of the code that calls the compiler, and never that of a program module,
  unless the program calls the compiler itself (`exec`, `eval`, `compile`), which the model
  doesn't model. The model reaches `sys` nowhere (`import sys` stops with a gap), so a model of
  `sys` must account for that registry.
- Contracts: the operations on a call's arguments (`py.argOf`, `py.extraKwargs`, `py.bindsTo`) and
  the tests (`py.stdClass`, `py.isInstance`, `py.typeIsSubclass`, `py.len`, `py.strIsOneOf`,
  `py.intIsOneOf`, `py.isImmutableScalar`, `py.dictKeysWithin`, `py.reSearch`), each as its
  docstring in `StrataPython/Dyn/Env.lean` says. `py.stdClass` stops with a gap outside `builtins`;
  `py.typeIsSubclass` stops with a gap on a class whose metaclass is `abc.ABCMeta` or a subclass of
  it, and `py.intIsOneOf` on an `int` whose value depends on the hash seed. `py.reSearch` searches
  with a matcher of a subset of `re`'s syntax, and stops with a gap on a pattern outside it, an
  invalid one included. The quantifiers (`py.allIn`, `py.anyIn`, `py.allItems`, `py.anyItems`) read
  the members of a container from its own storage, run their body on every member in the container's
  order, and raise the first error; on a set whose order the model doesn't
  know they stop with a gap. The operations that make the locations of a frame (`py.attrLoc`, `py.itemLoc`, `py.objLoc`,
  `py.reachLoc`, `py.instanceState` and `base.cellLoc`) stop with a gap, since frames have no
  meaning at run time, and so does `base.old`, since a run doesn't keep the state at the call.

### 13.4 Known differences

The semantics knows of no difference from CPython that isn't a gap or a bug (§13.5).

### 13.5 Known bugs

These give a wrong result. Each is pinned by a program of the differential test (§13.2), with a
`known` verdict whose reason names this section, until it is fixed.

- `==` of two built-in methods compares their names, where CPython compares their C functions.
  int's `__floor__`, `__ceil__`, `__trunc__` and `conjugate` are one C function, so
  `(5).__floor__ == (5).__ceil__` is `True` in CPython and `False` in the model
  (`s658_int_method_alias_known`).
- After `__add__` or `__radd__` is on the MRO of a subclass `L` of a built-in sequence and is then
  deleted, CPython's number slot of `L` for `+` stays the one that calls the class's dunders, and
  the same holds for `__mul__`, `__rmul__` and `*`. The model reads the classes' namespaces, which
  no longer show the deleted name, and treats `L` as the plain sequence. So `L() + b`, where `b`'s
  class has `__radd__` and is not a subclass of `L`, calls the sequence's `__add__` first in
  CPython, which raises `TypeError`, but the model calls `b`'s `__radd__`. And in `L() * r`, where
  `r`'s class is a subclass of `L` whose `__rmul__` returns `NotImplemented`, CPython then calls the
  sequence's `__mul__` with `r`, but the model falls back to the sequence's repetition, so the two
  raise different `TypeError`s (`s657_list_slot_history_known`).
- The parse step accepts a program that `python FILE` refuses. CPython 3.12's file reader raises
  `SystemError` on an f-string whose replacement field with `=` spans lines, such as
  `x = 1; print(f"""{x=!r` followed by a newline and `}""")`, but compiling the file's bytes
  works, and the parse step compiles the bytes. So `pydyn run` prints `x=1`. The differential test
  can't pin it, since `trace.py` compiles the bytes too, so
  `StrataPythonTestExtra/ParseStepTest.lean` pins it.

(A lone surrogate in a `str` literal, such as `"\udc80"`, used to reach the
translator as its escape text, the six characters `\udc80`, so that `"\udc80" == "\\udc80"` was
`True`. The exporter now writes such a literal with its code points, as a `ConStringCp`, which
the translator rejects: the model's `str` is a Lean `String`, which holds no lone surrogate.)

### 13.6 Cost

What a step of a translated program costs when `pydyn run` runs it, on top of a plain loop step
(`n = n + i` at module level, about 13 µs): the fastest of three runs of a loop of 100,000
iterations, minus the same loop with the plain step only. Each step reads its operands as globals.

| Step | Cost |
|---|---|
| `o.x`, on a class 2 deep (with `object`) | 16 µs |
| `o.x`, on a class 5 deep, found on the base class | 33 µs |
| `o.m()` | 38 µs |
| `A()`, with a user `__init__` | 61 µs |
| `isinstance(o, A)` | 20 µs |
| `len(repr(x))` of a `float` | 54 µs |
| `i in {1, 2, 3}` (a set display of constants, built at each evaluation) | 28 µs |
| `d["a"]` | 8 µs |

Most of an attribute read's cost is per class of the MRO: three namespace lookups of a `str` key
for each class, about 5.5 µs a class. The cost of `o.x = i` is in the table of loop costs below.

Each class keeps the list of its subclasses that CPython keeps in `tp_subclasses`, and keeping it
never scans the whole object store. Making N subclasses of one base adds their links in time linear
in N. A write to a class's `__bases__` moves the class from its old bases' lists to its new bases'
lists, in time at most linear in their length, where CPython's removal takes constant time. Each
list also keeps the subclasses that the program can no longer reach, which CPython drops when its
garbage collector frees them. A write to a class's `__bases__` also computes one new MRO for the
class and one for each subclass on each path below it, as CPython does. It reaches the subclasses
only through these lists, so it visits the unreachable ones too. `StrataPythonTest/Dyn/Sem/LinkScaleTest.lean` checks, with
`DYN_SCALE_TIME=1`, that adding and removing links takes time linear in their number.

`StrataPythonTestExtra/SemLoopsTest.lean` runs eight loops (`print`, a `try` whose `except`
catches, `l += [i]`, `d[i] = i`, `del d[i]`, `o.x = i`, a call of a Python function and a list
comprehension) at 100,000
and at 1,000,000 iterations, three times at each size. It fails if a run doesn't end with the
outcome `ok`, or if the fastest of the three runs of 1,000,000 takes more than 12 times the fastest
of the three runs of 100,000, as a quadratic cost would; each takes about 9 times as long. Its
runs take about 10 minutes, so it runs only when `SEM_LOOPS` is set.
`StrataPythonTestExtra/LibraryLoopsTest.lean` checks five loops of the built-in library in the
same way: `sum` and `list` over a user iterator, `reversed` of a dict then `popitem` until it is
empty, `enumerate` of a list, and `set.update` with one member at a time. Each takes about 10
times as long at 1,000,000 iterations as at 100,000, and its runs take about 20 minutes.

`StrataPythonTestExtra/SemLoopCostsTest.lean` checks what one iteration of ten loops costs against
a target. The cost is the smallest CPU time of three runs of 1,000,000 iterations, minus that of
the loop's setup alone, divided by 1,000,000, so it includes the loop's own step; the test runs
every program once, three times over, so that a spike of the machine's load in one round doesn't
reach all three runs of one program. The setup of `del d[i]` and of `reversed(d)` is the loop of
`d[i] = i` that fills the dict. Each target is the measured cost plus about 25%, so that changes of
a few percent, from the code's layout in memory, don't make the test fail; a host under heavy load
for the whole run can still make it fail. The test fails if a loop costs more than its target. The
loops run at module level, so each step of a loop writes its variable into the module's dict. The
cost of `print(i)` is with standard output to a pipe, as the test runs it. Its runs take about 10
minutes, so it runs only when `SEM_LOOPS` is set.

| Loop | Cost an iteration | Target |
|---|---|---|
| `for i in range(n): pass` | 4.6 µs | 6 µs |
| `print(i)` | 31 µs | 39 µs |
| `raise ValueError`, caught by `except ValueError` | 48 µs | 61 µs |
| `l += [i]` | 21.0 µs | 27 µs |
| `d[i] = i` | 16.5 µs | 21 µs |
| `del d[i]` | 13.1 µs | 17 µs |
| `o.x = i` | 25.6 µs | 32 µs |
| `f(i)`, where `f` returns its argument | 22.3 µs | 28 µs |
| `for i, x in enumerate(l)` | 22.7 µs | 29 µs |
| `for k in reversed(d)` | 16.3 µs | 21 µs |

A non-ASCII `str` also keeps its characters in an array (`PyStr.chars`, 8 bytes a character),
computed the first time it is indexed, sliced or measured with `len`, so that later indexing and
slicing take constant time a character.

A hash that depends on the hash seed or an address is a tree of the hashes it is built from
(`HashSrc`), which it shares. Each walk of it (the address check, hashing, comparing) visits a
part once for each place that uses it. So a hash nested n levels deep that uses each part once
costs time linear in n to hash and to compare, as a dict or set key; one that uses a part twice
at each level, directly or inside another part, costs time exponential in n. For example, a node
that stores the hash of `(c, c)` for its child `c` when it is made, and returns it from
`__hash__`, takes about a minute at 28 levels, where CPython takes under a millisecond.
The check that it holds no object's address walks the whole hash once each time Python code
receives it as an `int`. So a hash built one level at a time by Python code that reads each
level's hash costs time quadratic in n: a loop that stores the hash of `(c, 1)` in each new node
`c` takes about 38 s at 16,000 levels, where CPython takes milliseconds, and nothing bounds n.
The order of two such hashes, which a frozenset's hash sorts its members' hashes by, compares
their codes (`HashSrc.code`) in full, so it costs time in the size of the hashes written out as
trees.

The runner settles a rule's requests in one loop, so a rule that makes a request for each member
of a value, such as the `repr` of a list, a tuple or a dict of 1,000,000 members, `list(range(1000000))`
or `{*range(1000000)}`, a sort through CPython's port of 200,000 pairs, or a `max` or `list.index`
over 300,000 pairs, runs within 8 MB of native stack, and `a < b` on two tuples nested 8,999 deep,
below the model's C depth limit (`cDepthLimit`, 9,000), runs within 8 MB. So do `str.join` of
1,000,000 `str`s, the reprs of a set of 1,000,000 members and of a tuple that shares its parts
(`t = (t, t)` 20 times, 6,291,452 characters), `list(d.items())`, `set(d.keys())`,
`d.keys() == set(range(400000))` and `d.items() ^ e.items()` for dicts of 400,000 entries, `==` of
two unions of 1,600 classes, a dict lookup of a union of 400 `GenericAlias`es, and a
`typing.Union` of 500 classes; the hash of a union of 1,600 classes stops with a gap, since a
class's hash depends on its address. The deduplication of a `typing.Union` compares every pair of
its classes, so its time is quadratic in their number: about 5 s at 500 classes, and 20 s at 1,000.
(`pydyn`'s own native stack is 1 GiB; `LEAN_STACK_SIZE_KB` sets it.)
`StrataPythonTestExtra/SemScaleTest.lean` runs the reprs of the list, the tuple and the dict,
`str.join` of 1,000,000 `"a"`s, `list(range(1000000))`, the set display, a sort of 200,000 pairs, a
`max` and a `list.index` of 300,000 pairs, the `typing.Union` of 500 classes, `(t,) == (t,)` for the
shared tuple at 19 levels, `list(d.items())` and the hash of the union of classes with 8 MB, and the
repr of the tuple and a sort of 20,000 pairs with 1 MB. When `SEM_SCALE` is set, it also runs the
others with 8 MB, each of which takes from 6 seconds to two minutes: the 8,999-deep comparison, the
reprs of the set and of the shared tuple, `str.join` of `str(i)` for 1,000,000 `i`s, the other three
operations on dicts of 400,000 entries, `==` of the unions of classes, and the dict lookup of the
union of `GenericAlias`es. The corpus program `lib_sizes` runs library rules over values of up to
400,000 members.

A library rule that reads all of a dict's entries, such as the `repr` of `d.keys()`, `dict(d)`,
`set(d)` or `dict.fromkeys(d)`, gets them from `DictTable.triples`, which compiles to a loop, so it
runs within 8 MB of native stack. SemScaleTest runs 16 such operations on a dict of 100,000 keys
with 8 MB, and 15 of them on a dict of 1,000,000 keys when `SEM_SCALE` is set.

A symbolic hash's source is hashed, and its code (the list of numbers that orders and prints it) is
built, with a loop over its parts. The loops over a tuple's members in its hash and in the search
for the first members of two tuples that differ skip a member with a loop of their own when the
record knows the step's answer without a request (an immediate's hash, two members that are the
same value), and run every other member as a step whose continuation is the rest of the loop (the
record's segmented loops). The key class of a key takes one walk of the key and then one class read
for each object inside it. So a set or dict key that is a tuple of 1,000,000 numbers, `str`s or
objects, `==` of two such tuples, and a frozenset of two of them run within 1 MB of native stack,
the key class of a key costs time linear in its size, and `<` on two tuples nested `d` deep costs
time quadratic in `d`, as CPython's own algorithm does, both when their members differ in size at
each level and when they differ only innermost.

Two equal tuples that share sub-tuples compare in time proportional to their unfolded size, even
where CPython's identity shortcut answers at once: with `t = (t, t)` repeated 18 times,
`(t,) == (t,)` takes 1.5 to 2 s, where CPython takes under a microsecond; repeated 19 times, it makes
about a million member comparisons in one operation, which run within 8 MB of native stack.
The model keeps a tuple as a value without identity, and its `==` isn't reflexive (a
NaN gaps against itself), so it can't skip a part that is the same on both sides. Either of two
changes would make this polynomial: a cached bit per tuple saying that every member, at every
depth, is equal to itself, read with a pointer-equality shortcut; or tuples with identity.

The loops over a call's keyword dict view each key, and make no request for a key that is exactly
a `str`; they run through the record's fold `segFoldA` in the same way. The fold's loop takes a key
when the record knows the key's immediate without a request (`PyPure.immViewFast?`, which gives
none for a symbolic hash, on which `immView` stops with a gap) and the key's step raises nothing.
Every other key runs the loop's full step, so each call checks the same keys in the same order and
raises or stops with a gap at the same key. These are the checks of the keys of a call of a Python
function (`checkKwargs`, `kwargsKeysGap`, `bindArgsWith` and its check of positional-only names),
of a built-in (`kwPairs`), of a model's function (`keywordsCheck`, `bindPyFull`), of `sorted`,
`dict`'s merge, `enumerate`, a class statement's keywords, `TypedDict` and the contracts'
`strEntries?`; `py.argOf` then finds its key among the entries with `find?`, which compiles to a
loop.
So a call with a keyword dict of 100,000 `str` keys runs within 8 MB of native stack;
SemScaleTest runs such calls of a function with `**kw` and of `def f(a)`, `dict`, `dict.update`,
`int`, `sorted`, `enumerate`, `NameError`, `dataclasses.field`, a dataclass's `__init__`,
`dataclasses.replace`, `__init_subclass__` and `TypedDict`, and ContractScaleTest runs
`py.argOf`, `py.extraKwargs`, `py.bindsTo` and `py.dictKeysWithin` on a dict of 100,000 `str`
keys.

A class statement's loop over the items of `__slots__` runs through the same fold: an item that the
record knows without a request to be exactly a `str` is taken by the fold's loop when its step
raises nothing and stops with no gap (an ASCII identifier, not `__weakref__`, and not a `__dict__`
after another one or when the best base gives a dict), and every other item runs the loop's full
step, so the same item raises or stops with a gap.
An instance's slot values are made by `Prim.slotValues`, which compiles to a loop. C3's numbering
of the classes (`c3Order`) finds a class among the classes numbered so far with the record's
`segFirstFalseIdxA` and `PyPure.identicalFast?`, and numbers the classes of each base's MRO and the
bases with `segFoldA`; a base that is not in its own MRO stops with a gap, so its step is never
taken by the fold's loop. A class with one base takes its base's MRO without numbering it; only a
class with two or more bases is numbered. So a class with 100,000 `__slots__` and an instance of
it, a chain of 999 classes (the longest whose instance the model makes), a class with 300 bases, and a
class with two bases whose first base ends a chain of 300 classes run within 8 MB of native stack.
SemScaleTest runs the class with 100,000 slots, the four errors of an item of `__slots__` after
50,000 names, a chain of 300 classes, the class with 300 bases and the class with two bases with
8 MB, and the chain of 999 classes when `SEM_SCALE` is set. The numbering still takes time
quadratic in the length of the MRO for each class statement with two or more bases.
For each class of a metaclass's own `mro()` result, the layout check walks the chain of bases of the
class that `mro()` is called on when that class has slots of its own, and else scans the MRO of that
class's solid base, as CPython's check does. So it takes time linear in the length of the MRO when
the solid base is `object`, as in the SemScaleTest program described next, and quadratic when that class or its solid
base is a class with slots at the end of a long chain. SemScaleTest runs a class whose metaclass's `mro()` returns
`super().mro()` after three `issubclass` checks on the class, at the end of a chain of 1,500
classes.

Other loops of the rules over a large value, whose steps make no request, may still use native
stack for each member and overflow 8 MB, e.g. a loop over the MRO that the call `C()` runs when
the MRO of the class `C` has 3,500 classes. `pydyn`'s own native stack of 1 GiB runs it. When
`SEM_SCALE` is set, SemScaleTest pins this limit: `C()` overflows 8 MB, while the class statement
alone runs within 8 MB, and `C()` runs with `pydyn`'s own stack; each of these runs takes about 100
seconds of CPU time.

Memory grows with the number of objects that a run makes, not with its live data: every object
stays in the store until the run ends. `StrataPythonTest/Dyn/Sem/StoreTest.lean` pins this: a loop
that makes a new list on each iteration and keeps only the last one leaves one more object in the
store for each iteration. A dict of one entry takes about 1.0 KB, a set of one entry about 0.75 KB,
an instance with one attribute (`self.x = 1`) about 1.4 KB and one without attributes about
0.3 KB, a list of one item about 0.16 KB, and a tuple of numbers nothing. So 1,000,000 iterations
of `A()`, whose `__init__` sets one attribute, need about 1.4 GB, where CPython's memory stays
flat. When the host runs out of memory, `pydyn` is killed and gives no result, as when its native
stack runs out.

Measured as the growth of a run's peak memory, a dict's table of 1,000,000 `int` keys takes 247 B an
entry, where CPython's table takes 42 B (70 B with the `int` object that each entry holds), and a
set's table of 1,000,000 `int`s takes about 280 B an entry, where CPython's takes 34 B. Most of a
dict's table is its indexes. `byHash`, a map from each hash to its positions, takes about 92 B an
entry, and `kindGroups`, a count for each hash kind and hash, about 50 B. `groups`, the same counts
for the keys of the classes `symHash` and `user` only, takes nothing for a key of a built-in class
and about 50 B for any other key. `byObj` and `byUserImm` take nothing when no key is an object or
may run user code. The other 105 B or so are the arrays of entries and values, the entry records,
and the boxed hashes and keys. A set's table has no `byHash`: it holds its slots (2^21 of them for
1,000,000 entries) and the same two count maps. In a table of one entry, most of the memory is these
maps: a map of one entry takes about 0.25 KB, and `kindGroups` is two of them, a map from each hash
kind to a map of hashes.

The rules' meaning is defined for every size; only the compiled runner aborts, so no verdict
depends on these limits.

The list and dict reprs walk all their members; only the output's length limit (2^24 characters)
stops a longer repr, with a gap, and a repr of exactly 2^24 characters prints, as CPython's does. A
list or a dict that keeps growing during its own repr reaches that limit too, a list after at most
2^23 members and a dict after at most 2^22 entries.

## 14. The typed environment

A translated module applies Python's operations to `py.Value`s: `x % y` is `py.mod`, which
dispatches on the classes of its operands and may run user code.  Where an analysis knows the
classes, a verifier wants the operation they select instead, on values it can reason about
directly: the remainder of two integers.  `PyCoreEnv` (`StrataPython/Dyn/PyCoreEnv.lean`) is the
environment such a *typed* module is written in.  It extends `Py`, keeps `py.Value` for what the
analysis does not pin to one class, and adds, under `pyc`:

- representations by class: Python's `int`, `bool` and `str` in registers (an exact `int` is its
  integer; an instance of a subclass is none of them), and references to an object whose class
  is exactly `list`, `dict` (with only exact-`str` keys), `tuple` or `list_iterator`, where no
  module may rely on a tuple's identity (§2); that no model adds a key that is not a `str` to a
  dict a `pyc.DictRef` designates is a premise about the models;
- coercions: an *injection* of a register or a reference into `py.Value` (for a reference, the
  same object) and a *downcast* back, a fault where the value is not exactly of the class.  A
  downcast is where a fact of the analysis enters;
- typed operations, each CPython 3.12's operation on operands of those classes, or that
  operation under a named premise its types do not carry (an *approximation*);
- an operation Python lets raise on such operands, declared three times: a *raising form* with an
  `err` successor, a *total form* that is a fault off its domain, and the *domain*'s test
  (`PyCoreEnv.partials`, from the raising forms' rows).  A producer picks the total form only where it knows the error edge
  is dead;
- the predicates the models' contracts apply, and a policy's obligation `pyc.assert`.

One approximation holds of every typed operation: the typed environment does not count the
recursion depth as the Python semantics does (§13). A call between a typed module's functions
counts no Python frame, and a typed rule need not stop where the Python operation it specialises
stops with its depth gap. So past CPython's limits, where CPython raises `RecursionError`, a typed
operation or call may still give its result, and every row's meaning, an exact one included,
holds below those limits.

### 14.1 One row per operation

The operations a typed module may apply are a closed index, `PyCoreEnv.Operation`, and each has
a row (`PyCoreEnv/Rows.lean`) saying what selects it (an injection, a downcast, or a typed form of
a `Py` operation, a builtin method or a raise of a builtin exception, with the operands it takes
and the literals the others must be), what it means (exact, a named approximation and its
premise, a model call, or a policy check), and where it may be applied: anywhere, in contracts
only, or in one kind of clause only, for a predicate of the state a function starts from or a call
returns in.  The row of a partial operation's raising form names its total form and domain and
the exception it raises, and the row of an operation that names a class says which operands do
and which classes it takes.  A consumer that gives each operation something of its own, a
fragment of a lowering or a rule of a producer, matches on `Operation`, so that it covers every
operation by construction; it still meets `Base`'s operations, which have no row, and, in frames
and ghosts, `Py`'s.  The ledger in `StrataPythonTest/Dyn/pycore_env/README.md` is printed from the
rows and checked to be theirs.

The rows' test (`Rows.problems`, `StrataPythonTest/Dyn/PyCoreEnvCheck.lean`) checks the rows
against the declarations and against each other:

* every declared operation has one row;
* each partial operation's three forms relate as its row says (same operands, the domain on a
  prefix, the raising form's one `err` successor, its effect its total form's at least `reads`),
  and a raising form raises a class an `except` of a typed module matches;
* a typed form accounts for each of its source's operands, fits its operation's parameters, and
  its result, adapted, is its source's (a store's `Unit` included);
* a row whose form bounds an operand's classes means a named approximation;
* no two forms fit one operand list unless they apply one operation to the same values;
* each injection and downcast is a plain operation that changes no state, and each
  representation has at most one of each.

Each problem is a value of `Rows.Problem`, so the tests compare them as data.

### 14.2 Typed modules

`PyCoreEnv.Checked.check` (`PyCoreEnv/Typed.lean`) decides whether a module over `PyCoreEnv` is
typed and is the only way to make a `Checked` module, which a producer returns and a lowering
takes, so that neither checks again.  A module is typed when each operation its bodies and
clauses apply, at any depth, has a row that admits it there, or is `Base`'s (a `Py` operation
without a row is outside the typed vocabulary; most of them dispatch on a class); a predicate of
the state a call returns in is not applied in an `ensures` clause's `old`, which runs in the
state at the call; every call in a body is of a function constant, and a function constant is
only ever called; every string literal is one Core's strings hold, none with a code point at or
above U+30000; and every class an operation
names is a string constant in the operation's domain: a builtin class by its `__name__`, or a
class a model declares by a dotted name whose module is neither `builtins` nor the markers'
module `pyhard`.  That such a dotted name
designates a class some model declares is a premise on the producer: the check has no model's
declarations to resolve it against, and a class test of a name of no class fails when it runs
(§14.3).  Each function's comprehensions keep the
rules of `CompShape` (§6.8), read over the typed comprehensions: `pyc.listComp` and `pyc.dictComp`
are comprehensions, `pyc.compFor` a later `for` clause and `pyc.compStore` an addition, so each
element that reaches a comprehension's chain is added once.  Frames and ghosts, the models'
specification language, may apply any of `Py`'s operations.  The check names every site it
refuses, each with a closed reason.

A value that may have several classes stays a `py.Value`, and an operation on it is a call of a
*helper*, a function of the module that tests the classes and applies the typed operation in
each arm.  A checked module carries the set of its helpers, given to the check, never recognised
by name: each is a function with a body and no contract, not even an empty frame (no entry checks
it, so its callers would assume it), reached by calls from a function that is no helper, and on
no cycle of calls among helpers, so that inlining them ends.  The check has no notion of an
entry, so two premises on the module's entries are the producer's: no entry is among the
helpers, and a run starts only at an admitted entry, whose arguments have the entry's parameter
types and whose contract holds.

### 14.3 Executable rules

`PyCoreEnv/Rules.lean` gives each operation but the two predicates of one state, which only
contracts apply, a rule over the Python semantics' world (§13), and `PyCoreSem`
(`PyCoreEnv/Table.lean`) is their table with `Py`'s.  Each rule is the Python semantics' own
computation for the operation it specialises, applied to the values its typed operands stand
for: a typed module runs on the machine its translated module runs on, and where a producer's
choice is right the two do the same thing below the recursion limits, which the typed
environment does not count.  What is the typed environment's own: a downcast and
a total form off its domain are failures, a run a well-defined typed module does not have, and a
failed `pyc.assert` is a failure too but a finding, which a theorem about typed runs may not
excuse; a
class test with a name that designates no class object, or a model's class that is a metaclass
or a builtin class, is a failure whatever the other names and their order.  An instance object is
an exception, or an object, itself no class, whose class is no builtin, whatever its payload.  `StrataPythonTestExtra/PyCoreRulesTest.lean` runs the rules where CPython does
something particular, against CPython's outcome.  `PyCoreEnv/TableCert.lean` proves bounds at
`writes` on the typed table itself: for its own rules that are not pure functions and for the
five inherited Python rules and six Base rules that typed bodies may use. No update of one
changes an existing object's class, a tuple's contents, or a function's code and captures.

### 14.4 What it does not say

No theorem relates a typed rule to the `Py` operation it specialises beyond their shared
computation. The bounds at `writes` do not show that a typed rule stays within its operation's
declared effect when the declaration is stricter.
The meanings of the approximations, and whether an analysis can justify each typed form, are
agreed with the analysis's owners, not checked here.

