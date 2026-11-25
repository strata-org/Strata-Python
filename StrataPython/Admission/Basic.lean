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
  `dir()`, `breakpoint`, `types.FunctionType`, `type` other than one-argument `type(x)` as an
  operand of `==` or `!=`, a function's `__code__` or `__defaults__`. -/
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
  /-- `id` other than as a positional argument of `print` or as an operand of `==` or `!=` against
  another `id(...)`, and `is` or `is not` other than against the literal `None`, `True` or
  `False`. -/
  | identity
  /-- A hash that disagrees with equality: a dataclass without `frozen=True`, `field(hash=True,
  compare=False)`, a `__hash__` computed from fields without `frozen=True`. -/
  | hashing
  /-- An annotation that is not a type: Python 3.12 evaluates it. The value of a module-level type
  alias, a name bound once at the module's top level to a value that names a typing member or
  subscripts a builtin generic, gets the same rules, since CPython evaluates it at once
  (`checkTypeAliasValues`). -/
  | annotations
  /-- A module used as a value, by a name or by an attribute chain, e.g. `[p.q]` after
  `import p.q`, anywhere but as the base of an attribute access. -/
  | moduleValue
  /-- A write that changes an object's set of attributes or replaces its namespace, a write of a
  class's attribute after its class statement, or any use of an object's `__dict__`. -/
  | rigidShapes
  /-- A write to `__class__`, `__bases__` or `__mro__`, or a `__class__` field, which a dataclass's
  constructor writes. -/
  | frozenClassGraph
  /-- An override that bypasses the class hierarchy or a builtin collection's own lookup, or an
  attribute hook (`__getattr__`, `__getattribute__`, `__setattr__`, `__delattr__`) or `__new__`. -/
  | mroBypass
  /-- A class body whose names depend on run-time values, or that binds a name twice. -/
  | classNamespace
  /-- A metaclass: a class that derives from `type`, the `metaclass=` keyword, or a hook that
  only a metaclass uses, such as `__prepare__`. -/
  | metaclass
  /-- A second binding of a name that class declarations rely on (a class statement in a loop binds
  its name on each pass), a binding of a builtin's name (in a class body, only one that the class
  body reads outside its methods' bodies, e.g. in a decorator or a default), or a program module
  that shadows a module the pass models. -/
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
  /-- A name of `getattr`, `hasattr`, `setattr` or `delattr` that attribute syntax can't spell: a
  literal that isn't an identifier, e.g. `"a-b"`, or a private name `"__x"` inside a class, which
  CPython doesn't rename as it renames `o.__x`; `getattr` or `hasattr` used other than as a
  callee; or `str.format` and `format_map` on a format string that isn't a literal or whose
  fields read attributes or items. -/
  | computedName
  /-- A class base the pass can't resolve, e.g. `class C(*bases)` or `class C(make())`, a base that
  may be a class outside the program, a base whose layout and class creation the rules don't model
  (`BaseRef.unmodelledClasses`), e.g. `int`, a subscripted base other than `dict[…]`, `list[…]`,
  `set[…]`, `List[T]`, `Set[T]` or `Dict[K, V]` (`subscriptedBaseProblem?`), or bases with more
  than 4 possible MROs (SHAPE-7). -/
  | computedBase
  /-- A class statement that CPython 3.12 fails to create in a world that its bases allow: two
  bases that are the same class, bases with no consistent MRO, bases whose instance layouts
  conflict, a nonempty `__slots__` on a subclass of `tuple` or `bytes`, a TypedDict with a base
  that is neither a TypedDict nor `Generic`, a `__slots__` entry that isn't an identifier, or a
  `__slots__` entry that the class body also binds; and a `@dataclass` that CPython 3.12 refuses
  or reads differently. The rule models the layouts of every class that `computed-base` admits as
  a base. -/
  | classCreation
  /-- A user `__eq__`, `__ne__` or `__hash__`, until their verified form exists. -/
  | userEquality
  /-- A binding of the attribute `keys` on a program object: a method, a class attribute, a
  `__slots__` entry, a dataclass field or a write. CPython calls an object's `keys` for `f(**o)`,
  `dict(o)` and `d.update(o)`, which the rules don't model. -/
  | keysBinding
  /-- A construct of the Python syntax that no rule admits yet (`checkSyntax`), also in the
  literal format string of a call of `str.format` or `str.format_map` (`formatFieldProblem?`). -/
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
  /-- An `except` type that may not name an exception class, or a tuple of them, when its clause
  is tested: evaluating it then could raise. -/
  | exceptClause
  /-- A `class` statement that isn't a statement of the module body itself, e.g. one in a function, a loop or an `if`. -/
  | nestedClass
  /-- A function decorator other than `@property`, a property's `@N.setter`, `@classmethod` and `@staticmethod` in a class body. -/
  | functionDecorator
  /-- A generator function: `yield` or `yield from`. Before generators are admitted, the list of
  builtins needs a way to mark a method that admits fewer forms than CPython's: `generator.throw`
  admits no traceback argument (`admission_signatures.py`'s `UNFLAGGED_NARROWER`). -/
  | generator
  /-- A coroutine: `async def`, `await`, `async for`, `async with`, or an async comprehension; and
  the `asyncio` package, whose `gather` CMPR-5 restricts. -/
  | coroutine
  /-- A class decorator other than `@dataclass` with literal known arguments, or `dataclass` used
  other than as a class decorator. `slots=True` is no known argument: `@dataclass` then returns a
  new class. -/
  | classDecorator
  /-- A function without a body (a stub) whose return type is open: its return annotation is
  missing, or something that the returned value can hold (through generic arguments, unions, and
  the bases and fields of classes) is `typing.Any`, `object`, a generic without type arguments, a
  field without an annotation, or a name that the pass doesn't follow. A parameter's annotation
  has no `Any`, and no name that the pass doesn't follow. -/
  | stubContract
  /-- A stub whose return type has a string, a forward reference that the pass doesn't resolve
  yet. A field's string that is a plain name, and `Literal`'s strings, are no such reference. -/
  | stubForwardReference
  /-- A `global` or `nonlocal` statement. -/
  | globalNonlocal
  /-- An assignment expression, `x := e`. -/
  | walrus
  /-- A `lambda` with parameters other than plain positional ones: defaults, `*args`, `**kwargs`, keyword-only or positional-only parameters. -/
  | lambdaParameters
  /-- A class body statement other than a method, an annotated field without a default whose name has no parentheses, `__slots__` bound to a literal tuple or list of strings, a docstring, `pass` and `...`. -/
  | classBody
  /-- A list or set comprehension or a generator expression with more than one `for` clause or a
  target that isn't a name, or a dict comprehension whose target isn't a name or a flat tuple of two
  or more names, or that binds a name twice. -/
  | comprehensionShape
  /-- A generator expression other than the sole argument of an eager builtin (`list`, `tuple`,
  `set`, `dict`, `sum`, `min`, `max`, `sorted`, `any`, `all`, `str.join`), or a lazy builtin
  (`zip`, `enumerate`, `map`, `filter`, `reversed`) other than called where something consumes
  its iterator once: as the iterable of a `for` statement or of a comprehension, or as the first
  positional argument of an eager builtin (the sole one for `min` and `max`). -/
  | generatorExpression
  /-- A slice, `a[i:j]`. -/
  | slice
  /-- `**mapping` in a dict display. -/
  | dictUnpacking
  /-- A `match` statement. -/
  | matchStatement
  /-- PEP 695 type parameters (`def f[T]`, `class C[T]`) and the `type` statement. -/
  | typeParameters
  /-- A `bytes` or complex constant, or `...` other than inside an annotation, as a stub's body
  (`isStubBody`) or as a class's whole body. -/
  | valueConstant
  /-- A parameter's constant default that isn't a value that PyLate v0 builds for the parameter's
  annotation, as it reads the annotation, e.g. `def f(x: bool = "a")`. -/
  | defaultAnnotation
  /-- A binding of a name that PyLate v0 reads by its spelling in an annotation, e.g. `List = str`,
  to something other than the member of `typing` of that name. -/
  | typingNameBinding
  /-- A loop over a dict or set that PyLate v0 finds certainly changes its keys and then takes
  another step, where CPython raises RuntimeError. Nothing proves that PyLate v0 sees every raise,
  so this may also reject a program that raises before the loop. -/
  | mutationDuringIteration
  /-- Iteration through `__getitem__` without `__iter__`, which PyLate v0 finds. -/
  | getitemIteration
  /-- A TypedDict operation that changes its declared shape, which PyLate v0 finds. -/
  | typedDictShape
  /-- A name that a PySpec model class doesn't define, read from the class; a model class used
  as a value, subscripted or read through an instance; a model type alias used outside an
  annotation; a model function or method used other than as a callee; a name that may stand for
  a model module or class; or models that can't be read. The rule rests on the trusted assumption
  `faithful-models` (docs/PythonToDyn.md §6.10), and an admitted verdict rests on it too, not only
  the rules that the verdict lists as checked. -/
  | modelNames
  /-- An operation on an instance of a PySpec model class that CPython performs through a special
  method, which no model class of the instance's MRO defines as CPython looks it up. -/
  | modelSpecialMethods
  /-- A use of a PySpec model function, method or class that gives the program a value of a type
  that the pass doesn't follow (CGEN-10). The rule rests on two of the trusted assumptions of
  docs/PythonToDyn.md §6.10. By `faithful-models`, a model's declared types are the library's: a
  subclass that the library has and the model doesn't declare adds no member, special methods and
  `__getattr__` included, and every member that it overrides keeps the model's declared type and
  contract. The other is `model-element-types`, §12.9's *Model values* and *Model returns*.

  Below the top level of a value that a call returns or of a field's value, the type is open the
  same way for both (`modelTypeOpen`): a model's TypedDict, for example, is closed in its declared
  keys when the types of their values are, also with a key that may be missing (`total=False` or
  `NotRequired`). At the top level, a returned value needs a test of the IR's return clause,
  while a field's value rests on the trust alone. The pass decides this at the call that gives the
  value. A part that the program wrote needs no trust: it is a value that the program already
  held. At a parameter that a model class annotates and at a field read from a caught model
  exception, whose value the program may have written, it only rejects a declared type that is
  open. Every later read of what a model value holds, a read of a key that may be missing, and
  every operation that may see a key that a TypedDict doesn't declare fall to the analysis-based
  rule `model-special-methods`, which a later stage checks. An admitted verdict rests on these
  assumptions too, not only the rules that the verdict lists as checked, and `py.admission` lists
  them under `trustingModels` (`modelTrustKinds`). -/
  | modelContract
  /-- A value that may be a program callable, handed to a PySpec model call or written into a
  value that the models give: the library may call it, which runs program code
  (docs/PythonToDyn.md §6.10, item 5). In every overload that the call may pick, a scalar
  parameter, e.g. of `int`, `str` or a model class, takes any argument (`Models.takesAnyArgument`),
  and a schema-closed one, e.g. of `List[str]` or a TypedDict of `str` members, takes the displays
  and names that `Models.argumentAdmitted` admits; any other parameter takes only constants and
  displays of constants. A call or a write that the rules don't resolve falls to the
  analysis-based rule of the same name. -/
  | modelCallbacks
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
  | .classCreation => "class-creation"
  | .userEquality => "user-equality"
  | .keysBinding => "keys-binding"
  | .unmodelledSyntax => "unmodelled-syntax"
  | .syntaxError => "syntax-error"
  | .exceptClause => "except-clause"
  | .nestedClass => "nested-class"
  | .functionDecorator => "function-decorator"
  | .generator => "generator"
  | .coroutine => "coroutine"
  | .classDecorator => "class-decorator"
  | .stubContract => "stub-contract"
  | .stubForwardReference => "stub-forward-reference"
  | .globalNonlocal => "global-nonlocal"
  | .walrus => "walrus"
  | .lambdaParameters => "lambda-parameters"
  | .classBody => "class-body"
  | .comprehensionShape => "comprehension-shape"
  | .generatorExpression => "generator-expression"
  | .slice => "slice"
  | .dictUnpacking => "dict-unpacking"
  | .matchStatement => "match"
  | .typeParameters => "type-parameters"
  | .valueConstant => "value-constant"
  | .defaultAnnotation => "default-annotation"
  | .typingNameBinding => "typing-name-binding"
  | .mutationDuringIteration => "mutation-during-iteration"
  | .getitemIteration => "getitem-iteration"
  | .typedDictShape => "typed-dict-shape"
  | .modelNames => "model-names"
  | .modelSpecialMethods => "model-special-methods"
  | .modelContract => "model-contract"
  | .modelCallbacks => "model-callbacks"

/-- Every rule (`Rule.mem_all`). -/
def Rule.all : List Rule :=
  [.dynamicCode, .dynamicImport, .threadsSignals, .finalization, .rawMemory,
   .builtinsModule, .introspection, .identity, .hashing, .annotations, .moduleValue, .rigidShapes,
   .frozenClassGraph, .mroBypass, .classNamespace, .metaclass, .rebinding, .importCycle,
   .unmodelledModule, .unmodelledMember, .unmodelledBuiltin, .unmodelledDunder, .computedName,
   .computedBase, .classCreation, .userEquality, .keysBinding, .syntaxError, .exceptClause, .nestedClass, .functionDecorator,
   .generator, .coroutine, .classDecorator, .stubContract, .stubForwardReference, .globalNonlocal,
   .walrus, .lambdaParameters, .classBody, .comprehensionShape, .generatorExpression, .slice,
   .dictUnpacking, .matchStatement, .typeParameters, .valueConstant, .unmodelledSyntax,
   .defaultAnnotation, .typingNameBinding,
   .mutationDuringIteration, .getitemIteration, .typedDictShape, .modelNames,
   .modelSpecialMethods, .modelContract, .modelCallbacks]

/-- `Rule.all` lists every rule. -/
theorem Rule.mem_all (r : Rule) : r ∈ Rule.all := by
  cases r <;> simp [Rule.all]

/-- What the rule rejects, in a few words, for the docs. -/
def Rule.summary : Rule → String
  | .dynamicCode => "code or a namespace used at run time: `eval`, `exec`, `compile`, `globals`, `locals`, `vars`, `dir()`, `breakpoint`, `types.FunctionType`, `type` other than one-argument `type(x)` as an operand of `==` or `!=` (e.g. `print(type(x))` or `t = type`), a function's `__code__` or `__defaults__`"
  | .dynamicImport => "a module imported by a computed name, `from m import *`, or a module-level `__getattr__`"
  | .threadsSignals => "threads and signals"
  | .finalization => "finalization and weak references"
  | .rawMemory => "memory outside the object model, and objects rebuilt from bytes"
  | .builtinsModule => "the builtins module"
  | .introspection =>
    "frames, tracebacks, code objects, `__self__`, every member of `sys` but those that only read a fact about the interpreter (`sysAdmittedMembers`), e.g. `sys.version_info` and `sys.getrecursionlimit`, also one that a model of `sys` declares, and every member of a module below `sys`, e.g. `sys.monitoring.register_callback`. So `sys.modules`, `sys.setrecursionlimit`, `sys.settrace`, `sys.excepthook` and an unknown member such as `sys.foo` are rejected. On a program object, such a name is an ordinary attribute"
  | .identity => "`id` other than as a positional argument of `print` or as an operand of `==` or `!=` against another `id(...)`, and `is` other than against `None`, `True` or `False`"
  | .hashing => "a hash that disagrees with equality, or a dataclass without `frozen=True`"
  | .annotations => "an annotation that isn't a type expression whose names stand for types that the rules model. This holds for every annotation, also inside a function body or a string, which CPython 3.12 doesn't evaluate. A name must be bound once, and before the annotation if CPython 3.12 evaluates it. Inside a class, a private name `__x` is rejected. A name may not stand for a value, a function or a module, e.g. `X = 5` then `a: X`, or `a: len`. An attribute of something other than a module and a bare special form such as `Optional`, also as an argument, e.g. `list[Optional]`, are rejected, and so are forms that are no type expressions, e.g. `List[[int]]`, `Optional[...]`, `List[(int, str),]` or `Literal[()]`, and `Required[...]` other than at the top of a TypedDict's item. A string that spells a name gets that name's checks. A `Literal` argument must be a constant, and `Annotated`'s metadata a constant, a name or a module's attribute. In an annotation, a form that CPython 3.12 can't evaluate is rejected, e.g. `int | \"K\"`, `List[Optional]` or `K[int]` for a plain class `K`. A module-level type alias is a name bound once at the module's top level to a value that names a typing member or subscripts a builtin generic. CPython evaluates its value at once, so the value gets the same check, e.g. `B = Dict[int]` is rejected. A form that CPython evaluates but the rules don't model yet is `unmodelled-member`, e.g. `Callable[...]`, a string forward reference that isn't a dotted name, a string in the value of another module's alias, `K[int]` for `class K(list)`, or a PySpec model's type alias. An annotated parameter's constant default must be a value of the annotation read as a spec, e.g. `def f(x: IntAlias = \"a\")` with `IntAlias = int` is rejected, and so must an annotated assignment's constant value, at any level and also for `self.x: T = c`, e.g. `x: int = \"a\"`, and each constant value of a str key of a dict display that an annotated assignment gives a TypedDict of the program, e.g. `t: TD = {\"x\": \"a\"}` when `TD` declares `x: int`, or that a call that names one by its own name gets, e.g. `TD(x=\"a\")`"
  | .moduleValue => "a module used as a value, by a name or an attribute chain, e.g. `[p.q]` after `import p.q`, `getattr(p, \"q\")`, or `[k]` after `k = lib` for a PySpec model module `lib`, anywhere but as the base of an attribute read"
  | .rigidShapes => "a write that adds or deletes an attribute or a module's global, e.g. `del x` at the module level, or a module-level `except E as e` when the module reads `e` outside the handlers that bind it, a write of a class's attribute after its class statement, a write of an attribute of a builtin value that the syntax shows, e.g. `[1].x = 2`, or `xs.append = 5` after `xs = [1]`, any use of an object's `__dict__` (a read too), or a write to another module's attribute"
  | .frozenClassGraph => "a write to `__class__`, `__bases__` or `__mro__`, or a `__class__` field declared in a class body"
  | .mroBypass => "an override that bypasses the class hierarchy, an attribute hook, or `__new__`, or a name that a subclass of a builtin collection defines and that the collection has or that its C code calls, e.g. `upper` on a `str` subclass or `__missing__` on a `dict` subclass; a `__call__` that a program class defines, when a program class that inherits it has a builtin class other than `object` or a model class in its MRO, e.g. in `class S(str)`, since an instance may pass a parameter of a model callable that takes a `str`, and the library may call it (`model-callbacks`); and `isinstance` or `issubclass` with a PySpec model class whose MRO holds `abc.ABC`, `typing.Protocol` or a class of `collections.abc`, whose metaclass decides the test"
  | .classNamespace => "a class body whose names depend on run-time values, or that binds a name twice"
  | .metaclass => "a metaclass, a class keyword other than `metaclass=`, or a TypedDict's `total=` other than a literal `True` or `False`"
  | .rebinding => "a second binding of a name that class declarations rely on, a class statement in a loop, a binding of a builtin's name (in a class body, one that the class body reads outside its methods), a program module that hides one of CPython's own modules or a module that the pass models, a name that one scope binds both to a module and to another value, or, in a package `p` with a program submodule `p.q`, a binding of `q` other than the import of that submodule, a read of `q` that no scope binds, or a read of `q` in a class body that also binds `q`, which may still get the module's `q`: importing `p.q` binds `q` in `p`"
  | .importCycle => "modules of the program that import each other in a cycle"
  | .unmodelledModule => "a module that has no model or spec yet, also a package that has none itself, whatever the modules below it have, and a CPython module other than `sys`, `json`, `typing` and `dataclasses`, also when a model describes it, e.g. `timeit`"
  | .unmodelledMember => "a member of an admitted module that has no model yet, or a member of another program module that the module doesn't bind once at its top level, outside compound statements; a read of an attribute that the list of builtins (`Admission/Builtins.lean`) doesn't hold where the receiver may have it, e.g. `x.hex()`, which may read `float.hex`, or that a builtin value, function or class that the syntax shows doesn't have, where another type has it, e.g. `\"a\".append`; a read `K.n` of a program class `K` that no class of its MRO binds, `K.mro`, and an attribute of a program function; a plain read or a `getattr` without a default of a name that no type, no program class and no class of the PySpec models has, which raises AttributeError, in a program that writes or reads attributes by computed names, in a module that a value that a model gives may reach, or in a program with a root function whose parameter's annotation admits a builtin type that the set lacks; a call of a data attribute, e.g. `(1).real()`, and a call of a method of a builtin value or class that the syntax shows, with arguments that its signature doesn't take; and a member of `sys` or `json` called with arguments that none of its admitted forms takes, or, if its admitted forms are only some of CPython's, used other than as a callee, e.g. `f = json.loads`"
  | .unmodelledBuiltin => "a builtin that has no model yet, `print` with `file=` or `**`, which calls the write method of the object that it gets, and `print` other than as a callee, where a call that the rules don't see may pass it `file=`; `int`, `float`, `bool`, `complex` or `object` other than as a type; a call of a builtin with arguments that none of its admitted forms takes, e.g. `iter(f, sentinel)`; and a builtin whose admitted forms are only some of CPython's, e.g. `min` or `iter`, other than as a callee, where a call that the rules don't see may use another form"
  | .unmodelledDunder => "a dunder attribute or method that has no model yet, a dunder read on a builtin value, function or class that the syntax shows, e.g. `[].__len__()` or `iter.__call__`, or on a receiver that may be one, e.g. `(K if c else list).__len__`, a dunder read on a program class or on an instance of one that no class body of its MRO binds before a class outside the program, e.g. `D.__len__` or `D().__len__()` for `class D(list)`, a dataclass's generated `__init__`, or `K().__repr__()` for a class `K` whose body doesn't bind `__repr__`, a dunder read on a value whose type the syntax doesn't show, e.g. `x.__len__()` on a parameter `x` or `self.__len__()` on a method's first parameter, which a call through the class may pass any value, other than on `super()` in a method, and `__mro__` other than on a program class"
  | .computedName => "a name of `getattr`, `hasattr`, `setattr` or `delattr` that attribute syntax can't spell, e.g. `\"a-b\"`, or `\"__x\"` inside a class, which CPython doesn't rename; `getattr` or `hasattr` used other than as a callee; or a format string that may read attributes or items"
  | .computedBase => "a class base that the pass can't resolve, e.g. `class C(make())`, a base that may be a class outside the program, bases with more than 4 possible MROs, or a base whose layout and class creation the rules don't model, e.g. `int`, `bool` or `enum.Enum`. The rules model `object`, the program's classes, the builtin exceptions, the builtin collections, the typing aliases of `list`, `dict`, `set` and `tuple`, `TypedDict` and `FrozenInstanceError`. A subscripted base is admitted only as `dict[…]`, `list[…]` or `set[…]`, or as `List[T]`, `Set[T]` or `Dict[K, V]` whose arguments are builtin names other than those that start with `_`, `None`, program classes, and subscripted `list`, `dict`, `set`, `frozenset`, `tuple` or `type` (such as `type[int]`), for both forms of a head that isn't subscripted already. CPython 3.12 fails to create a class with a base such as `P[int]`, `List[int][str]`, `B[str]` after `B = List[int]`, or `Dict[int]`, and the rules don't admit the type arguments of other bases yet, e.g. of `tuple[int]` or `Tuple[int, int]`"
  | .classCreation => "a class statement that CPython 3.12 fails to create in a world that its bases allow: a duplicate base, bases with no consistent MRO, bases whose instance layouts conflict, e.g. `class E(StopIteration, SystemExit)` or `class X(dict, list)`, a nonempty `__slots__` on a subclass of `tuple` or `bytes`, a TypedDict with a base that is neither a TypedDict nor `Generic`, a `__slots__` entry that isn't an identifier, or a `__slots__` entry that the class body also binds, `__slots__` itself included; and a `@dataclass` that CPython 3.12 refuses or reads differently: `order=True` with `eq=False`, `order=True` with the class's own `__lt__`, `__le__`, `__gt__` or `__ge__`, or a field whose name a base or the metaclass `type` binds, which `@dataclass` takes as the field's default. The rule checks the MRO over the classes' names, where a typing alias such as `List[int]` stands for the classes that CPython's `__mro_entries__` gives, `list` and `Generic`. It models the layouts of every class that `computed-base` admits as a base, and `computed-base` admits a subscripted base only in the forms that CPython creates as their head, so the rule decides the creation of every class of an admitted program, with one gap. A read of a name that nothing has bound yet when the class statement runs, e.g. `class C(P)` before `class P`, where CPython raises NameError, is not covered yet"
  | .userEquality => "a user `__eq__`, `__ne__` or `__hash__`"
  | .keysBinding => "a binding of `keys` on a program object: a method, a class attribute, a `__slots__` entry, a dataclass field or a write. CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the rules don't model; a write by a computed name is the analysis-based rule `computed-attribute-name`"
  | .unmodelledSyntax => "a construct of the Python syntax that no rule admits yet: `try` with `except*`, a t-string, the `!a` conversion of an f-string field, or of a field of a literal format string of `str.format` or `str.format_map`, a format spec with a nested replacement field in either, e.g. `f\"{x:>{w}}\"` or `\"{:{}}\".format(x, w)`, a literal `%` format with a `%(name)` field, or with no positional field and a right operand that isn't a tuple display, which CPython reads as a mapping, a `%` whose left operand isn't a str literal and whose right operand isn't a tuple display, a number or a str literal, which CPython reads by its type, a str constant that may hold a lone surrogate code point, a private name `__x` that code inside a class reads or binds, also as an import's module or a module's attribute, which CPython renames, e.g. to `_C__x` in class `C` (the exceptions are an attribute of a value that isn't a module, and a member that the class body binds itself, but not a TypedDict's item), a name there spelled as CPython renames one, e.g. `_C__x`, and `*` other than in a call's arguments, an element of a list, tuple or set display that isn't a subscript's index, e.g. `d[*i]`, or an element of an assignment target, and `*` anywhere in a `del` target; and a module whose AST's positions may not be the byte offsets of its source text, or don't nest as its tree does, which the rules compare to tell nodes apart and to nest them: a module that comes without its text, or whose text has a carriage return that no line feed follows or a coding declaration of an encoding that may decode it otherwise than UTF-8 does, one whose AST gives two names, import aliases, parameters, `def` or `class` statements, lambdas or comprehensions one start, and one whose nodes lie, by their ranges, in other nodes than the tree puts them in, or whose statements don't follow the tree's order"
  | .syntaxError => "a module that CPython 3.12's compiler refuses for a reason that the translator's scope pass finds: a conflicting `global` or `nonlocal`, a duplicate parameter or keyword argument, a misplaced starred target, a forbidden assignment expression in a comprehension, `import *` in a function, a misplaced `yield`, `return`, `break` or `continue`, or a bare `except:` that isn't last; or a binding of `__debug__`, which the pass finds itself. The parser refuses every module that the compiler refuses; this rule covers an AST that doesn't come through it, e.g. a `.ion` input"
  | .exceptClause => "an `except` type that may not name an exception class, or a tuple of them, when its clause is tested"
  | .nestedClass => "a `class` statement that isn't a statement of the module body itself"
  | .functionDecorator => "a function decorator other than `@property`, its setter, `@classmethod` and `@staticmethod` in a class body"
  | .generator => "a generator function"
  | .coroutine => "a coroutine: `async def`, `await`, `async for`, `async with`, an async comprehension, or the `asyncio` package"
  | .classDecorator => "a class decorator other than `@dataclass` with literal known arguments, or `dataclass` used other than as one; `slots=True` is no known argument, since `@dataclass` then returns a new class"
  | .stubContract => "a function without a body whose return type is open: no return annotation, or something the returned value can hold is `Any`, `object`, a generic without type arguments, a field without an annotation, or a name that the pass doesn't follow"
  | .stubForwardReference => "a function without a body whose return type has a string that isn't a field's plain name or a `Literal` value"
  | .globalNonlocal => "a `global` or `nonlocal` statement"
  | .walrus => "an assignment expression (`:=`)"
  | .lambdaParameters => "a `lambda` with defaults, `*args`, `**kwargs`, keyword-only or positional-only parameters"
  | .classBody => "a class body statement other than a method, an annotated field without a default whose name has no parentheses (`(x): int` declares no field), a literal `__slots__`, a docstring, `pass` or `...`"
  | .comprehensionShape => "a list or set comprehension or a generator expression with more than one `for` clause or a target that isn't a name, or a dict comprehension whose target isn't a name or a flat tuple of two or more names, or that binds a name twice"
  | .generatorExpression => "a generator expression other than the sole argument of an eager builtin, or a lazy builtin (`zip`, `enumerate`, `map`, `filter`, `reversed`) other than called as the iterable of a `for` or a comprehension, or as the first positional argument of an eager builtin (the sole one for `min` and `max`)"
  | .slice => "a slice (`a[i:j]`)"
  | .dictUnpacking => "`**mapping` in a dict display"
  | .matchStatement => "a `match` statement"
  | .typeParameters => "PEP 695 type parameters and the `type` statement"
  | .valueConstant => "a `bytes` or complex constant, or `...` other than in an annotation, as a stub's body (`...`, then optionally an `if False:` block without `else` or `elif` that states a contract) or as a class's whole body"
  | .defaultAnnotation => "a parameter's constant default that isn't a value that PyLate v0 builds for the parameter's annotation, as PyLate v0 reads the annotation, e.g. `def f(x: bool = \"a\")` or `def f(x: Literal[\"red\"] = \"blue\")`. A default of an annotated parameter that isn't a constant is rejected too, e.g. `def f(x: str = 1 + 1)` or `def f(x: tuple[int, int] = (0, 0))`, since the pass doesn't decide its type yet. PyLate v0 builds a root function's parameters from their annotations and ignores their defaults, so a call that takes such a default would get wrong facts: with `def f(x: bool = \"a\")`, `f()` would get the fact that `x * 2` is an int, where CPython gives the str `\"aa\"`"
  | .typingNameBinding => "a binding of a name that PyLate v0 reads by its spelling in an annotation, `Any`, `Optional`, `Union`, `Required`, `NotRequired`, `ReadOnly`, `Annotated`, `Literal`, `List`, `Dict`, `Set`, `Tuple`, `TypedDict`, `NoneType`, `NotImplementedType` or `typing`, to something other than the member of `typing` of that name, e.g. `List = str` or `from typing import Dict as List`: PyLate v0 would read `x: List` as a list"
  | .mutationDuringIteration => "a loop over a dict or set that PyLate v0 finds certainly changes its keys and then takes another step, where CPython raises RuntimeError. Nothing proves that PyLate v0 sees every raise, so this may also reject a program that raises before the loop"
  | .getitemIteration => "iteration through `__getitem__` without `__iter__`"
  | .typedDictShape => "a TypedDict operation that changes its declared shape"
  | .modelNames => "a name that a PySpec model class doesn't define, read from the class (`C.extra`); a model class used other than as a callee, an attribute's base, an annotation, an `except` type, a class that `isinstance` or `issubclass` tests against, or a base; a model class subscripted, or read through an instance; a model type alias used outside an annotation; a model function or method used other than as a callee, or an attribute of one; a submodule `p.q` read before the module loads it, or one whose package's model also binds `q`; a name whose bindings don't agree on whether it stands for a model module or class, e.g. `from lib import C` and `C = 5`; a model class whose MRO the pass can't compute, e.g. one with a standard-library base such as `enum.Enum`, or a module that an instance of it may reach; or PySpec models that can't be read, e.g. two inputs of one module. The rule trusts the models: an admitted verdict, not only the checked rules, rests on what they say the library defines"
  | .modelSpecialMethods => "an operation on a fresh instance of a PySpec model class (e.g. `len(C())`) whose special method no model class of its MRO defines, as CPython looks it up, unless a model class of the MRO declares `__new__`, which may give an instance of another class"
  | .modelContract => "a call of a PySpec model function or method whose return type is open, or one that the IR's return test gives no test for, e.g. `None`, `list[int]` or `int | datetime.datetime`, since the IR states nothing about such a value, unless the return type is `None` alone and the call's value is discarded; a call of a model class whose instances may hold a value of an open type, a parameter of a function or a method, not a stub, or a field of a dataclass, which is a parameter of the `__init__` that the dataclass gets, whose annotation may hold an instance of such a model class, also through a string, a container, or a field of a program class or a TypedDict, a call of `__init__` through an instance whose value isn't discarded, or a read of an open field of a model exception that an `except ... as` caught; open is as for `stub-contract`, and below the top level of a value that a call returns or of a field's value, the element types, e.g. the `int`s of a `List[int]`, and the values of a TypedDict's declared keys count as declared by the trusted assumption about element types, §12.9's *Model values* and *Model returns*; a model's TypedDict is closed in its declared keys when the types of their values are, and may have other keys, with values of any type, which `model-special-methods` covers; a model class's field is also open when its type nests type arguments deeper than 16 levels, where the IR's record stops, a conservative choice; a call's string arguments pick among a function's overloads. An admitted verdict, not only the checked rules, rests on the models' declared types and on that trusted assumption, which `py.admission` lists under `trustingModels`"
  | .modelCallbacks => "a value that may be a program callable, handed to a call of a PySpec model function, method or class, or written into a value that the models give: the library may call it, which runs program code (docs/PythonToDyn.md §6.10, item 5). In each overload that the call may pick, a scalar parameter, whose declared type has only literals, `None`, `int`, `float`, `complex`, `bool`, `str`, `bytes`, `bytearray` and model classes without a metaclass of their own, without type arguments, takes any argument, since the IR's requires clause tests it. A schema-closed parameter, whose type at every depth is such a scalar, a `List`, `Sequence`, `Dict` or `Mapping` of schema-closed types, or a TypedDict of schema-closed members, takes a display whose parts the types of their positions take, where a TypedDict position takes only a dict display whose keys are literal strings that it declares, and the name of a list or a dict of scalars that a function binds once to a display, or of a dict that it binds once to a dict comprehension, and passes from its own body, writes only in statements before the call's own, in the function's body and outside every loop around the call, and reads elsewhere only by pure reads, anywhere, lambdas included, where the name itself stands in the position: the whole argument of `len` or the first argument of `isinstance`, an iteration, an operand of a chain of `in` and `not in` that is the chain's last or whose next operand is a constant or a display, a subscript load, or a call of `keys`, `values`, `items`, `get`, `count`, `index` or `copy`. A name bound once to a dict comprehension passes only at a parameter whose every part with type arguments is a mapping, e.g. `Optional[Dict[str, bool]]` but not `Union[List[str], Dict[str, bool]]`. Inside the call, the name passes only as an argument, a keyword argument's value or an element of a display argument, through displays only, and never inside `*x` or `**x`; any other occurrence there counts as one outside the call, e.g. the second `d` of `take(d, keep(d))`. No read gives a name or another call the container, a view or a copy of it: a scalar read (a subscript load, or `get`, `count` or `index`) stands only in a comparison, a `not`, `and` or `or`, or a test, and a view or a copy (`keys`, `values`, `items` or `copy`) only as an iteration's source, a comparison's operand or a whole statement. A read in a comprehension counts only if an eager builtin, e.g. `all`, consumes the comprehension at once. A TypedDict's `Required`, `NotRequired` and `ReadOnly` members are read as their types. Any other parameter, e.g. one whose type holds `Any`, `object`, a type variable, `Callable`, `Exception` or a lazy type, takes only constants and displays of constants, so a generator passed to a model call stays rejected. So `lib.upload(\"f\", 1)` is admitted for `upload(name: str, cb: Any)`, and `lib.upload(\"f\", progress)`, `lib.upload(\"f\", [progress])` and `lib.upload(\"f\", xs.append)` are rejected. A starred argument `*x` may fill every positional parameter from its position on, and so may each later positional argument; `**x` may fill every parameter. A mutating method call, e.g. `append`, an attribute or item store and `x += v`, on a value that the models give, through a name or a chain that the rules resolve, a model call that it holds, or a read of a name that may get a binding whose value holds a model call or a read of such a name anywhere, also through a subscript or an attribute, e.g. `y = x` or `n = c.nxt`, take only constants and displays of constants. So do an item store's key and a call of a mutating method through its builtin class, `list`, `dict` or `set`, for its first argument, e.g. `list.append(xs, f)`, and a `for`, `with` or comprehension target that stores into a value that the models give is rejected, e.g. `for c.a in [f]`. In a module that a model value may reach, a `setattr` call with a starred argument among its first three is rejected, whatever its receiver. A call or a write that the rules don't resolve falls to the analysis-based rule `model-callbacks`, which is unchecked in a module that a model value may reach. The rule relies on the class rules: a program subclass of `int`, `float`, `complex`, `bool` or a model class is rejected (`computed-base`), and so is any use of `bytes` and `bytearray` (`unmodelled-builtin`, `raw-memory`); a program subclass of `str` defines no name that `str` has and no `__call__` (`mro-bypass`). So a value at a scalar position can't be called as program code. The other dunders of a `str` subclass, e.g. `__index__`, and a callable that the program stores in an object that the library holds fall under the half of item 5 that stays a trust"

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
  | .classNamespace | .exceptClause => "POMAD §5.2"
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
  | .unmodelledModule | .unmodelledMember => "CGEN-9"
  | .classCreation => "CPython 3.12's class creation"
  | .syntaxError => "CPython 3.12's compiler"
  | .nestedClass => "CGEN-2"
  | .functionDecorator => "CGEN-5"
  | .generator => "CGEN-6"
  | .coroutine => "CGEN-7, CMPR-5"
  | .classDecorator => "CGEN-8"
  | .stubContract | .stubForwardReference | .modelContract | .modelCallbacks => "CGEN-10"
  | .globalNonlocal => "BIND-1"
  | .walrus => "BIND-2"
  | .lambdaParameters => "BIND-3"
  | .classBody => "SHAPE-2"
  | .comprehensionShape => "CMPR-1"
  | .generatorExpression => "CMPR-4"
  | .slice => "COLL-1"
  | .dictUnpacking => "COLL-2"
  | .matchStatement => "PATMAT-1"
  | .typeParameters => "ANNO-2"
  | .valueConstant => "VALS-1"
  | .defaultAnnotation | .typingNameBinding => "docs/PythonToDyn.md §11"
  | .mutationDuringIteration => "CMPR-3"
  | .typedDictShape => "POMAD §4.9"
  | .modelNames | .modelSpecialMethods => "docs/PythonToDyn.md §11, The admission rule for PySpec models"
  | .moduleValue | .keysBinding | .unmodelledSyntax => "docs/PythonToDyn.md §11"

/-- Whether the rule rejects by design or not yet. -/
def Rule.reason : Rule → Reason
  | .unmodelledModule | .unmodelledMember | .unmodelledBuiltin | .unmodelledDunder | .computedName | .computedBase | .userEquality | .keysBinding => .notYet
  | .defaultAnnotation | .typingNameBinding | .stubForwardReference | .nestedClass | .generator | .coroutine | .globalNonlocal | .walrus | .lambdaParameters | .classBody | .generatorExpression | .slice | .dictUnpacking | .matchStatement | .typeParameters | .valueConstant | .unmodelledSyntax => .notYet
  | .dynamicCode | .dynamicImport | .threadsSignals | .finalization | .rawMemory | .builtinsModule
  | .introspection | .identity | .hashing | .annotations | .moduleValue | .rigidShapes
  | .frozenClassGraph | .mroBypass | .classNamespace | .metaclass | .rebinding | .importCycle
  | .classCreation | .syntaxError | .exceptClause | .functionDecorator | .classDecorator
  | .stubContract | .comprehensionShape | .mutationDuringIteration | .getitemIteration
  | .typedDictShape | .modelNames | .modelSpecialMethods | .modelContract | .modelCallbacks => .byDesign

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

export StrataPython.AstWalk (walkStmts walkStmt walkExpr ann_mem_sizeOf)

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

/-- Whether a name is private, `__x` but no dunder: inside a class, CPython 3.12 renames it,
e.g. to `_C__x`. -/
def isPrivateName (n : String) : Bool :=
  n.startsWith "__" && !isDunder n

/-- `name` mangled in class `cls`: `__x` in class `_C` is `_C__x`. -/
def mangle (cls name : String) : String :=
  let stripped := cls.dropWhile (· == '_')
  if name.startsWith "__" && !name.endsWith "__" && !stripped.isEmpty then
    s!"_{stripped}{name}"
  else name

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

/-- Python 3.12's keywords that are no expression on their own: `"class"` is no forward
reference, but `"None"` is. -/
def pythonKeywords : List String :=
  ["and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif",
   "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda",
   "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"]

/-! ## Attribute access through `getattr`, `hasattr`, `setattr` and `delattr` (REFL-1)

The rules read a call of one of these builtins whose name is a literal as the attribute access
that it makes: `getattr(o, "a")`, `getattr(o, "a", d)` and `hasattr(o, "a")` as the read `o.a`,
`setattr(o, "a", v)` as the write `o.a = v`, and `delattr(o, "a")` as `del o.a`. The pass's nodes
(`nodes`) hold each such access as an attribute node right after its call, so every rule that
looks at attribute nodes checks it as it checks `o.a`. The translator lowers these calls as calls,
in their own order of evaluation. -/

/-- Whether a string is a plain identifier, of ASCII letters, digits and `_`. -/
def isIdentifier (s : String) : Bool :=
  !s.isEmpty && s.all (fun ch => ch.isAlphanum || ch == '_') && !(s.front.isDigit)

/-- Whether attribute syntax can spell the name `s`: a plain identifier (`isIdentifier`) that is no
keyword, so that `o.s` is the attribute named `s`. -/
def isAttributeName (s : String) : Bool :=
  isIdentifier s && !(pythonKeywords ++ ["False", "None", "True"]).contains s

/-- What a call of `getattr`, `hasattr`, `setattr` or `delattr` does to an attribute. -/
inductive AttrCallKind where
  /-- `getattr(o, n)` or `hasattr(o, n)`, and `getattr(o, n, …)` whose number of arguments isn't
  known, e.g. `getattr(o, n, *xs)`: such a call may raise AttributeError as `getattr(o, n)`
  does. -/
  | read
  /-- `getattr(o, n, d)`: a read that gives `d` instead of raising AttributeError. -/
  | readOrDefault
  /-- `setattr(o, n, v)`. -/
  | write
  /-- `delattr(o, n)`. -/
  | delete
  deriving DecidableEq, Repr

/-- The builtins that access an attribute by a name that they take as a value. -/
def attrBuiltins : List String := ["getattr", "hasattr", "setattr", "delattr"]

/-- A call of `getattr`, `hasattr`, `setattr` or `delattr`, as the attribute access that it
makes. -/
structure AttrCall where
  /-- The builtin that the call calls. -/
  builtin : String
  kind : AttrCallKind
  /-- The receiver, if the call passes it as a plain first argument. -/
  receiver : Option (expr SourceRange)
  /-- The name, if the call passes it as a plain second argument. -/
  nameArg : Option (expr SourceRange)
  /-- The attribute's name, if the call passes the receiver as a plain first argument and the
  name as a string literal, as a plain second argument, whatever its later arguments:
  `getattr(o, "a", *xs)` and `setattr(o, "a", 1, **{})` name `a`. Any other call's name counts as
  computed: `getattr(o, *["a"])` too. -/
  name : Option String
  /-- The number of the call's arguments, if no argument is starred and none is passed by
  keyword. -/
  arity : Option Nat

/-- The attribute access that `e` makes, if it is a call of `getattr`, `hasattr`, `setattr` or
`delattr` by name. A call of `getattr` whose number of arguments isn't known (`AttrCall.arity`)
is a `read`, which the rules check as strictly as `getattr(o, n)`. -/
def attrCall? : expr SourceRange → Option AttrCall
  | .Call _ (.Name _ f _) args kws =>
    let plain (e : expr SourceRange) : Bool := match e with
      | .Starred .. => false
      | _ => true
    let arity := if kws.val.isEmpty && args.val.all plain then some args.val.size else none
    let kind? : Option AttrCallKind := match f.val with
      | "getattr" => some (if arity == some 3 then .readOrDefault else .read)
      | "hasattr" => some .read
      | "setattr" => some .write
      | "delattr" => some .delete
      | _ => none
    kind?.map fun kind =>
      let receiver := (args.val[0]?).filter plain
      let nameArg := if (args.val.take 2).all plain then args.val[1]? else none
      { builtin := f.val, kind, receiver, nameArg, arity
        name := nameArg.bind strLit? }
  | _ => none

/-- The attribute node that stands for the access of `call` (`attrCall?`), when its name is a
literal that attribute syntax spells (`isAttributeName`): `o.a`, with the call's range, as a read,
a write or a delete. -/
def attrAccessNode? (call : expr SourceRange) : Option Node :=
  match attrCall? call with
  | some { kind, receiver := some o, name := some a, .. } =>
    if isAttributeName a then
      let r := call.ann
      let ctx : StrataPython.expr_context SourceRange := match kind with
        | .read | .readOrDefault => .Load r
        | .write => .Store r
        | .delete => .Del r
      some (.expr (.Attribute r o ⟨r, a⟩ ctx))
    else none
  | _ => none

/-- The objects of the calls of `getattr` and `hasattr` with a literal name (`attrAccessNode?`), by
their ranges as `(start, stop)`. The rules read such a call as the read `o.a`, but `o` is an
argument of the call, not the base of an attribute read: a module there is a module used as a
value, e.g. `lib` in `getattr(lib, "sub")`. -/
def attrReadObjects (ns : Array Node) : Std.HashSet (Nat × Nat) :=
  ns.foldl (fun s n => match n with
    | .expr e@(.Call ..) => match attrAccessNode? e with
      | some (.expr (.Attribute _ o _ (.Load _))) => s.insert (o.ann.start.byteIdx, o.ann.stop.byteIdx)
      | _ => s
    | _ => s) {}

/-- The callee `f` as the rules read it: for a call of `getattr` with a literal name, the attribute
that it reads (`attrAccessNode?`), e.g. `str.format` for `getattr(str, "format")`; `f` itself
otherwise. -/
def calleeView (f : expr SourceRange) : expr SourceRange :=
  match attrAccessNode? f with
  | some (.expr a@(.Attribute _ _ _ (.Load _))) => a
  | _ => f

/-- The nodes of `stmts` (`AstWalk.nodes`), with the attribute access of each call of `getattr`,
`hasattr`, `setattr` or `delattr` whose name is a literal (`attrAccessNode?`) right after the
call, and the read of each augmented assignment's target that is a name or an attribute right
after the assignment: `x += 1` and `o.a += 1` read `x` and `o.a` before they write them. -/
def nodes (stmts : Array (stmt SourceRange)) : Array Node :=
  (AstWalk.nodes stmts).flatMap fun n => match n with
    | .expr e@(.Call ..) => match attrAccessNode? e with
      | some a => #[n, a]
      | none => #[n]
    | .stmt (.AugAssign _ (.Name r x _) _ _) => #[n, .expr (.Name r x (.Load r))]
    | .stmt (.AugAssign _ (.Attribute r o a _) _ _) => #[n, .expr (.Attribute r o a (.Load r))]
    | n => #[n]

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
  /-- `x = e` or `x: T = e`, with a single name target. -/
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

/-- The attributes that the class patterns in `p` read from the subject: the names of their
keyword patterns, as `x` in `case P(x=1)`, each with its class pattern's range. -/
def classPatternAttrs (p : pattern SourceRange) : Array (String × SourceRange) :=
  match p with
  | .MatchValue .. | .MatchSingleton .. | .MatchStar .. => #[]
  | .MatchSequence _ ps | .MatchOr _ ps =>
    ps.val.attach.flatMap fun ⟨q, _⟩ => classPatternAttrs q
  | .MatchMapping _ _ ps _ => ps.val.attach.flatMap fun ⟨q, _⟩ => classPatternAttrs q
  | .MatchClass r _ ps names kps =>
    names.val.map (fun n => (n.val, r)) ++
      ps.val.attach.flatMap (fun ⟨q, _⟩ => classPatternAttrs q) ++
      kps.val.attach.flatMap (fun ⟨q, _⟩ => classPatternAttrs q)
  | .MatchAs _ inner _ =>
    match _h : inner.val with
    | some q => classPatternAttrs q
    | none => #[]
termination_by sizeOf p
decreasing_by all_goals walk_decreasing

/-- The name that statement `s` assigns alone, and its value: `x` and `v` in `x = v` and in
`x: T = v`. -/
def singleAssignment? : stmt SourceRange → Option (SourceRange × expr SourceRange)
  | .Assign _ ts v _ => match ts.val with
    | #[.Name r _ _] => some (r, v)
    | _ => none
  | .AnnAssign _ (.Name r _ _) _ v _ => v.val.map (r, ·)
  | _ => none

/-- What the bindings of some nodes depend on, each fact by a name's start. -/
structure BindingFacts where
  /-- The targets of walruses (`:=`). -/
  walrus : Std.HashSet Nat := {}
  /-- The names of `x: int` with no value, which bind nothing, but make the name a local of a
  function (`nodeBindings`). -/
  declared : Std.HashSet Nat := {}
  /-- The value of each assignment to a single name: `x = v` or `x: T = v`. -/
  assigned : Std.HashMap Nat (expr SourceRange) := {}

/-- `f` with the facts that the node `n` gives. -/
def BindingFacts.add (f : BindingFacts) : Node → BindingFacts
  | .expr (.NamedExpr _ t _) => { f with walrus := f.walrus.insert t.ann.start.byteIdx }
  | .stmt s =>
    let f := match s with
      | .AnnAssign _ (.Name r ..) _ v _ =>
        if v.val.isNone then { f with declared := f.declared.insert r.start.byteIdx } else f
      | _ => f
    match singleAssignment? s with
    | some (r, v) => { f with assigned := f.assigned.insert r.start.byteIdx v }
    | none => f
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

/-- The starts of the names `N` in the decorators `@N.setter`, `@N.getter` and `@N.deleter` of a
def `N`, where an earlier def `N` of the same class body is a property. Such a read gets the
property, the class body's own binding. -/
def propertyAccessorReads (body : Array (stmt SourceRange)) : Std.HashSet Nat := Id.run do
  let mut props : Std.HashSet String := {}
  let mut out : Std.HashSet Nat := {}
  for st in body do
    match st with
    | .FunctionDef _ n _ _ decos .. =>
      for d in decos.val do
        match d with
        | .Attribute _ (.Name r p _) a _ =>
          if p.val == n.val && props.contains n.val && ["setter", "getter", "deleter"].contains a.val then
            out := out.insert r.start.byteIdx
        | _ => pure ()
      if decos.val.any (fun | .Name _ x _ => x.val == "property" | _ => false) then
        props := props.insert n.val
    | _ => pure ()
  return out

/-! ## The names of every scope -/

/-- What a function's or class's body binds and declares in its own statements, outside its
nested scopes. -/
structure ScopeNames where
  /-- The bindings, in order, as `scopeBindings` gives them. -/
  bindings : Array Binding := #[]
  /-- The names that `global` declares. -/
  globals : Std.HashSet String := {}
  /-- The names that `nonlocal` declares. -/
  nonlocals : Std.HashSet String := {}
  /-- The names that `global` or `nonlocal` declare. -/
  outside : Std.HashSet String := {}
  /-- The class statements. -/
  classes : Array (stmt SourceRange) := #[]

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
class's body. -/
private def OpenScope.close (stack : Array OpenScope) (out : ScopeTable) :
    Array OpenScope × ScopeTable :=
  match stack.back? with
  | none => (stack, out)
  | some s =>
    let out := if s.kept then out.insert (s.range.start.byteIdx, s.range.stop.byteIdx) s.names
      else out
    (stack.pop, out)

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
        stack := stack.modify i fun s => { s with
          names.nonlocals := xs.val.foldl (·.insert ·.val) s.names.nonlocals
          names.outside := xs.val.foldl (·.insert ·.val) s.names.outside }
    | .stmt c@(.ClassDef cr ..) =>
      if let some i := OpenScope.owner? stack cr false then
        stack := stack.modify i fun s =>
          { s with names.classes := s.names.classes.push c }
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
