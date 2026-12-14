/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Reading `__annotations__` that was never set

CPython 3.12 gives a function without annotations a new empty dict at the first read of its
`__annotations__`, and keeps it, so that every later read gives the same dict. A class whose own
namespace has no `__annotations__` gets a new empty dict there in the same way, also after
`del C.__annotations__`, and also when a base has annotations; the programs see it in the class's
`__dict__`. These programs read both, also through `hasattr`, `getattr`, and the copy of a
class's (or a `super` object's) names that `staticmethod` and `classmethod` make, beside the cases
that stop with a gap: a C type and a model's class of `typing`, whose namespaces the model doesn't
hold as CPython's dict, and a class whose entry is `None`. The copy of `staticmethod` and
`classmethod` also stops with a gap where the model can't follow CPython's: on a built-in heap type
or a built-in object such as `exit`, on an exception or a member descriptor, at a second `__init__`
or one after a write to the wrapper, and at the deletion of a name that the model didn't copy. The
test compares traces with CPython 3.12.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.AnnotationsReadTest

open Strata.Dyn.Exec.Diff

/-- The programs, by name, with their verdicts. -/
private meta def cases : List (String × Verdict × String) := [
  ("functionNeverSet", .agree, r#"def f(): pass
a = f.__annotations__
print(a, a is f.__annotations__)
"#),
  ("functionKeepsWrites", .agree, r#"def f(): pass
a = f.__annotations__
a["x"] = int
print(f.__annotations__, a is f.__annotations__)
g = lambda: 0
print(g.__annotations__)
def h(x: int): pass
print(h.__annotations__)
"#),
  ("methodThroughClassAndInstance", .agree, r#"class C:
    def m(self): pass
a = C.m.__annotations__
print(a, C().m.__annotations__ is a)
"#),
  ("hasattrAndGetattr", .agree, r#"def f(): pass
print(hasattr(f, "__annotations__"))
def g(): pass
b = getattr(g, "__annotations__", None)
print(b, b is g.__annotations__)
"#),
  ("readInComprehension", .agree, r#"def main(): pass
ann = [main.__annotations__ for x in [1, 2]]
print(ann, ann[0] is ann[1], ann[0] is main.__annotations__)
"#),
  ("functionCleared", .agree, r#"def f(x: int): pass
old = f.__annotations__
del f.__annotations__
a = f.__annotations__
print(old, a, a is old, a is f.__annotations__)
f.__annotations__ = None
b = f.__annotations__
print(b, b is a, b is f.__annotations__)
try:
    f.__annotations__ = 5
except TypeError as e:
    print("TypeError:", e)
print(b is f.__annotations__)
def g(): pass
del g.__annotations__
print(g.__annotations__)
"#),
  ("classNeverSet", .agree, r#"class C: pass
try:
    C.__dict__["__annotations__"]
except KeyError:
    print("no entry")
a = C.__annotations__
print(a, a is C.__annotations__, C.__dict__["__annotations__"] is a)
D = type("D", (), {"__module__": __name__})
print(D.__annotations__, D.__dict__["__annotations__"] is D.__annotations__)
class M(type): pass
class E(metaclass=M): pass
print(E.__annotations__, E.__dict__["__annotations__"] is E.__annotations__)
"#),
  ("classOwnNotBase", .agree, r#"class A:
    x: int
class B(A): pass
i = B()
print(i.__annotations__)
b = B.__annotations__
print(b, A.__annotations__, b is A.__annotations__, b is B.__annotations__)
print(i.__annotations__, B.__dict__["__annotations__"] is b)
"#),
  ("classAfterDel", .agree, r#"class C:
    x: int
old = C.__annotations__
del C.__annotations__
a = C.__annotations__
print(old, a, a is old, a is C.__annotations__, C.__dict__["__annotations__"] is a)
"#),
  ("classHasattrAndGetattr", .agree, r#"class C: pass
print(hasattr(C, "__annotations__"), C.__dict__["__annotations__"])
class D: pass
print(getattr(D, "__annotations__", 5), D.__dict__["__annotations__"] is D.__annotations__)
"#),
  -- `staticmethod` copies the annotations of the object it wraps with an attribute read, inside
  -- its own body.
  ("readInsideBuiltin", .agree, r#"class M(type): pass
class C(metaclass=M): pass
s = staticmethod(C)
print(s.__annotations__, s.__annotations__ is C.__annotations__)
"#),
  -- On a class, `staticmethod` and `classmethod` read `__module__`, `__name__`, `__qualname__`,
  -- `__doc__` and `__annotations__` in this order, with the attribute protocol.
  ("staticmethodOfClass", .agree, r#"class C: pass
sm = staticmethod(C)
print(hasattr(C(), "__annotations__"), C().__annotations__, C.__dict__["__annotations__"])
"#),
  ("classmethodOfClass", .agree, r#"class C: pass
cm = classmethod(C)
print(hasattr(C(), "__annotations__"), C.__dict__["__annotations__"])
"#),
  ("staticmethodRunsDocGet", .agree, r#"class D:
    def __get__(self, obj, cls=None):
        print("doc get")
        return "doc"
class C:
    __doc__ = D()
sm = staticmethod(C)
print("made")
"#),
  -- A `__doc__` that raises stops the copy before `__annotations__` is read.
  ("staticmethodDocRaises", .agree, r#"class D:
    def __get__(self, obj, cls=None):
        raise KeyError("x")
class C:
    __doc__ = D()
try:
    staticmethod(C)
except KeyError as e:
    print("KeyError", e)
print(hasattr(C(), "__annotations__"))
"#),
  -- The copied names of a class, and an AttributeError of a subclass, which the copy passes over.
  ("staticmethodCopiesNames", .agree, r#"class Outer:
    class C:
        "the doc"
sm = staticmethod(Outer.C)
cm = classmethod(Outer.C)
print(sm.__name__, sm.__qualname__, sm.__module__, sm.__doc__)
print(cm.__name__, cm.__qualname__, cm.__module__, cm.__doc__)
"#),
  ("staticmethodPassesAttributeError", .agree, r#"class MyAE(AttributeError): pass
class D:
    def __get__(self, obj, cls=None):
        raise MyAE("nope")
class C:
    __doc__ = D()
sm = staticmethod(C)
print(C.__dict__["__annotations__"], sm.__name__)
"#),
  -- A `super` object's reads run the `__get__` of a descriptor of a base.
  ("staticmethodOfSuper", .agree, r#"class D:
    def __get__(self, obj, cls=None):
        print("doc get", type(obj).__name__, cls.__name__)
        return "doc"
class A:
    __doc__ = D()
class B(A):
    def m(self):
        return classmethod(super())
s = staticmethod(super(B, B()))
B().m()
print("made")
"#),
  -- A built-in type's names are copied as data.
  ("staticmethodOfBuiltinType", .agree, r#"class K:
    f = staticmethod(ValueError)
    h = staticmethod(int)
print(K.f("a"), K.h("3"), K.__dict__["h"].__name__, K.__dict__["f"].__qualname__)
"#),
  -- The same copy of a C type or of a model's class of `typing` reads their `__annotations__`,
  -- which stops with a gap as below.
  ("staticmethodOfCTypeGaps",
    .gap "the __annotations__ of a class whose namespace has none is not modelled yet",
    r#"t = type(list[int])
s = staticmethod(t)
print("made")
"#),
  ("staticmethodOfModelClassGaps",
    .gap "the __annotations__ of a class whose namespace has none is not modelled yet",
    r#"import typing
s = staticmethod(typing.ForwardRef)
print("made")
"#),
  -- A second `__init__` on a wrapper copies the new callable's names over the old ones.
  ("staticmethodInitAgainGaps",
    .gap "a second staticmethod.__init__ on a wrapper is not modelled yet",
    r#"class C:
    "C doc"
def g(): pass
sm = staticmethod(C)
sm.__init__(g)
print(sm.__qualname__)
"#),
  ("classmethodInitAgainGaps",
    .gap "a second classmethod.__init__ on a wrapper is not modelled yet",
    r#"class A:
    "A doc"
class B(A): pass
def g():
    "g doc"
cm = classmethod(super(B, B()))
cm.__init__(g)
print(cm.__doc__)
"#),
  -- After a first copy that the model doesn't make (a module's names gap where they are read),
  -- CPython's wrapper keeps the names that the second callable lacks.
  ("staticmethodInitAfterWaitGaps",
    .gap "a second staticmethod.__init__ on a wrapper is not modelled yet",
    r#"import typing
class A: pass
class B(A): pass
sm = staticmethod(typing)
sm.__init__(super(B, B()))
print(sm.__name__)
"#),
  ("classmethodInitAfterWaitGaps",
    .gap "a second classmethod.__init__ on a wrapper is not modelled yet",
    r#"class A: pass
class B(A): pass
def g(): pass
cm = classmethod(staticmethod(g))
cm.__init__(super(B, B()))
print(hasattr(cm, "__name__"), hasattr(cm, "__qualname__"), hasattr(cm, "__annotations__"))
"#),
  -- A built-in function's names.
  ("staticmethodOfBuiltinFunction", .agree, r#"s = staticmethod(len)
print(s.__module__, s.__name__, s.__qualname__)
"#),
  -- `open`'s module is `_io`, which its TypeErrors name too. CPython's trace can't rule out code
  -- that a program with `open` runs at its teardown, so the test compares the whole output, and
  -- the outcome and globals, under this verdict.
  ("classmethodOfOpen",
    .gap "CPython's output is compared only up to its first 70 characters",
    r#"o = classmethod(open)
print(o.__module__, o.__name__, o.__qualname__)
try:
    open(**1)
except TypeError as e:
    print(e)
"#),
  -- A deletion of a name that CPython's copy put in the wrapper's `__dict__`, and the model's
  -- didn't: a function's `__doc__`, a built-in function's `__doc__`.
  ("staticmethodDeleteGaps",
    .gap "a deletion of the __doc__ of a classmethod or staticmethod is not modelled yet",
    r#"def f(): pass
sm = staticmethod(f)
del sm.__doc__
print("ok")
"#),
  ("classmethodDeleteGaps",
    .gap "a deletion of the __doc__ of a classmethod or staticmethod is not modelled yet",
    r#"cm = classmethod(len)
object.__delattr__(cm, "__doc__")
print("ok")
"#),
  -- A deletion of a name that the model copied.
  ("staticmethodDeleteCopied", .agree, r#"def f(): pass
sm = staticmethod(f)
del sm.__module__
print(sm.__name__)
"#),
  -- A name that a write put in the wrapper's `__dict__` before its first `__init__`.
  ("staticmethodWrittenThenInitGaps",
    .gap "a staticmethod.__init__ on a wrapper whose __dict__ holds __qualname__ is not modelled yet",
    r#"class C: pass
sm = staticmethod.__new__(staticmethod)
sm.__qualname__ = "x"
staticmethod.__init__(sm, C)
print(sm.__qualname__)
"#),
  -- The copy of an exception reads its `__dict__`, whose key's `__eq__` runs.
  ("staticmethodOfExceptionGaps",
    .gap "a namespace whose keys run user code is not modelled yet",
    r#"class S(str):
    __hash__ = str.__hash__
    def __eq__(self, o):
        print("eq", o)
        return str.__eq__(self, o)
e = ValueError()
e.y = 0
e.__dict__[S("__name__")] = 1
s = staticmethod(e)
print("made")
"#),
  -- The copy of a member descriptor reads its owner's `__qualname__` through the metaclass.
  ("staticmethodOfMemberGaps",
    .gap "the attribute member_descriptor.__name__ is not modelled yet",
    r#"class M(type): pass
class C(metaclass=M):
    __slots__ = ("x",)
d = C.x
def ga(cls, name):
    print("ga", name)
    return "Q"
M.__getattribute__ = ga
s = staticmethod(d)
print("made")
"#),
  -- A built-in heap type's `__annotations__` read writes its namespace, and `exit` has the names
  -- of its class.
  ("staticmethodOfHeapTypeGaps",
    .gap "a staticmethod of the built-in ExceptionGroup is not modelled yet",
    r#"eg = ExceptionGroup("x", [ValueError()])
print(hasattr(eg, "__annotations__"))
s = staticmethod(ExceptionGroup)
print(hasattr(eg, "__annotations__"))
"#),
  ("staticmethodOfExitGaps",
    .gap "a staticmethod of the built-in exit is not modelled yet",
    r#"s = staticmethod(exit)
try:
    print(s.__name__)
except AttributeError as e:
    print("AttributeError", e)
"#),
  -- CPython's `types.GenericAlias` is a static type, which raises AttributeError; the model's C
  -- type doesn't say whether CPython's is static.
  ("cTypeGaps", .gap "the __annotations__ of a class whose namespace has none is not modelled yet",
    r#"t = type(list[int])
print(t.__annotations__)
"#),
  -- The model's classes of `typing` follow no write of their namespace.
  ("modelClassGaps",
    .gap "the __annotations__ of a class whose namespace has none is not modelled yet",
    r#"import typing
print(typing.ForwardRef.__annotations__)
"#),
  ("classNoneEntryGaps",
    .gap "a class's __annotations__ entry that is not a dict is not modelled yet", r#"class C:
    x: int
C.__annotations__ = None
print(C.__annotations__)
"#)]

#eval withPythonVersions 12 12 fun pythonCmd => do
  unless ← SemDiff.pydynPath.pathExists do
    throw <| .userError s!"{SemDiff.pydynPath} is missing: build it with `lake build pydyn`"
  IO.FS.withTempDir fun tmp => do
    let mut failures : Array String := #[]
    for (name, want, src) in cases do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      let ours ← SemDiff.runOurs file
      match SemDiff.judge name ours (← SemDiff.cpythonTrace pythonCmd file) none with
      | .ok v => unless v == want do failures := failures.push s!"{name}: {repr v}"
      | .error e => failures := failures.push e
    IO.println s!"AnnotationsReadTest: {cases.length - failures.size}/{cases.length} as expected"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"AnnotationsReadTest: {failures.size} failure(s)"

end StrataPython.AnnotationsReadTest
