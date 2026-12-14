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
`__dict__`. These programs read both, also through `hasattr`, `getattr` and `staticmethod`,
beside the cases that stop with a gap: a C type and a model's class of `typing`, whose namespaces
the model doesn't hold as CPython's dict, and a class whose entry is `None`. The test compares
traces with CPython 3.12.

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
