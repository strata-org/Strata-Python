/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Writes and deletions of a class's `__weakref__`

CPython's `type.__new__` puts a `__weakref__` entry in a class's namespace when the class's
instances get weak references that its best base doesn't give them, unless the class body already
set `__weakref__`. A write of the class's `__weakref__` replaces that entry where it is, and a
deletion removes it. The model's namespace doesn't hold that entry, so a write or a deletion stops
the run with a gap on every class whose namespace may hold it (`ClassData.weakrefEntry`, decided
when the class is made) and whose namespace in the model holds no `__weakref__`. The model counts as
such a class every class whose instances have a dict, except three kinds: a class whose body set
`__weakref__`, a class with `__slots__` and only one base, and a subclass of `type`. This includes a
subclass of a class that already gives weak references, where CPython adds no entry. On any other
class, a write and a deletion run as in CPython, and so does a read when no class of its MRO is
counted. The place of the entry matters: after `C.__weakref__ = dataclasses.field()`, `@dataclass`
finds that field before the fields that were added to `C` after it was made. The test compares
traces with CPython 3.12.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.ClassWeakrefWriteTest

open Strata.Dyn.Exec.Diff

/-- The gap of a write or a deletion of a class's `__weakref__`. -/
private meta def weakrefGap : Verdict :=
  .gap "the __weakref__ that a user class's namespace holds is not modelled yet"

/-- The gap of a deletion of `__weakref__` in a metaclass's own `mro()`, before CPython adds its
entry. -/
private meta def mroGap : Verdict :=
  .gap "a write or deletion of __weakref__ on a class whose MRO is not finished is not modelled yet"

/-- The programs, by name, with their verdicts. -/
private meta def cases : List (String × Verdict × String) := [
  ("plainDelete", weakrefGap, r#"class C: pass
print("before")
del C.__weakref__
print("deleted")
"#),
  ("basesSlotsDelete", weakrefGap, r#"class W: pass
class C(Exception, W):
    __slots__ = ("y",)
print("before")
del C.__weakref__
print("deleted")
"#),
  ("subclassWrite", weakrefGap, r#"class B: pass
class D(B): pass
print("before")
D.__weakref__ = 1
print(D.__weakref__)
"#),
  ("slotsOneBase", .agree, r#"class S:
    __slots__ = ("a",)
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
print("deleted")
print(hasattr(S, "__weakref__"))
try:
    del S.__weakref__
except AttributeError as e:
    print("AttributeError", e)
"#),
  ("ownEntry", .agree, r#"class B:
    __weakref__ = 1
B.__weakref__ = 2
print(B.__weakref__)
del B.__weakref__
print("deleted")
"#),
  ("fieldOrderWrite", weakrefGap, r#"import dataclasses
class C: pass
C.z = dataclasses.field()
print("before")
C.__weakref__ = dataclasses.field()
try:
    dataclasses.dataclass(C)
except TypeError as e:
    print("TypeError", e)
"#),
  ("dictSlot", .agree, r#"class S:
    __slots__ = ("x", "__dict__")
s = S()
s.__dict__["__weakref__"] = 5
print(s.__weakref__)
print(hasattr(S, "__weakref__"))
try:
    del S.__weakref__
except AttributeError as e:
    print("AttributeError", e)
S.__weakref__ = 7
print(S.__weakref__, s.__weakref__)
"#),
  ("noDictTwoBases", .agree, r#"class A:
    __slots__ = ()
class B:
    __slots__ = ()
class S(A, B):
    __slots__ = ("x",)
print(hasattr(S, "__weakref__"), hasattr(S(), "__weakref__"))
try:
    S.__dict__["__weakref__"]
except KeyError as e:
    print("KeyError", e)
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
try:
    del S.__weakref__
except AttributeError as e:
    print("AttributeError", e)
"#),
  ("setBase", .agree, r#"class A:
    __slots__ = ()
class W(set):
    __slots__ = ()
class S(A, W):
    __slots__ = ("x",)
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
print(hasattr(S, "__weakref__"), hasattr(S(), "__weakref__"))
"#),
  ("metaclass", .agree, r#"class M(type): pass
M.__weakref__ = 1
print(M.__weakref__)
del M.__weakref__
print(hasattr(M, "__weakref__"))
"#),
  ("dictOnlySlots", .agree, r#"class S:
    __slots__ = ("__dict__",)
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
print(hasattr(S, "__weakref__"))
"#),
  ("ownEntryDeleted", .agree, r#"class C:
    __weakref__ = 1
del C.__weakref__
C.__weakref__ = 2
print(C.__weakref__)
del C.__weakref__
print(hasattr(C, "__weakref__"), hasattr(C(), "__weakref__"))
"#),
  ("ownEntryFieldOrder", .agree, r#"import dataclasses
class C:
    __weakref__ = 1
del C.__weakref__
C.z = dataclasses.field()
C.__weakref__ = dataclasses.field()
try:
    dataclasses.dataclass(C)
except TypeError as e:
    print("TypeError", e)
"#),
  ("emptySlotsDictBase", .agree, r#"class B: pass
class S(B):
    __slots__ = ()
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
print("deleted")
try:
    del S.__weakref__
except AttributeError as e:
    print("AttributeError", e)
"#),
  ("emptySlotsDictBaseRead", weakrefGap, r#"class B: pass
class S(B):
    __slots__ = ()
S.__weakref__ = 1
print(S.__weakref__)
del S.__weakref__
print(type(S.__weakref__).__name__)
"#),
  ("mroDeletesOwnEntry", mroGap, r#"class M(type):
    def mro(cls):
        if cls.__name__ == "C":
            print("mro")
            del cls.__weakref__
        return type.mro(cls)
class C(metaclass=M):
    __weakref__ = 5
print(C.__weakref__)
"#)]

#eval withPythonVersions 12 12 fun pythonCmd =>
  SemDiff.checkCases "ClassWeakrefWriteTest" pythonCmd cases

end StrataPython.ClassWeakrefWriteTest
