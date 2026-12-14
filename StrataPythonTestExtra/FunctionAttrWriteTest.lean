/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Writes of a function's `__name__` and `__annotations__`

CPython's `func_set_name` keeps any `str`, an instance of a subclass of `str` included.
`func_set_annotations` keeps any `dict`, an instance of a subclass of `dict` included, and `None` or
a deletion clears the annotations, which `AnnotationsReadTest` tests. Any other value raises
`TypeError`, and so does a deletion of `__name__`. The model holds a function's name as a Lean
`String`, so an instance of a `str` subclass as `__name__` stops the run with a gap. An instance of
a `dict` subclass as `__annotations__` is kept, and reading it back gives that object. The test
compares traces with CPython 3.12.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.FunctionAttrWriteTest

open Strata.Dyn.Exec.Diff

/-- The gap of a `str` subclass's instance as a function's `__name__`. -/
private meta def nameGap : Verdict :=
  .gap "a function __name__ that is an instance of a subclass of str is not modelled yet"

/-- The programs, by name, with their verdicts. -/
private meta def cases : List (String × Verdict × String) := [
  ("nameStr", .agree, r#"def f(): pass
f.__name__ = "g"
print(f.__name__, type(f.__name__).__name__)
"#),
  ("nameStrSubclass", nameGap, r#"class S(str): pass
def f(): pass
print("before")
f.__name__ = S("g")
print(f.__name__, type(f.__name__).__name__)
"#),
  ("nameStrSubclassSetattr", nameGap, r#"class S(str): pass
def f(): pass
setattr(f, "__name__", S("g"))
print(f.__name__)
"#),
  ("nameNotStr", .agree, r#"def f(): pass
try:
    f.__name__ = 3
except TypeError as e:
    print("TypeError", e)
try:
    del f.__name__
except TypeError as e:
    print("TypeError", e)
print(f.__name__)
"#),
  -- The setter calls none of the subclass's methods; reading it back gives the same object.
  ("annotationsDictSubclass", .agree, r#"class D(dict):
    def __len__(self):
        print("len")
        return 0
def f(): pass
d = D()
d["x"] = 1
f.__annotations__ = d
a = f.__annotations__
print(type(a).__name__, a is d, dict.__len__(a))
"#),
  -- A dict subclass with a user class before `dict` in its MRO is a dict too.
  ("annotationsDictMixin", .agree, r#"class M: pass
class D(M, dict): pass
def f(): pass
d = D()
f.__annotations__ = d
print(type(f.__annotations__).__name__, f.__annotations__ is d)
"#),
  -- The built-in `setattr` reaches the same setter.
  ("annotationsDictSubclassSetattr", .agree, r#"class D(dict): pass
def f(): pass
d = D()
setattr(f, "__annotations__", d)
print(type(f.__annotations__).__name__, f.__annotations__ is d)
"#),
  -- The check uses the real class, as `PyDict_Check` does, not `__class__`.
  ("annotationsClassProperty", .agree, r#"class L(list):
    @property
    def __class__(self):
        return dict
def f(): pass
f.__annotations__ = {"x": 1}
try:
    f.__annotations__ = L()
except TypeError as e:
    print("TypeError", e)
print(f.__annotations__)
"#),
  ("annotationsNotDict", .agree, r#"def f(): pass
f.__annotations__ = {"x": 1}
try:
    f.__annotations__ = [("x", 1)]
except TypeError as e:
    print("TypeError", e)
print(f.__annotations__)
"#)]

#eval withPythonVersions 12 12 fun pythonCmd =>
  SemDiff.checkCases "FunctionAttrWriteTest" pythonCmd cases

end StrataPython.FunctionAttrWriteTest
