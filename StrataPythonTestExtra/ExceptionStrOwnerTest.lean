/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # The text of an uncaught exception of a class with two built-in bases

CPython takes `str(e)` from the first class of the MRO whose namespace holds `__str__`:
`class E(ValueError, KeyError)` gets `KeyError.__str__`, which gives the `repr` of a single
argument, since `ValueError` defines none. These programs end with such an exception, beside one
with `ValueError` alone and one with `KeyError` first. A program class's `__str__` found first on
the MRO, even after a built-in class, stops the run with a gap, and so does an argument that is an
instance of a subclass of `str` whose `__repr__` is the program's, which `KeyError.__str__` would
call. A class whose namespace has a key that is an instance of a subclass of `str` stops with a gap
when it is made. The test compares traces with CPython 3.12.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.ExceptionStrOwnerTest

open Strata.Dyn.Exec.Diff

/-- The programs, by name, with their verdicts. -/
private meta def cases : List (String × Verdict × String) := [
  ("twoBasesStrArg", .agree, r#"class E(ValueError, KeyError): pass
raise E('a')
"#),
  ("twoBasesIntArg", .agree, r#"class E(ValueError, KeyError): pass
raise E(1)
"#),
  ("valueErrorStrArg", .agree, r#"class E(ValueError): pass
raise E('a')
"#),
  ("keyErrorFirstStrArg", .agree, r#"class E(KeyError, ValueError): pass
raise E('a')
"#),
  -- `A.__str__`, the program's, comes before any built-in `__str__` on the MRO.
  ("programStrAfterBuiltin", .gap "the str() of an uncaught E", r#"class A(Exception):
    def __str__(self): return 'A!'
class E(ValueError, A): pass
raise E('a')
"#),
  -- CPython finds `__str__` under a key that is an instance of a subclass of `str`, which equals
  -- the name; the model stops when such a class is made.
  ("subclassKeyByType", .gap "a class namespace with a key that is not exactly a str is not modelled yet", r#"class S(str): pass
E = type('E', (ValueError, KeyError),
         {S('__str__'): lambda self: 'user str', '__module__': '__main__'})
raise E('a')
"#),
  ("subclassKeyByMetaclass", .gap "a class namespace with a key that is not exactly a str is not modelled yet", r#"class S(str): pass
class M(type):
    def __new__(mcs, name, bases, ns):
        ns[S('__str__')] = lambda self: 'user str'
        return super().__new__(mcs, name, bases, ns)
class E(ValueError, KeyError, metaclass=M): pass
raise E('a')
"#),
  ("twoBasesSubclassArg", .gap "the str() of an uncaught E", r#"class S(str):
    def __repr__(self): return 'R!'
class E(ValueError, KeyError): pass
raise E(S('a'))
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
    IO.println s!"ExceptionStrOwnerTest: {cases.length - failures.size}/{cases.length} as expected"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"ExceptionStrOwnerTest: {failures.size} failure(s)"

end StrataPython.ExceptionStrOwnerTest
