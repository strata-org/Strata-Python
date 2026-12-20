/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # String subclass results against CPython

A conversion can return a string subclass instance. These programs distinguish operations that
preserve that instance from operations that format it, join its text, or copy its text into an
instance of a requested class. The test compares traces with CPython 3.12. Programs in
`gaps` have gap verdicts: the `teardownGap` programs complete with CPython's outcome line
and globals, so only the comparison verdict is a gap. The other programs in `gaps` stop
with a gap.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.StrSubclassTest

open Strata.Dyn.Exec.Diff

/-- The programs, by name. -/
private meta def cases : List (String × String) := [
  ("dataclassFieldFormat", r#"from dataclasses import dataclass
class S(str):
    def __format__(self, spec):
        print('format called')
        return 'formatted'
class X:
    def __repr__(self):
        return S('raw')
@dataclass
class D:
    x: object
print(f'x={X()!r}')
print(repr(D(X())))
print(D([1]), D({'key': (2,)}))
"#),
  ("exceptionJoinedField", r#"class S(str): pass
class A:
    def __str__(self): return S('s')
e = ValueError(A())
print(type(f'{e}') is S, type(f'{e}|') is str, f'{e}|')
"#),
  ("exceptionStrResult", r#"class S(str):
    pass
s = S('str')
r = S('repr')
class A:
    def __str__(self):
        return s
    def __repr__(self):
        return r
a = A()
def f(n):
    if n:
        return f(n - 1)
    print(str(ValueError(a)) is s, str(Exception(a)) is s, str(KeyError(a)) is r)
f(205)
"#),
  ("exceptionFieldSpec", r#"class S(str): pass
class A:
    def __str__(self): return S('x')
e = ValueError(A())
print(f'[{e!s:>3}]', type(f'{e!s:>3}') is str, type(f'{e!s:.0}') is str)
print(type(f'{e!s:<1}') is S, type(f'{e!s:s}') is S, type(f'{e!s:>1.1}') is S)
print(type(f'{S(""):s}') is str, type(str.__format__(S('ab '), '3.2')) is str)
"#),
  ("keywordStrCallRunsInit", r#"class S(str):
    def __init__(self, *args, **kwargs):
        raise ValueError('init')
s = str.__new__(S, 'hi')
class A:
    def __str__(self):
        return s
e = ValueError(A())
def conv(v):
    return str(object=v)
for i in range(100):
    conv(1)
try:
    print(conv(e))
except ValueError as err:
    print('error:', err)
"#),
  ("builtinStrCallRunsInit", r#"class S(str):
    def __init__(self, *args):
        print('S.__init__', len(args))
s = str.__new__(S, 'hi')
class A:
    def __str__(self):
        return s
    p = property(str)
a = A()
for i in range(3):
    a.p
print(a.p is s, type.__call__(str, a) is s)
"#),
  ("strSubclassResult", r#"class S(str):
    def __str__(self):
        return self
class R:
    def __repr__(self):
        return S("r")
    def __str__(self):
        return S("s")
s = S("x")
print(type(str(s)).__name__, type(str(R())).__name__, type(repr(R())).__name__)
print(type(f"{R()}").__name__, type(f"{R()!r}").__name__, type("{}".format(R())).__name__)
e = Exception(s)
print(type(str(e)).__name__)
print(type(str(Exception(R()))).__name__)
print([R()], str([R()]), {R(): R()})
"#),
  ("namespaceInheritsDictIter", r#"class Keys(dict):
    def keys(self): raise AssertionError('keys called')
class Items(dict):
    def __getitem__(self, k): raise AssertionError('getitem called')
for ns in (dict, Keys, Items):
    R = type('R', (str,), ns(__module__='__main__'))
    print(str(KeyError(R('a'))))
"#),
  ("strNewOfSubclassResult", r#"class S(str):
    pass
s = S("hi")
class A:
    def __str__(self):
        return s
a = A()
for v in (a, ValueError(a)):
    x = str.__new__(S, v)
    print(x, type(x) is S, x is s, str.__new__(str, v) is s)
"#),
  ("subclassCallOfSubclassResult", r#"class S(str):
    pass
class S2(str):
    pass
class X:
    def __str__(self):
        return S('s')
class Y:
    def __repr__(self):
        return S('r')
def t(g):
    try:
        r = g()
        print(type(r).__name__, repr(r))
    except Exception as e:
        print(type(e).__name__, e)
t(lambda: S(X()))
t(lambda: str.__new__(S, X()))
t(lambda: S2(X()))
t(lambda: S(Y()))
t(lambda: S(S('a')))
t(lambda: str(X()))
"#)]

/-- The verdict of a program that ends with an uncaught exception whose argument is not a plain
value: CPython's trace marks a teardown, since `trace.py` doesn't tell whether `str` of the
exception runs the program's code, and `SemDiff.judge` gives this gap only when the run's outcome
line and globals are CPython's. -/
private meta def teardownGap : String := "CPython's output is compared only up to its first 0 characters"

/-- A dict subclass whose backing table holds only `__module__`. CPython copies the extra method
from `keys()` and `__getitem__` because the subclass replaces `dict.__iter__`. -/
private meta def namespaceWithMethod (key slot result : String) : String :=
  s!"class NS(dict):
    def __iter__(self): return iter(self.keys())
    def keys(self): return ('__module__', {key})
    def __getitem__(self, k):
        if k == '{slot}': return lambda self: '{result}'
        return '__main__'
"

/-- The class creation must gap before either the handler or the uncaught-exception runner can
render an exception using the wrong method. -/
private meta def namespaceGaps : List (String × String × String) :=
  let reprClass := "R = type('R', (str,), NS(__module__='__main__'))\n"
  let setups := [
    ("NamespaceRepr", namespaceWithMethod "'__repr__'" "__repr__" "R!" ++ reprClass, "KeyError(R('a'))"),
    ("NamespaceSubclassKey", "class K(str): pass\n" ++ namespaceWithMethod "K('__repr__')" "__repr__" "R!" ++
      reprClass, "KeyError(R('a'))"),
    ("NamespaceStr", namespaceWithMethod "'__str__'" "__str__" "E!" ++
      "E = type('E', (ValueError, KeyError), NS(__module__='__main__'))\n", "E('a')")]
  let msg := "type.__new__ with a namespace that overrides dict.__iter__ is not modelled yet"
  setups.flatMap fun (name, setup, exc) =>
    [("uncaught" ++ name, msg, setup ++ s!"raise {exc}\n"),
     ("caught" ++ name, msg, setup ++ s!"try: raise {exc}\nexcept KeyError as e: print(str(e))\n")]

/-- A repr result kept by `str.__format__` would format differently from its underlying text
when a dataclass interpolates it into an error message or a generated signature. -/
private meta def dataclassRepr (base body : String) : String :=
  s!"from dataclasses import dataclass
class S(str):
    def __format__(self, spec): return 'FMT!'
class X({base}):
    def __repr__(self): return str.__format__(S('RAW!'), 's')
{body}"

/-- The annotation and default must interpolate the formatter's text, not the raw repr text. -/
private meta def signatures : List (String × String × String) := [
  ("signatureAnnotationRepr", "D(x: FMT!)\n", dataclassRepr "object" r#"@dataclass
class D:
    x: X()
print(D.__doc__)
"#),
  ("signatureDefaultRepr", "D(x: int = FMT!)\n", dataclassRepr "object" r#"@dataclass
class D:
    x: int = X()
print(D.__doc__)
"#)]

/-- The metaclass intercepts attribute reads, so the annotation's class lookup is refused before
its qualified name is read. -/
private meta def annotationClassQualname : String × String × String :=
  ("annotationClassQualname", "a dataclass annotation with a non-default __class__ lookup is not modelled yet", r#"from dataclasses import dataclass
class S(str): pass
class M(type):
    def __getattribute__(self, n):
        if n == '__module__': return 'builtins'
        if n == '__qualname__': return str.__format__(S('Q'), 's')
        return 'OTHER'
class A(metaclass=M): pass
@dataclass
class D:
    x: A
print(D.__doc__)
"#)

/-- The programs with gap verdicts, by name and message. -/
private meta def gaps : List (String × String × String) := [
  ("functionNameFromException", "a function __name__ that is an instance of a subclass of str is not modelled yet", r#"class S(str): pass
class A:
    def __str__(self): return S('an_error')
def f(): pass
f.__name__ = str(ValueError(A()))
print(f.__name__)
"#),
  ("namedTupleQualname", "a class __qualname__ that is an instance of a subclass of str is not modelled yet", r#"from typing import NamedTuple
class S(str): pass
class P(NamedTuple):
    __qualname__ = f"{S('Q'):s}"
    x: int
print(P.__qualname__)
"#),
  ("frozenFieldName", "a dataclass format field whose repr is a str subclass is not modelled yet",
   dataclassRepr "str" r#"@dataclass(frozen=True)
class D: pass
try: D.__setattr__(D(), X('x'), 1)
except AttributeError as e: print(str(e))
"#),
  annotationClassQualname,
  ("uncaughtSubclassText", teardownGap, r#"class S(str): pass
class A:
    def __str__(self): return S('tag')
raise Exception(str(ValueError(A())))
"#),
  ("uncaughtSubclassArgs", teardownGap, r#"class S(str): pass
class A:
    def __str__(self): return S('tag')
raise KeyError(str(ValueError(A())), S('x'))
"#),
  ("uncaughtKeyErrorSubclassRepr", teardownGap, r#"class S(str): pass
raise KeyError(S('k'))
"#),
  ("uncaughtKeyErrorSubclassOwnRepr", "a class namespace with a key that is not exactly a str is not modelled yet", r#"class T(str): pass
S = type('S', (str,), {T('__repr__'): lambda self: 'R!', '__module__': '__main__'})
raise KeyError(S('a'))
"#),
  -- A warm call site of `str(x)` skips `S.__init__` in CPython 3.12 (`CALL_NO_KW_STR_1`), so it
  -- prints `hi`; a cold one runs it, which prints `error: init`.
  ("warmStrSkipsInit", "whether str(x) runs __init__ on a result that is an instance of a \
    subclass of str depends on CPython's call specialisation", r#"class S(str):
    def __init__(self, arg): raise ValueError('init')
s = str.__new__(S, 'hi')
class A:
    def __str__(self): return s
e = ValueError(A())
def conv(v): return str(v)
for i in range(100): conv(1)
try: print(conv(e))
except ValueError as err: print('error:', err)
"#),
  ("uncaughtCustomSubclassText", "the str() of an uncaught Exception", r#"class S(str):
    def __str__(self): return 'custom'
raise Exception(S('tag'))
"#)]

#eval withPythonVersions 12 12 fun pythonCmd => do
  unless ← SemDiff.pydynPath.pathExists do
    throw <| .userError s!"{SemDiff.pydynPath} is missing: build it with `lake build pydyn`"
  let progs := cases.map (fun (name, src) => (name, Verdict.agree, none, src)) ++
    signatures.map (fun (name, text, src) => (name, .agree, some text, src)) ++
    (gaps ++ namespaceGaps).map fun (name, msg, src) => (name, .gap msg, none, src)
  IO.FS.withTempDir fun tmp => do
    let mut failures : Array String := #[]
    for (name, want, stdout, src) in progs do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      let ours ← SemDiff.runOurs file
      let theirs ← SemDiff.cpythonTrace pythonCmd file
      if let some text := stdout then
        unless (SemDiff.splitOutput theirs).any (fun (out, rest) =>
            out == text && rest.startsWith "--- outcome\nok\n") do
          failures := failures.push s!"{name}: CPython did not print {repr text} and finish normally"
          continue
      match SemDiff.judge name ours theirs none with
      | .ok v => unless v == want do failures := failures.push s!"{name}: {repr v}"
      | .error e => failures := failures.push e
    IO.println s!"StrSubclassTest: {progs.length - failures.size}/{progs.length} as expected"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"StrSubclassTest: {failures.size} failure(s)"

end StrataPython.StrSubclassTest
