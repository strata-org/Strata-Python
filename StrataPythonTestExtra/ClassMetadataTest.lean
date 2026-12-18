/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Subclasses in class metadata

Both forms of the class constructor make the checks that CPython makes before it creates a class
whose `__bases__` is a nonempty instance of a subclass of `tuple`, then stop with a gap where
CPython has made the class, before a callback could see it. The mutable-default error in a
dataclass formats the default's class. Compare the results, or the trace before each gap, against
CPython 3.12.

Needs the compiled `pydyn` and CPython 3.12.
-/

namespace StrataPython.ClassMetadataTest

open Strata.Dyn.Exec.Diff

/-- The gap of bases that are a nonempty instance of a subclass of `tuple`. -/
private meta def basesGap : Verdict :=
  .gap "type() with bases that are an instance of a subclass of tuple is not modelled yet"

/-- The case `name` through both entry points to class construction, for which `CONSTRUCT(`
stands in `body`. -/
private meta def typeForms (name : String) (want : Verdict) (body : String) :
    List (String × Verdict × String) :=
  [(name ++ "Call", want, body.replace "CONSTRUCT(" "type("),
   (name ++ "New", want, body.replace "CONSTRUCT(" "type.__new__(type, ")]

/-- The format callback can rename a shared Field by processing a second class. -/
private meta def mutableDefault (reenter : Bool) : String :=
  (r#"from dataclasses import dataclass, field
class M(type):
    def __format__(cls, spec):
        assert spec == ''
        if REENTER and f.name == 'x':
            try: dataclass(Other)
            except ValueError: pass
        return 'FMT!'
    def __str__(cls): return 'STR!'
class Mut(metaclass=M): __hash__ = None
f = field(default=Mut())
class Other: y: object = f
try:
    @dataclass
    class C: x: object = f
except ValueError as e: print(str(e))
"#).replace "REENTER" (if reenter then "True" else "False")

private meta def cases : List (String × Verdict × String) :=
  typeForms "tupleBases" basesGap r#"class T(tuple): pass
bases = T((int,))
A = CONSTRUCT('A', bases, {'__module__': '__main__'})
print(A(4), A.__bases__ is bases)
"# ++
  -- The model's checks of the arguments and of the name raise as in CPython. CPython checks for a
  -- null character after it has made the class, but that check runs no code that could see it.
  typeForms "tupleBadNamespace" .agree r#"class T(tuple): pass
try:
    CONSTRUCT('C', T((object,)), None)
except TypeError as e:
    print(str(e))
print('finished')
"# ++
  typeForms "tupleBadNameValue" .agree r#"class T(tuple): pass
try:
    CONSTRUCT('bad\x00', T((object,)), {'__module__': '__main__'})
except ValueError as e:
    print(str(e))
print('finished')
"# ++
  -- CPython quotes a slot name that conflicts with a class variable as `repr()` does, with
  -- exact bases too.
  typeForms "slotConflictRepr" .agree r#"class T(tuple): pass
for bases in (T((object,)), (object,)):
    try:
        CONSTRUCT("A'B", bases, {'__module__': '__main__', '__slots__': ('__x',), "_A'B__x": 1})
    except ValueError as e:
        print(str(e))
print('finished')
"# ++
  -- CPython has made the class when it formats the error of a bad `__classcell__`, which runs the
  -- metaclass's `__repr__`, so the gap comes before that callback.
  typeForms "tupleBadClasscell" basesGap r#"class T(tuple): pass
class M(type):
    def __repr__(cls):
        print('repr runs')
        return 'M!'
class Cell(metaclass=M): pass
try:
    CONSTRUCT('C', T((object,)), {'__module__': '__main__', '__classcell__': Cell()})
except TypeError as e:
    print(str(e))
print('finished')
"# ++
  -- An MRO error, such as a duplicate base, comes after CPython has made the class: the gap.
  typeForms "tupleDuplicateBase" basesGap r#"class T(tuple): pass
class B: pass
try:
    CONSTRUCT('C', T((B, B)), {'__module__': '__main__'})
except TypeError as e:
    print(str(e))
print('finished')
"# ++
  -- CPython replaces empty bases by `(object,)`, an exact tuple.
  typeForms "tupleEmptyBases" .agree r#"class T(tuple): pass
A = CONSTRUCT('A', T(), {'__module__': '__main__'})
print(type(A.__bases__).__name__, A.__bases__)
"# ++
  [("mutableDefault", .agree, mutableDefault false),
   ("mutableDefaultRenamed", .agree, mutableDefault true)]

#eval withPythonVersions 12 12 fun pythonCmd =>
  SemDiff.checkCases "ClassMetadataTest" pythonCmd cases

end StrataPython.ClassMetadataTest
