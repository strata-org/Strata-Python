# A metaclass's own mro() that returns a C type, such as the type of int | str, during a write to
# __bases__: CPython's check of the result raises TypeError, and the class keeps its old bases.
from typing import NamedTuple
class P(NamedTuple):
    a: int
for x in (type(list[int]), type(int | str), type(P.__dict__["a"])):
    class M(type):
        def mro(cls, x=x):
            if getattr(cls, "flip", False):
                return [cls, x, object]
            return type.mro(cls)
    class A: pass
    class B: pass
    class C(A, metaclass=M): pass
    C.flip = True
    try:
        C.__bases__ = (B,)
        print(x.__name__, "accepted")
    except TypeError as e:
        print(x.__name__, "TypeError", e)
    print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])

# The same for a class whose instances have slots.
class M2(type):
    def mro(cls):
        if getattr(cls, "flip", False):
            return [cls, type(int | str), object]
        return type.mro(cls)
class S:
    __slots__ = ("a",)
class D(S, metaclass=M2):
    __slots__ = ()
class S2(S):
    __slots__ = ()
D.flip = True
try:
    D.__bases__ = (S2,)
except TypeError as e:
    print("D TypeError", e)
print([k.__name__ for k in D.__mro__], [k.__name__ for k in D.__bases__])
