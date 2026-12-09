# The same write on a C without subclasses: CPython's solid base of C goes from A to B, so a new
# class over (C, A) raises. Dyn stops with a gap at the write, because the classes with slots of
# their own in C's MRO change.
class A:
    __slots__ = ('x',)
class B:
    __slots__ = ('x',)
class C(A):
    __slots__ = ()
C.__bases__ = (B,)
try:
    class Z(C, A): pass
    print("Z made")
except TypeError as e:
    print("TypeError:", e)
