# The same write with a C that has no slots of its own: CPython's solid base of C, which follows
# C's tp_base, goes from A to B, so a new class over (C, A) now raises. Dyn stops with a gap at the
# write, because the classes with slots of their own in C's MRO change.
class A:
    __slots__ = ('x',)
class B:
    __slots__ = ('x',)
class C(A):
    __slots__ = ()
class K(C, A):
    pass
print([k.__name__ for k in K.__mro__])
C.__bases__ = (B,)
print([k.__name__ for k in K.__mro__])
try:
    class Z(C, A): pass
    print("Z made")
except TypeError as e:
    print("TypeError:", e)
print(isinstance(K(), A), isinstance(K(), B))
