# C.__bases__ = (B,) swaps A for B, which has the same slots, in the MRO of C, which has slots of
# its own and a subclass K(C, A). CPython accepts the write and keeps C as K's tp_base, although
# best_base of K's bases now raises. Dyn stops with a gap at the write, because the classes with
# slots of their own in C's MRO change.
class A:
    __slots__ = ('x',)
class B:
    __slots__ = ('x',)
class C(A):
    __slots__ = ('y',)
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
k = K()
k.x = 1
k.y = 2
print(k.x, k.y, isinstance(k, A), isinstance(k, B))
