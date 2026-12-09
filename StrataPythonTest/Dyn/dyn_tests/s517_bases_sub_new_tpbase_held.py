# K's first __new__ is a built-in type's before and after the write, but its tp_base C gets a
# Python-level __new__ from its new base, and CPython keeps K's old tp_new. Dyn stops with a gap at
# the write.
class O: pass
class N:
    def __new__(cls, *a):
        print("N.__new__", cls.__name__, a)
        return object.__new__(cls)
class W:
    __new__ = object.__new__
class C(O):
    __slots__ = ("a",)
class K(W, C): pass
print([c.__name__ for c in K.__mro__])
C.__bases__ = (N,)
print([c.__name__ for c in K.__mro__])
try:
    print("C(1):", type(C(1)).__name__)
except TypeError as e:
    print("C(1) TypeError:", e)
try:
    print("K(1):", type(K(1)).__name__)
except TypeError as e:
    print("K(1) TypeError:", e)
