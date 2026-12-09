# A subclass K of C whose first __new__ is object's gets B's Python-level __new__ after
# C.__bases__ = (B,), and K() calls it.
class A: pass
class B:
    def __new__(cls, *args):
        print("B.__new__", cls.__name__)
        return object.__new__(cls)
class C(A): pass
class K(C): pass
print(type(K()).__name__)
C.__bases__ = (B,)
k = K()
print(type(k).__name__, isinstance(k, B))
