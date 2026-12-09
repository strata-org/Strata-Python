# A write to C.__bases__ gives C and its subclass D their new MROs, and an instance of D finds f
# along D's new MRO.
class A:
    def f(self): return "A"
class B:
    def f(self): return "B"
class C(A): pass
class D(C): pass
d = D()
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in D.__mro__])
print(d.f(), isinstance(d, A), isinstance(d, B), issubclass(D, A), issubclass(D, B))
