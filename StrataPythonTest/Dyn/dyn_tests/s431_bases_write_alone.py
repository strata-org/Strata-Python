# A write to the __bases__ of a class without subclasses: its MRO, its instances' lookups, and the
# links to its old and new bases.
class A0: pass
class A(A0):
    def f(self):
        return "A"
class B:
    def f(self):
        return "B"
    def g(self):
        return "B.g"
class C(A): pass
c = C()
print(c.f(), isinstance(c, A), issubclass(C, B))
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])
print(c.f(), c.g(), isinstance(c, A), isinstance(c, B), issubclass(C, A), issubclass(C, B))
try:
    print(c.h())
except AttributeError as e:
    print("AttributeError", e)

# A has no subclass any more, so a write to A's __bases__ leaves C's MRO unchanged.
class Z:
    def f(self):
        return "Z"
A.__bases__ = (Z,)
print([k.__name__ for k in A.__mro__], [k.__name__ for k in C.__mro__], c.f())

# Two bases, then back to one.
class D(A): pass
D.__bases__ = (B, Z)
print([k.__name__ for k in D.__mro__], D().f())
D.__bases__ = (A,)
print([k.__name__ for k in D.__mro__], D().f())
