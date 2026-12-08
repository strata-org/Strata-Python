# A write to the __bases__ of a class with a subclass stops with a gap.
class A: pass
class B: pass
class C(A): pass
class D(C): pass
print("before")
C.__bases__ = (B,)
print([k.__name__ for k in D.__mro__])
