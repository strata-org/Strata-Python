# A tuple subclass instance as the new __bases__ stops with a gap.
class T(tuple): pass
class A: pass
class B: pass
class C(A): pass
print("before")
C.__bases__ = T((B,))
print([k.__name__ for k in C.__mro__])
