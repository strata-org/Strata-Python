# A write over a longer chain of bases than the model follows stops with a gap.
class A: pass
K = A
for i in range(1100):
    K = type("K", (K,), {"__module__": "m"})
class B: pass
class C(K): pass
print("before")
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
