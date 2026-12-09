# CPython's update_all_slots doesn't reach X through S, which defines __new__ itself, so X keeps its
# old tp_new although its new MRO gives S.__new__ first. Dyn stops with a gap at the write.
class A:
    __new__ = object.__new__
class Q:
    __new__ = object.__new__
class Z(Q): pass
class C(A): pass
class S(C):
    def __new__(cls, *a):
        print("S.__new__ runs")
        return object.__new__(cls)
class X(Z, S):
    def __init__(self, x): self.x = x
print("X before:", [k.__name__ for k in X.__mro__]); print("X(1).x =", X(1).x)
C.__bases__ = (Q,)
print("X after:", [k.__name__ for k in X.__mro__]); print("X(1).x =", X(1).x)
class Fresh(Z, S):           # a class with X's bases and MRO, made after the write
    def __init__(self, x): self.x = x
print("Fresh:", [k.__name__ for k in Fresh.__mro__]); print("Fresh(1).x =", Fresh(1).x)
