# A nested write to a new base, inside the written class's own mro(), that changes the new base's
# __new__, stops with a gap.
class S:
    __slots__ = ('a',)
class P:
    __slots__ = ()
    def __new__(cls, *args):
        return super().__new__(cls)
class D:
    __slots__ = ()
    __new__ = object.__new__
class B(S): pass
class NB(S): pass
class M(type):
    armed = False
    def mro(cls):
        if cls.__name__ == 'C' and M.armed:
            M.armed = False
            NB.__bases__ = (S, P)
            print("nested write done:", [k.__name__ for k in NB.__mro__])
        return super().mro()
class C(D, B, metaclass=M):
    def __init__(self, x):
        self.x = x
print([k.__name__ for k in C.__mro__])
print("before:", C(1).x)
M.armed = True
C.__bases__ = (D, NB)
print([k.__name__ for k in C.__mro__])
try:
    print("after:", C(1).x)
except TypeError as e:
    print("after: TypeError:", e)
class C2(D, NB):
    def __init__(self, x):
        self.x = x
try:
    print("fresh class over the same bases:", C2(1).x)
except TypeError as e:
    print("fresh class over the same bases: TypeError:", e)
