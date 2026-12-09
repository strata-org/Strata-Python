# K's metaclass has its own mro(), D1's has type's, and E's (below D1) looks E up and raises. The
# lookup gives E, D1 and K tags through K's new bases, and U, K's old base, keeps none, so CPython's
# write of U.foo after the undo doesn't reach them. The model stops with a gap at that write. The
# program reads E.foo, D1.foo and K.foo right before and right after that write, on one line, so
# that no other lookup can replace those entries in CPython's method cache, and CPython gives the
# old value both times.
class U:
    foo = 1
class V:
    pass
armed = False
class MK(type):
    def mro(cls):
        return type.mro(cls)
class MD(MK):
    mro = type.mro
class ME(MD):
    def mro(cls):
        if armed:
            getattr(cls, "zzz", None)
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K, metaclass=MD):
    pass
class E(D1, metaclass=ME):
    pass
print(E.foo)
U.zzz = 0
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(E.foo, D1.foo, K.foo)
a = (E.foo, D1.foo, K.foo); U.foo = 3; b = (E.foo, D1.foo, K.foo)
print(a, b)
