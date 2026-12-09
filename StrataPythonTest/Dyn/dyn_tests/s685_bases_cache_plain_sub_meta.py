# A write to K's __bases__ raises in the mro() of E, below D1, after it has recomputed the MROs of K
# and D1. K's metaclass has its own mro(), and D1's has type's. CPython's recomputation of D1's
# MRO clears the method-cache tags of D1 and of E, so the write of K.foo after the undo reaches E,
# as the model has it.
class U:
    pass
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
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    foo = 1
class D1(K, metaclass=MD):
    pass
class E(D1, metaclass=ME):
    pass
print(E.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
K.foo = 3
print(E.foo)
