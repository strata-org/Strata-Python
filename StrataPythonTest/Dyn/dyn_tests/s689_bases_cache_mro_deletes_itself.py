# K's metaclass's mro() deletes itself during the write, so after the call the metaclass finds
# type's mro: CPython doesn't clear K's tag alone, and the model counts nothing for K. Then D1's
# mro() raises. CPython and the model agree.
class U:
    pass
class V:
    pass
armed = False
class MK(type):
    def mro(cls):
        if armed:
            del MK.mro
        return type.mro(cls)
class MD(MK):
    def mro(cls):
        if armed:
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    foo = 1
class D1(K, metaclass=MD):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
K.foo = 3
print(D2.foo)
