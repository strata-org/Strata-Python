# After the undone write of s720, a write to the __bases__ of U, K's old base. CPython's walk
# recomputes U, K and K's subclasses and clears their cache entries, so the lookups agree.
class T:
    pass
class U(T):
    pass
class V:
    pass
class W:
    bar = 5
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K):
    pass
class D2(K):
    pass
print(hasattr(D2, "bar"), hasattr(K, "bar"))
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(hasattr(D2, "bar"), hasattr(K, "bar"))
U.__bases__ = (W,)
print(D2.bar, D1.bar, K.bar, U.bar)
W.bar = 6
print(D2.bar, D1.bar, K.bar, U.bar)
