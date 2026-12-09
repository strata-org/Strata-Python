# After the undone write of s720, a write to the __bases__ of T, above U, whose walk reaches U, K
# and K's subclasses. The lookups after it agree.
class B:
    pass
class T(B):
    pass
class U(T):
    pass
class V(B):
    pass
class W(B):
    bar = 5
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            print("in D1's mro()", hasattr(D2, "bar"))
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K):
    pass
class D2(K):
    pass
print(hasattr(D2, "bar"))
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(hasattr(D2, "bar"), hasattr(K, "bar"))
T.__bases__ = (W,)
print(D2.bar, D1.bar, K.bar, U.bar)
