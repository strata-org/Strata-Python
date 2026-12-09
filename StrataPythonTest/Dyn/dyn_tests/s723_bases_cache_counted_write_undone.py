# After an undone write to K's __bases__, a write to the __bases__ of U, K's old base, is undone
# too; the lookups after both, and after a third write that succeeds, agree.
class B:
    pass
class U(B):
    pass
class V(B):
    pass
class W(B):
    foo = 7
armed = 0
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            print("in D1's mro()", armed, hasattr(D2, "foo"))
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K):
    pass
class D2(K):
    pass
armed = 1
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = 2
try:
    U.__bases__ = (W,)
except ValueError as e:
    print("ValueError", e)
armed = 0
print(hasattr(D2, "foo"), hasattr(K, "foo"), hasattr(U, "foo"))
U.__bases__ = (W,)
print(hasattr(D2, "foo"), hasattr(K, "foo"), hasattr(U, "foo"))
