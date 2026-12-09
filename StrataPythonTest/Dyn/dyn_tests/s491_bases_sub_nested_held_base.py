# Inside the mro() of K1, a subclass of C, during C.__bases__ = (B,), a nested write Z.__bases__ =
# (Q,) recomputes K(C, Z) from C's new MRO, then K1's mro() raises, so C gets its old bases back
# while K keeps B in its MRO. Dyn stops with a gap at the nested write's visit of K, whose base C
# the outer write holds.
class A: pass
class B: pass
class P: pass
class Q: pass
class C(A): pass
class Z(P): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "K1":
            armed[0] = False
            Z.__bases__ = (Q,)
            print("inside K1's mro: K.__mro__ =", [k.__name__ for k in K.__mro__])
            raise ValueError("K1's mro raises")
        return type.mro(cls)
class K1(C, metaclass=M): pass
class K(C, Z): pass
armed[0] = True
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("ValueError:", e)
print("C.__bases__:", [k.__name__ for k in C.__bases__], "C.__mro__:", [k.__name__ for k in C.__mro__])
print("K.__mro__:", [k.__name__ for k in K.__mro__])
print("issubclass(K, B):", issubclass(K, B), " issubclass(K, A):", issubclass(K, A))
# A later special-name write into B: CPython's update_slot(B) doesn't reach K (not linked below B).
B.__hash__ = lambda self: 42
k = K()
print("K.__hash__ by name is B's:", K.__hash__ is B.__hash__)
print("hash(k) == 42:", hash(k) == 42)
B.__repr__ = lambda self: "B-repr"
print("repr(k):", repr(k)[:20])
