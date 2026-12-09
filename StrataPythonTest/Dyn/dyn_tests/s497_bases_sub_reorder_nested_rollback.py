# Inside C's own mro() during C.__bases__ = (B,), a nested write Z.__bases__ = (Q,) visits K(Z, U,
# B), U a subclass of C, and K's metaclass's mro() moves A before U. Then C's mro() raises. K's MRO
# holds C, which the outer write holds, so Dyn stops with a gap.
armed, nested = [], []
class Reorder(type):
    def mro(cls):
        m = type.mro(cls)
        if armed and cls.__name__ == "C":
            armed.clear()
            nested.append(1)
            Z.__bases__ = (Q,)
            raise ValueError("C's mro() fails")
        if nested and cls.__name__ == "K":
            head = [x for x in m[1:] if x in (Z, Q)]
            return [cls] + head + [A] + [x for x in m[1:] if x not in (Z, Q, A)]
        return m
class A(metaclass=Reorder): pass
class B(metaclass=Reorder): pass
class Q(metaclass=Reorder): pass
class P(metaclass=Reorder): pass
class C(A, metaclass=Reorder): pass
class U(C, metaclass=Reorder):
    def __eq__(self, o): return self is o
class Z(P, metaclass=Reorder): pass
class K(Z, U, B, metaclass=Reorder): pass
print("K before:", [k.__name__ for k in K.__mro__])
armed.append(1)
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("write failed:", e)
print("C.__bases__:", [k.__name__ for k in C.__bases__])
print("K.__mro__:  ", [k.__name__ for k in K.__mro__])
A.__hash__ = lambda self: 7
try:
    print("hash(K()):", hash(K()))
except TypeError as e:
    print("hash(K()): TypeError", e)
print("K.__hash__ is A.__hash__:", K.__hash__ is A.__hash__)
