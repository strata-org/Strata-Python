# Inside C's own mro() during C.__bases__ = (B,), a class N(U, B) is made over the subclass U of C,
# and N's metaclass's mro() puts A first. Then C's mro() raises, so C's bases are (A,) again and N's
# MRO has A before its subclasses U and C. N's MRO holds C, which the running write holds, so Dyn
# stops with a gap.
armed = []
class Reorder(type):
    def mro(cls):
        m = type.mro(cls)
        if armed and cls.__name__ == "C":
            armed.clear()
            global N
            class N(U, B, metaclass=Reorder): pass
            raise ValueError("C's mro() fails")
        if cls.__name__ == "N":
            return [cls, A] + [x for x in m[1:] if x is not A]
        return m
class A(metaclass=Reorder): pass
class B(metaclass=Reorder): pass
class C(A, metaclass=Reorder): pass
class U(C, metaclass=Reorder):
    def __eq__(self, o): return self is o
armed.append(1)
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("write failed:", e)
print("C.__bases__:", [k.__name__ for k in C.__bases__])
print("N.__mro__:  ", [k.__name__ for k in N.__mro__])
A.__hash__ = lambda self: 7
try:
    print("hash(N()):", hash(N()))
except TypeError as e:
    print("hash(N()): TypeError", e)
print("N.__hash__ is A.__hash__:", N.__hash__ is A.__hash__)
