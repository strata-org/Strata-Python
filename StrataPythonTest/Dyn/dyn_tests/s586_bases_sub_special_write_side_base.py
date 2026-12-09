# A subclass's mro() writes __hash__ of another base of a subclass that the write has
# recomputed, then raises.
class A: pass
class B:
    def __eq__(self, o): return self is o
class X: pass
class C(A): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "E":
            armed[0] = False
            X.__hash__ = lambda self: 7
            raise ValueError("boom")
        return type.mro(cls)
class K(C, X): pass
class E(C, metaclass=M): pass
armed[0] = True
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("ValueError", e)
print([k.__name__ for k in K.__mro__])
try:
    print(hash(K()))
except TypeError as e:
    print("TypeError", e)
