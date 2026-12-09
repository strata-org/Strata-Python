# A write to __bases__ in a subclass's mro() reaches a class that the outer write holds.
class A: pass
class B: pass
class Q: pass
class Z0: pass
class Z(Z0): pass
class C(A): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "E":
            armed[0] = False
            Z.__bases__ = (Q,)
        return type.mro(cls)
class K(C, Z): pass
class E(C, metaclass=M): pass
armed[0] = True
C.__bases__ = (B,)
print([[k.__name__ for k in X.__mro__] for X in (C, K, E, Z)])
