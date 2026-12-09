# The root Z of a nested __bases__ write gets as a new base U, a subclass of the outer write's C
# that the outer write hasn't visited yet, and Z's metaclass's mro() reorders. Z's MRO holds C,
# which the outer write holds, so Dyn stops with a gap.
armed, fired = [], []
class Reorder(type):
    def mro(cls):
        m = type.mro(cls)
        if cls.__name__ == "C" and armed and not fired:
            fired.append(1)
            Z.__bases__ = (U, W)        # the nested write, inside C's own mro()
        if cls.__name__ == "Z" and W in m:
            r = [cls, W] + [x for x in m[1:] if x is not W]
            print("Z mro():", [x.__name__ for x in r])
            return r
        return m
class A(metaclass=Reorder): pass
class B(metaclass=Reorder): pass
class W(metaclass=Reorder): pass
class P(metaclass=Reorder): pass
class C(A, metaclass=Reorder): pass
class U(C, metaclass=Reorder): pass
class Z(P, metaclass=Reorder): pass
armed.append(1)
C.__bases__ = (B,)
print("Z after:", [x.__name__ for x in Z.__mro__])
print("issubclass(Z, B):", issubclass(Z, B), "issubclass(Z, A):", issubclass(Z, A))
