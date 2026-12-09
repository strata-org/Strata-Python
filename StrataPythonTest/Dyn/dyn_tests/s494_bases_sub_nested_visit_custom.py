# A nested __bases__ write visits a class K(Z, U), where U is a subclass of the outer write's C that
# the outer write hasn't visited yet, and K's metaclass's mro() reorders. K's MRO holds C, which the
# outer write holds, so Dyn stops with a gap.
fired = []
armed = []
class Reorder(type):
    def mro(cls):
        m = type.mro(cls)
        if cls.__name__ == "C" and armed and not fired:
            fired.append(1)
            Z.__bases__ = (Q,)          # the nested write, inside C's own mro()
        if cls.__name__ == "K":
            zq = [x for x in m[1:-1] if x in (Z, Q, P)]
            rest = [x for x in m[1:-1] if x not in (Z, Q, P)]
            r = [cls] + rest + zq + [m[-1]]
            print("K mro():", [x.__name__ for x in r])
            return r
        return m
class A(metaclass=Reorder): pass
class B(metaclass=Reorder): pass
class Q(metaclass=Reorder): pass
class P(metaclass=Reorder): pass
class C(A, metaclass=Reorder): pass
class U(C, metaclass=Reorder): pass
class Z(P, metaclass=Reorder): pass
class K(Z, U, metaclass=Reorder): pass
print("before:", [x.__name__ for x in K.__mro__])
armed.append(1)
C.__bases__ = (B,)
print("after: ", [x.__name__ for x in K.__mro__])
print("U:     ", [x.__name__ for x in U.__mro__])
print("issubclass(K, B):", issubclass(K, B), "issubclass(K, A):", issubclass(K, A))
