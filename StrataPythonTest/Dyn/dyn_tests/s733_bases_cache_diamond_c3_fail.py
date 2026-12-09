# As s732, but X's second visit has no C3 order, because C2's mro() swaps V1 and V2. The model stops
# with a gap at the write of C2.foo. The program reads X.foo right before and right after that
# write, on one line, so that no other lookup can replace that entry in CPython's method cache, and
# CPython gives the old value both times.
class B0:
    pass
class V1(B0):
    pass
class V2(B0):
    pass
class R(B0):
    pass
class C1(R):
    pass
armed = 0
class MO(type):
    def mro(cls):
        if armed and cls.__name__ == "Z":
            hasattr(Z, "bar")
        if armed and cls.__name__ == "C2":
            m = type.mro(cls)
            return [m[0], m[1], m[3], m[2]] + m[4:]
        return type.mro(cls)
class MN(MO):
    mro = type.mro
class MZ(MN):
    def mro(cls):
        if armed:
            hasattr(Z, "bar")
        return type.mro(cls)
class C2(R, metaclass=MO):
    foo = 1
class X(C1, C2, metaclass=MN):
    pass
class Z(X, metaclass=MZ):
    pass
print(X.foo)
armed = 1
try:
    R.__bases__ = (V1, V2)
except TypeError as e:
    print("TypeError")
armed = 0
print([c.__name__ for c in X.__mro__])
print(X.foo)
a = X.foo; C2.foo = 2; b = X.foo
print(a, b)
