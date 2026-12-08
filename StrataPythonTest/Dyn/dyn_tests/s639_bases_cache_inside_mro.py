# Inside K's own mro(), during a write that then succeeds: K.foo is read, U.foo is written, K.foo is
# read again. U has no tag (U.zzz was written just before), and K got its tag through its new bases,
# so CPython's second read still gives 1. The model stops with a gap at the write of U.foo.
class U:
    foo = 1
class V:
    pass
armed = False
class M(type):
    def mro(cls):
        if armed:
            print("in mro", cls.foo)
            U.foo = 2
            print("in mro", cls.foo)
        return type.mro(cls)
class K(U, metaclass=M):
    pass
U.zzz = 0
armed = True
K.__bases__ = (V,)
armed = False
print(K.__mro__)
print(U.foo)
