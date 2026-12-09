# D1, below K, whose metaclass is type, has a metaclass whose mro() looks D1 up, deletes itself and
# raises. The lookup tagged D1 and K through K's new bases, and U, K's old base, keeps no tag, so
# CPython's later write of U.foo doesn't reach K's or D2's entries. The model looked the mro() up
# before the call, keeps U counted and stops with a gap at that write. The program reads K.foo and
# D2.foo right before and right after that write, on one line, so that no other lookup can replace
# those entries in CPython's method cache, and CPython gives the old value both times.
class U:
    foo = 1
class V:
    pass
armed = False
class MD(type):
    def mro(cls):
        if armed:
            getattr(cls, "zzz", None)
            del MD.mro
            raise ValueError("stop")
        return type.mro(cls)
class K(U):
    pass
class D1(K, metaclass=MD):
    pass
class D2(K):
    pass
print(K.foo, D2.foo)
U.foo = 1
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(K.foo, D2.foo)
a = (K.foo, D2.foo); U.foo = 2; b = (K.foo, D2.foo)
print(a, b)
