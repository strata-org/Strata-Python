# K's own mro() looks K up while K's bases are already the new ones, then raises. CPython tags K
# through the new bases only, so U, K's old base, keeps no tag after the undo: the write of U.foo
# doesn't reach K's method cache, and K.foo still gives 1. The model stops with a gap at that write.
class U:
    foo = 1
class V:
    pass
armed = False
class M(type):
    def mro(cls):
        if armed:
            getattr(cls, "zzz", None)
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=M):
    pass
print(K.foo)
U.foo = 1
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(K.foo)
U.foo = 2
print(K.foo)
print(U.foo)
