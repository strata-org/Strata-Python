# K's own mro() looks K up, deletes itself from the metaclass, and raises. After the undo the
# metaclass has type's mro() again, but K's method-cache tag from inside the call stays, so
# CPython's write of U.foo doesn't reach K's cache and K.foo still gives 1. The model stops with a
# gap at that write.
class U:
    foo = 1
class V:
    pass
armed = False
class M(type):
    def mro(cls):
        if armed:
            getattr(cls, "zzz", None)
            del M.mro
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=M):
    pass
U.zzz = 0
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(K.foo)
U.foo = 2
print(K.foo, U.foo)
