# A deletion after the undo: CPython's del U.foo doesn't reach K's method cache, so K.foo still
# gives 1. The model stops with a gap at the deletion.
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
U.zzz = 0
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(K.foo)
del U.foo
print(K.foo)
