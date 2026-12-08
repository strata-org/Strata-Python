# The same stale cache through a class above U: UA is in K's old MRO and in the new base's MRO.
# CPython's write of UA.bar reaches U, which has no tag, and stops there, so K.bar still gives 1.
# The model stops with a gap at the write of UA.bar.
class UA:
    bar = 1
class U(UA):
    pass
class V(UA):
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
print(K.bar)
UA.bar = 2
print(K.bar, UA.bar)
