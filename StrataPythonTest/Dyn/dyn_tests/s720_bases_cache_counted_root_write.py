# An undone write to K's __bases__ leaves K's method-cache tag cleared (K's metaclass has its own
# mro()). A later write to K's __bases__ succeeds: CPython's walk clears the cache entries of each
# class that it recomputes, so the lookups agree with the model's.
class U:
    foo = 1
class V:
    foo = 10
class W:
    foo = 20
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K):
    pass
class D2(K):
    pass
print(D2.foo, D1.foo, K.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
print(D2.foo, D1.foo, K.foo)
K.__bases__ = (W,)
print(D2.foo, D1.foo, K.foo)
W.foo = 21
print(D2.foo, D1.foo, K.foo)
