# As s680, but K's metaclass is type, and only D1's metaclass has its own mro(). CPython's
# recomputation of K's MRO then clears the method-cache tags of K and of its subclasses, so the
# write of K.foo after the undo reaches D2, as the model has it.
class U:
    pass
class V:
    pass
armed = False
class MD(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            raise ValueError("stop")
        return type.mro(cls)
class K(U):
    foo = 1
class D1(K, metaclass=MD):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
K.foo = 3
print(D2.foo)
