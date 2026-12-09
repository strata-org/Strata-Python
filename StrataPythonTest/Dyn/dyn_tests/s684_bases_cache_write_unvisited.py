# The mro() of D1 writes foo to D2, a subclass of K that the write to K's __bases__ hasn't reached
# yet. CPython's write clears D2's method-cache tag, so D2.foo gives 5 inside that mro(), as the
# model has it. After the write, a write to K reaches D1 in both.
class U:
    pass
class V:
    pass
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            D2.foo = 5
            print("in D1's mro()", D2.foo)
        return type.mro(cls)
class K(U, metaclass=MK):
    foo = 1
class D1(K):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
K.__bases__ = (V,)
armed = False
print(D2.foo, K.foo)
K.foo = 7
print(D1.foo, D2.foo, K.foo)
