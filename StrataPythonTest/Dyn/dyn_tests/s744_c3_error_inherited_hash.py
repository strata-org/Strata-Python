# Test: an MRO conflict whose heads' metaclass inherits its __hash__ from a user metaclass
class N(type):
    def __hash__(cls):
        print("hash", type.__getattribute__(cls, "__qualname__"))
        return id(cls) >> 4
class M(N):
    pass
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
