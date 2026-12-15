# Test: an MRO conflict whose second head has a metaclass with its own __hash__, and whose first
# head doesn't
class M(type):
    def __hash__(cls):
        print("hash", type.__getattribute__(cls, "__qualname__"))
        return id(cls) >> 4
class A:
    pass
class B(A, metaclass=M):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
