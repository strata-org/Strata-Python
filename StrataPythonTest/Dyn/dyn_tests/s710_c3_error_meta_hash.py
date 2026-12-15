# Test: CPython hashes the heads of an MRO conflict, through the metaclass's own __hash__, while it
# builds the message of the TypeError
class M(type):
    def __hash__(cls):
        print("hash", type.__getattribute__(cls, "__qualname__"))
        return id(cls) >> 4
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
