# Test: the message of an MRO conflict reads each head's __name__ through the metaclass's own
# __name__ property
class M(type):
    @property
    def __name__(cls):
        return "N_" + type.__getattribute__(cls, "__qualname__")
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
