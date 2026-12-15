# Test: the message of a duplicate base reads its __name__ through the metaclass's own __name__
# property
class M(type):
    @property
    def __name__(cls):
        return "N_" + type.__getattribute__(cls, "__qualname__")
class A(metaclass=M):
    pass
try:
    class K(A, A):
        pass
except TypeError as e:
    print("TypeError", e)
