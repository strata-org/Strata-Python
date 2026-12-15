# Test: an MRO conflict whose heads' metaclass has its own __getattribute__
class M(type):
    def __getattribute__(cls, n):
        if n == "__name__":
            print("getattribute __name__")
        return type.__getattribute__(cls, n)
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
