# Test: the message of a duplicate base reads its __name__ through the metaclass's own
# __getattribute__
class M(type):
    def __getattribute__(cls, n):
        if n == "__name__":
            print("getattribute __name__")
        return type.__getattribute__(cls, n)
class A(metaclass=M):
    pass
try:
    class K(A, A):
        pass
except TypeError as e:
    print("TypeError", e)
