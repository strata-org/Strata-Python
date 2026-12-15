# Test: a duplicate base whose metaclass has its own __getattr__, which CPython doesn't run while
# it builds the message
class M(type):
    def __getattr__(cls, n):
        print("getattr", n)
        return "G_" + n
class A(metaclass=M):
    pass
try:
    class K(A, A):
        pass
except TypeError as e:
    print("TypeError", e)
