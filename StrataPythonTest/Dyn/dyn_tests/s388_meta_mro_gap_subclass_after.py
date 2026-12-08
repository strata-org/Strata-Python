# Test: an mro() result that puts a class before one of its own subclasses
class A:
    pass
class B(A):
    pass
class M(type):
    def mro(cls):
        return (cls, A, B, object)
print("start")
class C(B, metaclass=M):
    pass
print([k.__name__ for k in C.__mro__])
