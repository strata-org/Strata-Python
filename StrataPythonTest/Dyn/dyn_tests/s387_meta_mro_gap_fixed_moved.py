# Test: an mro() result that changes the relative order of two built-in types
class A:
    pass
class Meta(type):
    def mro(cls):
        return (cls, A, Exception, ValueError, BaseException, object)
print("before")
class C(A, ValueError, metaclass=Meta):
    pass
print([k.__name__ for k in C.__mro__])
