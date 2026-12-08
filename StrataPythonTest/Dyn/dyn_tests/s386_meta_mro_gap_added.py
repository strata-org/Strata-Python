# Test: an mro() result with a class that isn't among the bases' classes
class A:
    pass
class X:
    def f(self):
        return "X.f"
class Meta(type):
    def mro(cls):
        return (cls, A, X, object)
print("before")
class C(A, metaclass=Meta):
    pass
print([k.__name__ for k in C.__mro__], C().f())
