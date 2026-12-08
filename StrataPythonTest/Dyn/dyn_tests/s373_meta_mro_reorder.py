# Test: a metaclass's own mro() puts B before A, so C().f() finds B.f
class A:
    def f(self): return "A"
class B:
    def f(self): return "B"
class Meta(type):
    def mro(cls):
        return (cls, B, A, object)
class C(A, B, metaclass=Meta):
    pass
print(C().f())
print([k.__name__ for k in C.__mro__])
print(issubclass(C, B), isinstance(C(), A))
