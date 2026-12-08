# An empty super object read through a metaclass attribute: CPython binds it to the class and raises TypeError.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


a = A()
e = super.__new__(super)


class M(type):
    s = e


class C(metaclass=M):
    pass


print(C.s)
