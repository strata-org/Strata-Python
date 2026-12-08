# An empty super object read through an instance: CPython binds it with a NULL type and raises TypeError.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


a = A()
e = super.__new__(super)


class D:
    s = e


print(D().s)
