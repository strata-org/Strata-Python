# An empty super object that a super() lookup finds: CPython binds it to the object and raises TypeError.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


a = A()
e = super.__new__(super)


class B:
    s = e


class B2(B):
    pass


b2 = B2()
print(super(B2, b2).s)
