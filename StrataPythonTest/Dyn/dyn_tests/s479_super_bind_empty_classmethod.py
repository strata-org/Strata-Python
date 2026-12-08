# An empty super object as a classmethod's callable: CPython binds it to the class and raises TypeError; the model stops with a gap earlier, where classmethod() reads the object's __doc__.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


a = A()
e = super.__new__(super)


class D:
    m = classmethod(e)


print(D.m)
