# A failing super.__init__ doesn't overwrite the binding that its own __class__ lookup made.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


class Y:
    def f(self):
        return "Y.f"


class Z(Y):
    pass


z = Z()
s = super(A, A())


class Weird:
    @property
    def __class__(self):
        super.__init__(s, Z, z)
        print("in __class__", s.f())
        return int


w = Weird()
try:
    super.__init__(s, A, w)
except TypeError as e:
    print("TypeError", e)
print(s.f())
