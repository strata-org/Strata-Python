# super(A, w) where w's __class__ is another class, a subclass of A: the model stops with a gap.
class A:
    def f(self):
        return "A.f"


class B(A):
    pass


class W:
    @property
    def __class__(self):
        return B


print(type(super(A, W())).__name__)
