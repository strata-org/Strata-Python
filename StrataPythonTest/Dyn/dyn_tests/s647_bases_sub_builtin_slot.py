# L's number slot for * is the generic one, since X.__mul__ is on its MRO. After the write, only
# list.__mul__ is on it, but CPython recomputes the slot from its old value, so it stays generic
# and L() * C() calls list.__mul__, which raises. The model stops with a gap at the write.
class X:
    def __mul__(self, o):
        return NotImplemented


class A(X):
    pass


class B:
    pass


class L(A, list):
    pass


class C:
    def __rmul__(self, o):
        print("C.__rmul__")
        return "C"


A.__bases__ = (B,)
print([k.__name__ for k in L.__mro__])
try:
    print(L() * C())
except TypeError as e:
    print("TypeError", e)
