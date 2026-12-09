# A nested write inside a subclass's mro() makes X a subclass of K, which the outer write hasn't
# visited yet, so the outer write recomputes X too.
class M(type):
    hook = None
    def mro(cls):
        h = M.hook
        if h is not None and h[0] is cls:
            M.hook = None
            h[1]()
        return type.mro(cls)

class R(metaclass=M): pass
class A(R): pass
class C(A):
    def __new__(cls, *args):
        return object.__new__(cls)
class S1(C): pass
class K(C): pass
class N(R): pass
class X(R): pass

def nested():
    X.__bases__ = (K,)
    print("nested write done:", [k.__name__ for k in X.__mro__])

M.hook = (S1, nested)
C.__bases__ = (N,)
print("K mro:", [k.__name__ for k in K.__mro__])
print("X mro:", [k.__name__ for k in X.__mro__])
def f(self): return 1001
def g(self): return 2002
N.__hash__ = f
A.__hash__ = g
print("hash(X()) == 1001:", hash(X()) == 1001)
print("hash(K()) == 1001:", hash(K()) == 1001)
print("type(X(1)) is X:", type(X(1)) is X)
