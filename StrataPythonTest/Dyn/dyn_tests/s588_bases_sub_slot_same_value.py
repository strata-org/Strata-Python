# A subclass's first __hash__ moves to another class that holds the same function, so its type
# slot stays right.
def h(self): return 1
class A: pass
class B:
    __hash__ = h
class C(A): pass
class P(C):
    __hash__ = h
class X(B): pass
class K(X, P): pass
print([k.__name__ for k in K.__mro__])
C.__bases__ = (B,)
print([k.__name__ for k in K.__mro__], hash(K()))
