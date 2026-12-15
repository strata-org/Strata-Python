# Test: metaclass hooks that CPython doesn't run while it builds C3's TypeError: an __eq__ beside
# the identity hash, a __getattr__, and a __hash__ of a class that the message doesn't name
class E(type):
    def __eq__(cls, other):
        print("eq")
        return cls is other
    __hash__ = type.__hash__
class A(metaclass=E):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
class G(type):
    def __getattr__(cls, n):
        print("getattr", n)
        return "G_" + n
class C(metaclass=G):
    pass
class D(C):
    pass
try:
    class L(C, D):
        pass
except TypeError as e:
    print("TypeError", e)
class H(type):
    def __hash__(cls):
        print("hash", type.__getattribute__(cls, "__qualname__"))
        return id(cls) >> 4
class X:
    pass
class Y:
    pass
class P(X, Y, metaclass=H):
    pass
class Q(Y, X):
    pass
try:
    class N(P, Q):
        pass
except TypeError as e:
    print("TypeError", e)
