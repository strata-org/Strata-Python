# Test: C3's TypeErrors for classes whose metaclass has none of the hooks that build the message,
# and for a duplicate base, whose message hashes nothing
class Plain(type):
    def __repr__(cls):
        return "<plain>"
    def describe(cls):
        return "plain"
class A(metaclass=Plain):
    __name__ = "not A"
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
class H(type):
    def __hash__(cls):
        print("hash", type.__getattribute__(cls, "__qualname__"))
        return id(cls) >> 4
class C(metaclass=H):
    pass
try:
    class D(C, C):
        pass
except TypeError as e:
    print("TypeError", e)
class E:
    pass
class F(E):
    pass
try:
    class G(E, F):
        pass
except TypeError as e:
    print("TypeError", e)
