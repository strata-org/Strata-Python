# As s732, but X's and Z's second visits complete and the write raises later, at Q, outside X's
# subtree. Every class whose tag the write cleared alone has each direct subclass visited after it,
# so the model uncounts them all, and CPython's later write of C2.foo reaches X: both agree.
class B:
    pass
class R(B):
    pass
class C1(R):
    pass
armed = 0
calls = {}
class MC2(type):
    def mro(cls):
        n = calls.get(cls.__name__, 0) + 1
        calls[cls.__name__] = n
        if armed and cls.__name__ == "Z" and n == 1:
            hasattr(Z, "bar")
        if armed and cls.__name__ == "Q":
            raise ValueError("stop")
        return type.mro(cls)
class C2(R, metaclass=MC2):
    foo = 1
class X(C1, C2):
    pass
class Z(X):
    pass
class Q(R, metaclass=MC2):
    pass
class V:
    pass
print(X.foo)
armed = 1
calls.clear()
try:
    R.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = 0
print(X.foo)
C2.foo = 2
print(X.foo, Z.foo, C2.foo)
