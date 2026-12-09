# Diamond: X(C1, C2) under R, and C2's metaclass has its own mro(). The walk recomputes X through C1
# before it visits C2. A lookup in the mro() of X's subclass Z tags X again, and C2 with it. C2's
# mro() then clears C2's tag alone, and the walk stops at X's second visit, so CPython's later write
# of C2.foo misses X. The model keeps C2's old MRO counted and stops with a gap at that write. The
# program reads X.foo right before and right after that write, on one line, so that no other lookup
# can replace that entry in CPython's method cache, and CPython gives the old value both times.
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
        if armed and cls.__name__ == "Z":
            hasattr(Z, "bar")
        if armed and cls.__name__ == "X" and n == 2:
            raise ValueError("stop")
        return type.mro(cls)
class C2(R, metaclass=MC2):
    foo = 1
class X(C1, C2):
    pass
class Z(X):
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
a = X.foo; C2.foo = 2; b = X.foo
print(a, b)
