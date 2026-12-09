# As s735, with W below Z. W's mro() looks W up, which tags Z and X again before C2's visit. X's
# second visit clears X's tag alone, so Z stays tagged under the untagged X, and the walk stops at
# Z's second visit: CPython's later write of C2.foo misses Z. The model keeps X's old MRO counted
# and stops with a gap at that write. The program reads Z.foo right before and right after that
# write, on one line, so that no other lookup can replace that entry in CPython's method cache, and
# CPython gives the old value both times.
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
        if armed and cls.__name__ == "W" and n == 1:
            hasattr(W, "bar")
        if armed and cls.__name__ == "Z" and n == 2:
            raise ValueError("stop")
        return type.mro(cls)
class C2(R, metaclass=MC2):
    foo = 1
class X(C1, C2):
    pass
class Z(X):
    pass
class W(Z):
    pass
class V:
    pass
print(X.foo, Z.foo)
armed = 1
calls.clear()
try:
    R.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = 0
print(Z.foo)
a = Z.foo; C2.foo = 2; b = Z.foo
print(a, b)
