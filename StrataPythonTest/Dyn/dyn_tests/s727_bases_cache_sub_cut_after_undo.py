# K's metaclass is type. C(K, X), below K, has a metaclass with its own mro(), which looks S2 up.
# CPython's recomputation of C then clears C's tag only. S1's mro() raises, the undo leaves S2's
# entries, and a later write to X, C's other base, stops at C. The model keeps C's old MRO counted
# and stops with a gap at that write. The program reads S2.foo right before and right after that
# write, on one line, so that no other lookup can replace that entry in CPython's method cache, and
# CPython gives the old value both times.
class U:
    pass
class V:
    pass
class X:
    foo = 1
armed = False
class MC(type):
    def mro(cls):
        if armed and cls.__name__ == "C":
            print("in C's mro()", S2.foo)
        if armed and cls.__name__ == "S1":
            raise ValueError("stop")
        return type.mro(cls)
class K(U):
    pass
class C(K, X, metaclass=MC):
    pass
class S1(C):
    pass
class S2(C):
    pass
print(S2.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
a = S2.foo; X.foo = 2; b = S2.foo
print(a, b)
