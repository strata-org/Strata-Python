# As s727, but S1's mro() writes X.foo while the write runs, before the walk reaches S2, so
# CPython's S2.foo still gives 1. The model stops with a gap at the write of X.foo. The program
# reads S2.foo right before and right after that write, on one line, so that no other lookup can
# replace that entry in CPython's method cache, and CPython gives the old value both times. The last
# read of S2.foo comes after the __bases__ write has succeeded, which in CPython clears the tags of
# K and of all its subclasses, so it gives 2.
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
            a = S2.foo; X.foo = 2; b = S2.foo
            print("in S1's mro()", a, b)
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
K.__bases__ = (V,)
armed = False
print(S2.foo)
