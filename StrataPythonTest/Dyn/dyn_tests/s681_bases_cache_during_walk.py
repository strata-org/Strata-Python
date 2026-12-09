# The mro() of D1, a subclass of K, writes K.foo while a write to K's __bases__ runs, after the
# write has recomputed K's MRO and before it reaches D2. K's metaclass has its own mro(), so
# CPython's recomputation cleared K's method-cache tag but not D2's, and the write of K.foo doesn't
# reach D2's cache entry: D2.foo still gives 1 inside that mro(). The model stops with a gap at the
# write of K.foo. The program reads D2.foo right before and right after that write, on one line, so
# that no other lookup can replace that entry in CPython's method cache, and CPython gives the old
# value both times. The last read of D2.foo comes after the __bases__ write has succeeded, which in
# CPython clears the tags of K and of all its subclasses, so it gives 2.
class U:
    pass
class V:
    pass
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            a = D2.foo; K.foo = 2; b = D2.foo
            print("in D1's mro()", a, b)
        return type.mro(cls)
class K(U, metaclass=MK):
    foo = 1
class D1(K):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
K.__bases__ = (V,)
armed = False
print(D2.foo)
