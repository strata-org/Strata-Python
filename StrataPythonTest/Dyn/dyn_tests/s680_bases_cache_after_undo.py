# A write to K's __bases__ raises in the mro() of D1, a subclass of K, after it has recomputed K's
# MRO. K's metaclass has its own mro(), so CPython's recomputation cleared K's method-cache tag but
# not the tags of K's subclasses, and the undo leaves them so. CPython's later write of K.foo then
# doesn't reach D2's cache entry, and D2.foo still gives 1. The model keeps K's old MRO counted
# after the undo, and stops with a gap at the write of K.foo. The program reads D2.foo right before
# and right after that write, on one line, so that no other lookup can replace that entry in
# CPython's method cache, and CPython gives the old value both times.
class U:
    pass
class V:
    pass
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=MK):
    foo = 1
class D1(K):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
a = D2.foo; K.foo = 3; b = D2.foo
print(a, b)
