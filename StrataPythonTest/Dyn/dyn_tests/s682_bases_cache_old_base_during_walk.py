# As s681, but the mro() of D1 writes foo to U, K's old base, which K's subclass D2 still finds
# along its old MRO. CPython's write of U.foo stops at K, whose method-cache tag the write to K's
# __bases__ has cleared, so D2.foo still gives 1 inside that mro(). The model stops with a gap at
# the write of U.foo. The program reads D2.foo right before and right after that write, on one line,
# so that no other lookup can replace that entry in CPython's method cache, and CPython gives the
# old value both times. The last read of D2.foo comes after the __bases__ write has succeeded, which
# in CPython clears the tags of K and of all its subclasses, so it gives 10.
class U:
    foo = 1
class V:
    foo = 10
armed = False
class MK(type):
    def mro(cls):
        if armed and cls.__name__ == "D1":
            a = D2.foo; U.foo = 2; b = D2.foo
            print("in D1's mro()", a, b)
        return type.mro(cls)
class K(U, metaclass=MK):
    pass
class D1(K):
    pass
class D2(K):
    pass
print(D2.foo)
armed = True
K.__bases__ = (V,)
armed = False
print(D2.foo)
