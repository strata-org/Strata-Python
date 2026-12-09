# A nested write to the __bases__ of K6, a new base of the running write's class K4, would leave
# K4's MRO holding K1 while K4 isn't linked under K1. Dyn stops with a gap at the nested write.

class M(type):
    hook = None
    def mro(cls):
        h = M.hook
        if h is not None and h[0] is cls:
            M.hook = None
            h[1]()
        return super().mro()

class R(metaclass=M): pass
class K1(R): pass
class K4(R): pass
class K5(K4): pass   # a subclass of K4, so that mro(K5) runs after K4's visit
class K6(K1): pass

def nested():
    K6.__bases__ = (R,)
    print("nested write done:", [k.__name__ for k in K6.__mro__])

M.hook = (K5, nested)
K4.__bases__ = (K6,)
print("K4 mro:", [k.__name__ for k in K4.__mro__])
print("K6 mro:", [k.__name__ for k in K6.__mro__])
print("K4 in K1's subclasses:", K4 in K1.__subclasses__(), "| K6's:", K4 in K6.__subclasses__())

def f(self):
    return 1001
K1.__hash__ = f
k = K4()
print("lookup by name finds f:", type(k).__hash__ is f)
print("hash(K4()) == 1001:", hash(k) == 1001)
