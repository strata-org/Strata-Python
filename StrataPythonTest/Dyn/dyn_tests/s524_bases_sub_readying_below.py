# The mro() of N(K), a class in its creation, writes C.__bases__ = (B,), where K is a subclass of
# C. N is not yet linked under K, so Dyn stops with a gap at the visit of K.
class M(type):
    def mro(cls):
        if cls.__name__ == "N":
            C.__bases__ = (B,)
        return type.mro(cls)
class A: pass
class B: pass
class C(A): pass
class K(C): pass
class N(K, metaclass=M): pass
print([k.__name__ for k in N.__mro__], [k.__name__ for k in K.__mro__])
