# A write whose new bases have no C3 order, for a class whose metaclass has its own mro(), stops
# with a gap.
class M(type):
    def mro(cls):
        print("mro", cls.__name__)
        if getattr(cls, "flag", False):
            return [cls, object]
        return type.mro(cls)
class A: pass
class X(A): pass
class C(A, metaclass=M): pass
C.flag = True
print("before")
try:
    C.__bases__ = (A, X)
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in C.__mro__])
