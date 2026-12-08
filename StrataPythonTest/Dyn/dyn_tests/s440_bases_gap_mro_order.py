# A metaclass's mro() that puts a class before one of its own subclasses, after a write, stops with a
# gap.
class M(type):
    def mro(cls):
        r = type.mro(cls)
        if getattr(cls, "swap", False):
            return [r[0], r[2], r[1]] + r[3:]
        return r
class A: pass
class B(A): pass
class Z: pass
class C(Z, metaclass=M): pass
C.swap = True
print("before")
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
