# Inside the mro() of C's first subclass D during C.__bases__ = (B,), a class N(U, W) is made over
# C's second subclass U, which the write hasn't reached yet, and N's metaclass's mro() reorders C3's
# classes. N's MRO holds C, which the running write holds, so Dyn stops with a gap.
class A: pass
class B: pass
class W: pass
class C(A): pass
made = []
class M(type):
    def mro(cls):
        r = type.mro(cls)
        if cls.__name__ == "D" and C.__bases__ == (B,) and not made:
            class N(U, W, metaclass=Meta2): pass
            made.append(N)
            print("N made:", [k.__name__ for k in made[0].__mro__])
        return r
class Meta2(type):
    def mro(cls):
        r = type.mro(cls)
        if cls.__name__ == "N":
            r = [r[0], W] + [k for k in r[1:] if k is not W]
        print("mro of", cls.__name__, [k.__name__ for k in r])
        return r
class D(C, metaclass=M): pass
class U(C): pass
C.__bases__ = (B,)
print([k.__name__ for k in made[0].__mro__])
print([k.__name__ for k in U.__mro__])
