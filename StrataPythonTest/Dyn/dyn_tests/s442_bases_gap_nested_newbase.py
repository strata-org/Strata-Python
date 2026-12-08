# A nested write to a new base of the running write, inside the written class's mro(), stops with a
# gap.
class Z: pass
class N0: pass
class N(N0): pass
class A: pass
class M(type):
    armed = False
    def mro(cls):
        if M.armed:
            M.armed = False
            print("nested")
            N.__bases__ = (Z,)
            print("nested done")
        return type.mro(cls)
class C(A, metaclass=M): pass
M.armed = True
C.__bases__ = (N,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in N.__mro__])
