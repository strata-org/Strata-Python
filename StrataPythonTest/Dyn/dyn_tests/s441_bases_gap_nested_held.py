# A nested write to the class that the running write holds, inside its own mro(), stops with a gap.
class A: pass
class B: pass
class M(type):
    armed = False
    def mro(cls):
        if M.armed:
            M.armed = False
            print("nested")
            cls.__bases__ = (A,)
            print("nested done")
        return type.mro(cls)
class C(A, metaclass=M): pass
M.armed = True
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])
