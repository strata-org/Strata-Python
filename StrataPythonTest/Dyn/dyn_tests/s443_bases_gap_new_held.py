# An instance of the class that the running write holds, made inside its own mro(), stops with a gap.
class A: pass
class B: pass
class M(type):
    armed = False
    def mro(cls):
        if M.armed:
            M.armed = False
            print("inside")
            print(type(cls()).__name__)
        return type.mro(cls)
class C(A, metaclass=M): pass
M.armed = True
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
