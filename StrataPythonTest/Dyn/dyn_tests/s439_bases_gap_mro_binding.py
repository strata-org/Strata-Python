# A metaclass whose mro entry runs Python code when it is bound stops a write with a gap.
class Binder:
    def __get__(self, obj, objtype=None):
        print("bound", obj.__name__)
        return lambda: type.mro(obj)
class M(type): pass
class A: pass
class B: pass
class C(A, metaclass=M): pass
M.mro = Binder()
print("before")
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
