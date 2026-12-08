# A write to a class whose MRO is being computed, inside its own mro() at its creation, stops with a
# gap.
class A: pass
class B: pass
class M(type):
    armed = True
    def mro(cls):
        if cls.__name__ == "C" and M.armed:
            M.armed = False
            print("inside")
            cls.__bases__ = (B,)
            print("written")
        return type.mro(cls)
class C(A, metaclass=M): pass
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])
