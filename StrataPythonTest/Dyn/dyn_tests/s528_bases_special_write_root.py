# Inside the mro() of C's metaclass during C.__bases__ = (B,), a write of __hash__ into C, which
# the write holds: CPython updates C's slot, and Dyn stops with a gap.
armed = []
class M(type):
    def mro(cls):
        if armed:
            armed.clear()
            cls.__hash__ = lambda self: 9
        return type.mro(cls)
class A: pass
class B: pass
class C(A, metaclass=M): pass
armed.append(1)
C.__bases__ = (B,)
print(hash(C()), [k.__name__ for k in C.__mro__])
