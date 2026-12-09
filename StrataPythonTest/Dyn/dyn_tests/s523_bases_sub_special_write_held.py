# Inside the mro() of D, a subclass of C, during C.__bases__ = (B,), a write of __hash__ into C's
# subclass K, which the write already holds: Dyn stops with a gap.
armed = []
class M(type):
    def mro(cls):
        if cls.__name__ == "D" and armed:
            armed.clear()
            K.__hash__ = lambda self: 3
        return type.mro(cls)
class A: pass
class B: pass
class C(A): pass
class K(C): pass
class D(C, metaclass=M): pass
armed.append(1)
C.__bases__ = (B,)
print(hash(K()), [k.__name__ for k in D.__mro__])
