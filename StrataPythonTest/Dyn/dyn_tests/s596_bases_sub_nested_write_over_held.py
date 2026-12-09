# During a write to C.__bases__, a subclass's mro() writes the __bases__ of T, which the walk hasn't
# reached yet, and whose chain of tp_bases passes through K, which the walk has reached.
class A: pass
class B: pass
class P: pass
class C(A): pass
armed = [False]
class M0(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "S0":
            armed[0] = False
            T.__bases__ = (S2,)
        return type.mro(cls)
class K(C): pass
class S0(K, metaclass=M0): pass
class S(K): pass
class S2(K): pass
class T(S): pass
armed[0] = True
C.__bases__ = (B,)
print([k.__name__ for k in T.__mro__])
