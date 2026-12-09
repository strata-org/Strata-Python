# During a write to C.__bases__, a subclass's mro() moves its sibling Z, which the walk hasn't
# reached yet, out from under C. CPython still recomputes Z's MRO, but the slots it updates at the
# end of the write don't reach Z, so Z keeps the hash slot from P's __hash__ = None.
class A: pass
class B: pass
class O: pass
class P:
    __hash__ = None
class Q:
    def __hash__(self): return 7
class C(A): pass
armed = [False]
zcalls = [0]
class MZ(type):
    def mro(cls):
        r = type.mro(cls)
        if armed[0] and cls.__name__ == "Z":
            zcalls[0] += 1
            if zcalls[0] == 2:
                r[1], r[2] = r[2], r[1]
        return r
class M0(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "Z0":
            Z.__bases__ = (P, Q)
        return type.mro(cls)
class S(C): pass
class Z0(S, metaclass=M0): pass
class Z(O, S, metaclass=MZ): pass
armed[0] = True
C.__bases__ = (B,)
armed[0] = False
print(zcalls[0], [k.__name__ for k in Z.__mro__])
try:
    print(hash(Z()))
except TypeError as e:
    print("TypeError", e)
