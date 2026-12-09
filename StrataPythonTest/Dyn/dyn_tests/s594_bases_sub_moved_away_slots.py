# As s593, but Z also has the base W with slots, which is its tp_base. During a write to
# C.__bases__, a subclass's mro() moves Z, which the walk hasn't reached yet, out from under C, and
# the slots that CPython updates at the end of the write don't reach Z.
class A: pass
class B: pass
class W:
    __slots__ = ("x",)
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
                ns = [c.__name__ for c in r]
                i = ns.index("P")
                r[i], r[i + 1] = r[i + 1], r[i]
        return r
class M0(type):
    def mro(cls):
        if armed[0] and cls.__name__ == "Z0":
            Z.__bases__ = (P, Q, W)
        return type.mro(cls)
class S(C): pass
class Z0(S, metaclass=M0): pass
class Z(S, W, metaclass=MZ): pass
armed[0] = True
C.__bases__ = (B,)
armed[0] = False
print(zcalls[0], [k.__name__ for k in Z.__mro__])
try:
    print(hash(Z()))
except TypeError as e:
    print("TypeError", e)
