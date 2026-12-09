# Diamond: S(A, B) under R. The walk visits R, A, S, then B, whose metaclass has its own mro(), so
# CPython clears B's tag but not S's, then S again, whose mro() raises the second time. S's tag was
# cleared at its first visit, so CPython's later write of B.foo reaches S's lookups. But S has no
# completed visit after B's, so the model keeps B's old MRO counted and stops with a gap at that
# write, where it could agree: a completeness cost of the rule.
class U:
    pass
class V:
    pass
armed = False
n = [0]
class MB(type):
    def mro(cls):
        return type.mro(cls)
class MS(MB):
    def mro(cls):
        if armed:
            n[0] += 1
            if n[0] == 2:
                raise ValueError("second")
        return type.mro(cls)
class R(U):
    pass
class A(R):
    pass
class B(R, metaclass=MB):
    foo = 1
class S(A, B, metaclass=MS):
    pass
print(S.foo)
armed = True
try:
    R.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
B.foo = 2
print(S.foo)
print(S.foo, B.foo)
B.foo = 3
print(S.foo)
