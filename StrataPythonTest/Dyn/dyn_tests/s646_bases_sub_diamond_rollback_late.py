# A write to C.__bases__ whose walk recomputes the bottom class D of a diamond twice, once through E
# and once through F, and raises at the second recomputation of G, a subclass of D, after D's
# second one: the write puts back D's MRO from before the write when it undoes the MROs that it
# recomputed in the reverse of their order, but not in their own order.
n = [-100]
class M(type):
    def mro(cls):
        n[0] += 1
        print("mro", cls.__name__, n[0])
        if n[0] == 6:
            raise ValueError("boom")
        return type.mro(cls)
class A: pass
class A2: pass
class C(A): pass
class E(C, metaclass=M): pass
class F(C, metaclass=M): pass
class D(E, F): pass
class G(D): pass
n[0] = 0
try:
    C.__bases__ = (A2,)
except ValueError as e:
    print("raised", e)
print([k.__name__ for k in D.__mro__], [k.__name__ for k in G.__mro__])
print([k.__name__ for k in C.__bases__])
print(issubclass(D, A), issubclass(D, A2), issubclass(G, A2))
