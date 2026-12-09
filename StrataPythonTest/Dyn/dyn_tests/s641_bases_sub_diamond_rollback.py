# A write to C.__bases__ whose walk reaches the bottom class D of a diamond twice, once through E
# and once through F, and raises at D's second recomputation: the write puts back D's MRO from
# before the write, not the one from its first recomputation.
n = [-100]
class M(type):
    def mro(cls):
        n[0] += 1
        print("mro", cls.__name__, n[0])
        if n[0] == 4:
            raise ValueError("boom")
        return type.mro(cls)
class A: pass
class A2: pass
class C(A): pass
class E(C, metaclass=M): pass
class F(C, metaclass=M): pass
class D(E, F): pass
n[0] = 0
try:
    C.__bases__ = (A2,)
except ValueError as e:
    print("raised", e)
print([k.__name__ for k in D.__mro__], [k.__name__ for k in E.__mro__], [k.__name__ for k in C.__bases__])
