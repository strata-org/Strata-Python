# Test: a super object made while a class's mro() runs keeps its start type
class Q: pass
class R1:
    tag = "meta-side"
class R2:
    tag = "cls-side"
saved = []
class Meta(type, Q, R1):
    def mro(cls):
        s = super(Q, cls)
        saved.append(s)
        print("during:", s.tag)
        return type.mro(cls)
class P: pass
class A(P, Q, R2): pass
class C(A, metaclass=Meta): pass
print([k.__name__ for k in C.__mro__])
print("after:", saved[0].tag)
print("fresh:", super(Q, C).tag)
