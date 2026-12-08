# Test: super.__init__ again, with the same arguments, on a super object made inside mro()
class P:
    pass
class Q:
    pass
class R1:
    tag = "meta-side"
class R2:
    tag = "cls-side"
saved = []
class Meta(type, Q, R1):
    def mro(cls):
        saved.append(super(Q, cls))
        return type.mro(cls)
class A(P, Q, R2):
    pass
class C(A, metaclass=Meta):
    pass
s = saved[0]
print(s.tag)
super.__init__(s, Q, C)
print(s.tag)
