# A subclass P of C defines __eq__, so its __hash__ is None. After C.__bases__ = (B,), where B
# defines __eq__ and __hash__, the first __eq__ and __hash__ along the MROs of P and of its
# subclass Q are still P's, so the write is accepted, and hash(Q()) raises TypeError.
class A: pass
class B:
    def __eq__(self, o): return True
    def __hash__(self): return 1
class C(A): pass
class P(C):
    def __eq__(self, o): return self is o
class Q(P): pass
C.__bases__ = (B,)
print([k.__name__ for k in Q.__mro__])
try:
    print(hash(Q()))
except TypeError as e:
    print("TypeError", e)
print(C() == C(), hash(C()), Q() == Q())
