# A write that changes the set of classes with slots of their own in a class's MRO stops with a gap.
class S1:
    __slots__ = ("x",)
class S2:
    __slots__ = ("x",)
class C(S1): pass
print("before")
C.__bases__ = (S2,)
print([k.__name__ for k in C.__mro__])
