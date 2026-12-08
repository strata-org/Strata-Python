# A write over a built-in base other than object stops with a gap.
class D(dict): pass
class C(D): pass
class E(dict): pass
print("before")
C.__bases__ = (E,)
print([k.__name__ for k in C.__mro__])
