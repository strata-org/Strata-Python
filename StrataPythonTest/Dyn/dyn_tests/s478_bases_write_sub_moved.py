# A class whose only subclass has moved to another base has no subclasses any more, so a write to
# its own __bases__ gets its checks, not the gap for a class with subclasses.
class A: pass
class B: pass
class C(A): pass
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])
class D: pass
try:
    A.__bases__ = (D,)
except TypeError as e:
    print("TypeError", e)

# The same with a write that succeeds.
class A0: pass
class A1(A0): pass
class C1(A1): pass
C1.__bases__ = (B,)
class E: pass
A1.__bases__ = (E,)
print([k.__name__ for k in A1.__mro__], [k.__name__ for k in C1.__mro__])
