# A new base whose metaclass isn't a base class of the class's own metaclass stops with a gap.
class M(type): pass
class A: pass
class B(metaclass=M): pass
class C(A): pass
print("before")
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], type(C).__name__)
