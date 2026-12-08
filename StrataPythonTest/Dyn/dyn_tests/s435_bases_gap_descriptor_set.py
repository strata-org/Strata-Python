# Reading type.__dict__, which a direct call of the __set__ of type's __bases__ descriptor
# needs, stops with a gap.
class A: pass
class B: pass
class C(A): pass
print("before")
type.__dict__["__bases__"].__set__(C, (B,))
print([k.__name__ for k in C.__mro__])
