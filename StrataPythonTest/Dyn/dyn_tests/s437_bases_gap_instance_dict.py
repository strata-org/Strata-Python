# A class without an instance dict whose new bases bring one from a base other than the best base
# stops with a gap.
class S:
    __slots__ = ("x",)
class P: pass
class C(S):
    __slots__ = ()
print("before")
C.__bases__ = (S, P)
print([k.__name__ for k in C.__mro__], hasattr(C(), "__dict__"))
