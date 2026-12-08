# A write to the __bases__ of a base of a class whose metaclass's own mro() is running stops with
# a gap.
class B:
    pass
class A(B):
    pass
class C(A):
    pass
state = {"go": True}
class M(type):
    def mro(cls):
        r = type.mro(cls)
        if state["go"]:
            state["go"] = False
            C.__bases__ = (B,)
        return r
class D(C, metaclass=M):
    pass
print([k.__name__ for k in C.__mro__])
print([k.__name__ for k in D.__mro__])
A.__add__ = lambda self, other: "A add"
try:
    print(D() + 1)
except TypeError as e:
    print("TypeError", e)
