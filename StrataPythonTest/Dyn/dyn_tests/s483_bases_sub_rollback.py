# A subclass's mro() raises: C gets its old bases back, and C and the subclass their old MROs.
boom = False
class M(type):
    def mro(cls):
        if boom and cls.__name__ == "D":
            raise ValueError("no")
        return type.mro(cls)
class A: pass
class B: pass
class C(A, metaclass=M): pass
class D(C): pass
boom = True
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("raised", e)
print([k.__name__ for k in C.__bases__], [k.__name__ for k in C.__mro__], [k.__name__ for k in D.__mro__])
