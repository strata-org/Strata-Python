# Inside a subclass's mro(), an isinstance that the new MRO answers False reads __class__ through
# the class's attribute lookup, whose type slots still follow the old MRO, so Dyn stops with a gap.
class A: pass
class B: pass
class C(A): pass
class E: pass
class K(C, E): pass
seen = []
class M(type):
    def mro(cls):
        if cls.__name__ == "D" and seen:
            c, k = seen
            print(isinstance(c, A))
        return type.mro(cls)
class D(C, metaclass=M): pass
seen.extend([C(), K()])
C.__bases__ = (B,)
print([x.__name__ for x in D.__mro__], [x.__name__ for x in K.__mro__][:4])
