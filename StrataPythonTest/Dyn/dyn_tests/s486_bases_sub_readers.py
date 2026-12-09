# Inside a subclass's mro(), the readers of a visited class that CPython serves from tp_mro already
# give its new MRO: __mro__, isinstance, issubclass and type.mro.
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
            print([x.__name__ for x in C.__mro__], isinstance(c, B), issubclass(C, B))
            print([x.__name__ for x in type.mro(C)], [x.__name__ for x in K.__mro__][:4])
        return type.mro(cls)
class D(C, metaclass=M): pass
seen.extend([C(), K()])
C.__bases__ = (B,)
print([x.__name__ for x in D.__mro__], [x.__name__ for x in K.__mro__][:4])
