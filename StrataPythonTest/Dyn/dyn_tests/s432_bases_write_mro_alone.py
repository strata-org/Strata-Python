# A metaclass's own mro() for the written class: during the call, its __bases__ are the new ones and
# its __mro__ is the old one. When the call raises, or returns a bad result, the write is undone.
class M(type):
    def mro(cls):
        print("mro", cls.__name__, [k.__name__ for k in cls.__bases__], [k.__name__ for k in cls.__mro__ or ()])
        if cls.__bases__[0].__name__ == "Bad":
            raise ValueError("no")
        return type.mro(cls)

class A: pass
class B: pass
class Bad: pass
class C(A, metaclass=M): pass
print("write")
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])
try:
    C.__bases__ = (Bad,)
except ValueError as e:
    print("ValueError", e)
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])

class F(type):
    def mro(cls):
        r = type.mro(cls)
        if getattr(cls, "flip", 0) == 1:
            return [cls, 7]
        if getattr(cls, "flip", 0) == 2:
            return [cls, B, A, object]
        return r
class G(A, metaclass=F): pass
G.flip = 1
try:
    G.__bases__ = (B,)
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in G.__mro__], [k.__name__ for k in G.__bases__])
G.flip = 2
G.__bases__ = (A, B)
print([k.__name__ for k in G.__mro__], [k.__name__ for k in G.__bases__])
