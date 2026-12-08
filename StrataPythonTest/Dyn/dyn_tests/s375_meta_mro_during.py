# Test: what a class shows while its metaclass's mro() runs
seen = []
def look(label, f):
    try:
        seen.append((label, f()))
    except Exception as e:
        seen.append((label, type(e).__name__, str(e)))
class P: pass
class Q: pass
class A(P, Q):
    x = 1
    def f(self): return "A.f"
class B: pass
class Meta(type):
    "meta doc"
    def mro(cls):
        if cls.__name__ == "C":
            look("name", lambda: cls.__name__)
            look("qualname", lambda: cls.__qualname__)
            look("bases", lambda: [b.__name__ for b in cls.__bases__])
            look("mro is None", lambda: cls.__mro__ is None)
            look("doc", lambda: cls.__doc__)
            look("module", lambda: cls.__module__)
            look("sub A", lambda: issubclass(cls, A))
            look("sub P", lambda: issubclass(cls, P))
            look("sub Q", lambda: issubclass(cls, Q))
            look("sub B", lambda: issubclass(cls, B))
            look("sub object", lambda: issubclass(cls, object))
            look("x", lambda: cls.x)
            look("f", lambda: cls.f)
            look("y", lambda: cls.y)
            look("mro bound", lambda: cls.mro.__name__)
            look("type.mro", lambda: [k.__name__ for k in type.mro(cls)])
        return super().mro()
class C(A, B, metaclass=Meta):
    __slots__ = ("s",)
    y = 2
for s in seen:
    print(s)
print("after", issubclass(C, Q), issubclass(C, B), C.__mro__ is None, type(C.__dict__["s"]).__name__)
seen2 = []
class EG(ExceptionGroup, metaclass=Meta):
    pass
class Meta2(type):
    def mro(cls):
        seen2.append((issubclass(cls, Exception), issubclass(cls, BaseExceptionGroup)))
        return super().mro()
class EG2(ExceptionGroup, metaclass=Meta2):
    pass
print(seen2, issubclass(EG2, Exception))
