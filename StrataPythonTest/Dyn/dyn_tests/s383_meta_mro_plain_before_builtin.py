# Test: an mro() result that moves a plain class after a built-in base
class A:
    def f(self): return "A.f"
class M(type):
    def mro(cls):
        return (cls, int, A, object) if cls.__name__ == "C" else super().mro()
class C(A, int, metaclass=M): pass
c = C(5)
print(repr(c), c.f(), c + 1, [k.__name__ for k in C.__mro__])
