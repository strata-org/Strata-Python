# Test: an mro() result that puts object before a plain class
class A:
    def __init__(self, x): self.x = x
    def __str__(self): return "A-str"
    def f(self): return "A.f"
class M(type):
    def mro(cls):
        return (cls, object, A) if cls.__name__ == "C" else super().mro()
class C(A, metaclass=M): pass
print([k.__name__ for k in C.__mro__])
try:
    C(1)
except TypeError as e:
    print("C(1):", e)
c = C()
print(C.__str__ is object.__str__, c.f())
