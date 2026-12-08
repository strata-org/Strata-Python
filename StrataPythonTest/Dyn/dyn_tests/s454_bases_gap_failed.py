# A write to the __bases__ of a class whose metaclass's own mro() raised stops with a gap.
keep = []
class M(type):
    def mro(cls):
        if cls.__name__ == "X":
            keep.append(cls)
            raise ValueError("no")
        return type.mro(cls)
class A: pass
class B: pass
try:
    class X(A, metaclass=M): pass
except ValueError as e:
    print("ValueError", e)
X = keep[0]
print("before")
try:
    X.__bases__ = (B,)
    print("written")
except Exception as e:
    print(type(e).__name__, e)
