# A new base whose metaclass's own mro() raised, and whose chain of bases holds the class, causes
# an inheritance cycle.
keep = []
class M(type):
    def mro(cls):
        if cls.__name__ == "X":
            keep.append(cls)
            raise ValueError("no")
        return type.mro(cls)
class A: pass
class C(A, metaclass=M): pass
try:
    class X(C): pass
except ValueError as e:
    print("ValueError", e)
X = keep[0]
try:
    C.__bases__ = (X,)
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in C.__mro__])
