# isinstance through a __class__ property that gives a class R whose mro() raised at its creation:
# CPython follows R's chain of bases, and Dyn stops with a gap.
keep = []
class M(type):
    def mro(cls):
        if cls.__name__ == "R":
            keep.append(cls)
            raise ValueError("no")
        return type.mro(cls)
class K(metaclass=M): pass
try:
    class R(K): pass
except ValueError:
    pass
R = keep[0]
class X:
    @property
    def __class__(self):
        return R
print(isinstance(X(), K))
print(isinstance(X(), int))
