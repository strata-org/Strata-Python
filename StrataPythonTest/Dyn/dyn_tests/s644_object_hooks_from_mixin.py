# A metaclass that takes object's __setattr__ and __delattr__ from a base that isn't a metaclass:
# CPython writes the dict of a class of that metaclass without updating its type slots or its method
# cache, so a lookup of x4.f that missed before the write may still miss after it. The program looks
# x4.f up right before and right after that write, on one line, so that no other lookup can replace
# that entry in CPython's method cache, and CPython misses it both times. The model stops with a gap
# at the write of X4.f.
class Mixin:
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class M4(Mixin, type):
    pass
class X4(metaclass=M4):
    pass
x4 = X4()
try:
    x4.f
except AttributeError as e:
    print("AttributeError", e)
a = hasattr(x4, "f"); X4.f = lambda self: "f"; b = hasattr(x4, "f")
print(a, b)
