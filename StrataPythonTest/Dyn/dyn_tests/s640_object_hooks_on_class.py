# A metaclass whose __setattr__ and __delattr__ are both object's: CPython writes the dict of a
# class of that metaclass without updating its type slots or its method cache, so a lookup of y.f
# that missed before the write may still miss after it. The program looks y.f up right before and
# right after that write, on one line, so that no other lookup can replace that entry in CPython's
# method cache, and CPython misses it both times. The model stops with a gap at the write of Y.f.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class Y(metaclass=N):
    pass
y = Y()
try:
    y.f
except AttributeError as e:
    print("AttributeError", e)
a = hasattr(y, "f"); Y.f = lambda self: "f"; b = hasattr(y, "f")
print(a, b)
