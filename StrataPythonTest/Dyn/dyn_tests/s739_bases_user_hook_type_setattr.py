# X holds object's own __setattr__ and __delattr__, and M's own __setattr__ calls type.__setattr__.
# CPython's hackcheck walks M's chain of tp_bases, finds X's slot, which is object's write, and
# refuses the call with a TypeError, so C keeps its bases. The model doesn't run the built-in
# type.__setattr__ yet, and stops with a gap.
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class M(X):
    def __setattr__(cls, n, v):
        type.__setattr__(cls, n, v)
class A: pass
class B: pass
class C(A, metaclass=M): pass
try:
    C.__bases__ = (B,)
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in C.__mro__])
