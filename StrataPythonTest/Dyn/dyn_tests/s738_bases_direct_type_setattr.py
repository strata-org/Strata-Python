# N holds object's own __setattr__ and __delattr__, so N's slot is object's write. CPython's
# type.__setattr__(C, "__bases__", (B,)) then refuses the call in its hackcheck with a TypeError,
# and C keeps its bases. The model doesn't run the built-in type.__setattr__ yet, and stops with a
# gap.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class A: pass
class B: pass
class C(A, metaclass=N): pass
try:
    type.__setattr__(C, "__bases__", (B,))
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in C.__mro__])
