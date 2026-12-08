# The metaclass holds object's own __setattr__, so CPython's K.__bases__ = (V,) runs
# object.__setattr__ on the class K, whose hackcheck raises TypeError, and K keeps its bases. The
# model's setAttr takes the write to type's own write, so the model stops with a gap there.
class MU(type):
    __setattr__ = object.__setattr__
class U(metaclass=MU):
    pass
class V(metaclass=MU):
    pass
class K(U, metaclass=MU):
    pass
try:
    K.__bases__ = (V,)
except TypeError as e:
    print("TypeError", e)
print([c.__name__ for c in K.__mro__])
