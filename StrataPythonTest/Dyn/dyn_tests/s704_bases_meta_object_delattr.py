# The metaclass holds object's own __delattr__, so CPython's del K.__bases__ runs
# object.__delattr__ on the class K, whose hackcheck raises its own TypeError, not type's "cannot
# delete '__bases__'". The model's setAttr takes the deletion to type's own write, so the model
# stops with a gap there.
class MD(type):
    __delattr__ = object.__delattr__
class U(metaclass=MD):
    pass
class K(U, metaclass=MD):
    pass
try:
    del K.__bases__
except TypeError as e:
    print("TypeError", e)
print([c.__name__ for c in K.__mro__])
