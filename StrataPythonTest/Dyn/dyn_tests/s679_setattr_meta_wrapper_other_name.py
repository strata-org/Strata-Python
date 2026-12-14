# A metaclass M whose __delattr__ is type's __setattr__, over X, which holds object's __setattr__
# and __delattr__: M's slot isn't type's own write, so CPython's check of type's __setattr__
# reaches X, whose slot is object's write, and refuses the write with a TypeError. The model stops
# with a gap.
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class M(X):
    __setattr__ = type.__setattr__
    __delattr__ = type.__setattr__
class C(metaclass=M):
    pass
print("start")
try:
    C.x = 1
    print("written", C.x)
except TypeError as e:
    print("TypeError", e)
