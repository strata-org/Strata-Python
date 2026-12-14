# A metaclass Meta with a custom MRO, whose __setattr__ is type's and whose __delattr__ is its own
# function, over X, which holds object's __setattr__ and __delattr__: CPython's check of type's
# __setattr__ reaches X, whose slot is object's write, along Meta's bases, so it refuses the write
# with a TypeError. The model stops with a gap.
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class MB(type):
    pass
class MM(type):
    def mro(cls):
        r = type.mro(cls)
        if cls.__name__ == "Meta":
            return [r[0], r[2], r[1]] + r[3:]
        return r
class Meta(X, MB, metaclass=MM):
    __setattr__ = type.__setattr__
    def __delattr__(cls, n):
        print("Meta's __delattr__", n)
print([k.__name__ for k in Meta.__mro__])
class C(metaclass=Meta):
    pass
try:
    C.x = 1
    print("written", C.x)
except TypeError as e:
    print("TypeError", e)
