# "del Y.__setattr__" through N leaves CPython's type slot of Y unchanged, so CPython's
# object.__setattr__ writes Z's dict. The model stops with a gap at that deletion, which goes
# through object's __delattr__ on a class.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class Y(type, metaclass=N):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class Z(metaclass=Y):
    pass


del Y.__setattr__
del Y.__delattr__
try:
    object.__setattr__(Z, "a", 1)
    print("written", Z.__dict__["a"])
except TypeError as e:
    print("TypeError", e)
