# A wrong result of setAttr's write through a metaclass that holds object's own __setattr__ and
# __delattr__ (docs/PythonToDyn.md §13.5). After "del Y.__setattr__" through N, CPython's type slot
# of Y is unchanged, so CPython's object.__setattr__ writes to Z, but the model raises TypeError.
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
