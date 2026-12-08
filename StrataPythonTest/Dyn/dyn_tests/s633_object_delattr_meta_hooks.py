# object.__delattr__ on a class whose metaclass holds object's own __setattr__ and __delattr__:
# CPython deletes from the class's dict, and the model stops with a gap.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class Y(metaclass=N):
    a = 1


object.__delattr__(Y, "a")
print("deleted", "a" in Y.__dict__)
