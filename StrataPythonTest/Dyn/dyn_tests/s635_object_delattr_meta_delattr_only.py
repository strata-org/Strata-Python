# object.__delattr__ on a class whose metaclass holds only object's own __delattr__: CPython raises a
# TypeError, since the metaclass keeps type's __setattr__, and the model stops with a gap, which is a
# margin of its check.
class N(type):
    __delattr__ = object.__delattr__


class Y(metaclass=N):
    a = 1


try:
    object.__delattr__(Y, "a")
    print("deleted")
except TypeError as e:
    print("TypeError", e)
