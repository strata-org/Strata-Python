# object.__setattr__ on a class: a TypeError when the metaclass writes by type's own write; a gap
# when the metaclass holds object's own __setattr__ and __delattr__, where CPython writes the
# class's dict.
class P(type):
    pass


class Z(metaclass=P):
    pass


try:
    object.__setattr__(Z, "a", 1)
    print("written")
except TypeError as e:
    print("TypeError", e)


class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class Y(metaclass=N):
    pass


object.__setattr__(Y, "a", 1)
print("written", Y.__dict__["a"])
