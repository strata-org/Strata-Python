# object.__setattr__ on a class whose metaclass N has an MRO from its own metaclass's mro(), which
# only reorders N's bases: CPython raises a TypeError, and the model stops with a gap, which is a
# margin of its check.
class A(type):
    pass


class B(type):
    pass


class MM(type):
    def mro(cls):
        return [cls, B, A, type, object]


class N(A, B, metaclass=MM):
    pass


print([c.__name__ for c in N.__mro__])


class Y(metaclass=N):
    pass


try:
    object.__setattr__(Y, "a", 1)
    print("written")
except TypeError as e:
    print("TypeError", e)
