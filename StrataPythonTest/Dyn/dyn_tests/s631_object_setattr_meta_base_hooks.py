# A metaclass's base holds object's own __setattr__ and __delattr__, and the metaclass's own
# __setattr__ calls object.__setattr__: CPython writes the class's dict, and the model stops with
# a gap.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class N2(N):
    def __setattr__(cls, k, v):
        print("hook", k)
        object.__setattr__(cls, k, v)


class Y(metaclass=N2):
    pass


Y.b = 2
print("written", Y.__dict__["b"])
