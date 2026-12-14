# "Y.__init__ = f" through N leaves CPython's type slot of Y unchanged, so CPython's Y()
# doesn't call f. The model stops with a gap at that write, which goes through object's
# __setattr__ on a class.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class Y(metaclass=N):
    pass


def f(self):
    print("f runs")


Y.__init__ = f
Y()
print("done")
