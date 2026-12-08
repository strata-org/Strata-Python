# A wrong result of setAttr's write through a metaclass that holds object's own __setattr__ and
# __delattr__ (docs/PythonToDyn.md §13.5). "Y.__init__ = f" through N leaves CPython's type slot of
# Y unchanged, so CPython's Y() doesn't call f, but the model's Y() calls it.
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
