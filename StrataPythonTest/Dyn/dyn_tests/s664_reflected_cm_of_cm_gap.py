# A list subclass whose __add__ was set and then deleted, and a subclass of it whose __radd__ is a
# classmethod of a classmethod: CPython's number slot stays generic and calls it, but the model
# doesn't check that reading it runs no user code: a gap.
def f(self, o):
    return "f"
class L(list):
    pass
L.__add__ = f
del L.__add__
def cmf(cls, o):
    print("cmf", cls.__name__)
    return "CM"
class R(L):
    __radd__ = classmethod(classmethod(cmf))
print(L([1]) + R([2]))
