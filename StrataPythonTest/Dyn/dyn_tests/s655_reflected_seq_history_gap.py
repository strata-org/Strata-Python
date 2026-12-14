# A list subclass whose __radd__ was set and then deleted: CPython's number slot stays generic, so
# it reads both classes through the metaclass's __getattr__. The class dicts no longer show it: a gap.
def radd(self, o):
    print("radd")
    return "radd"
class M(type):
    def __getattr__(cls, name):
        print("M.__getattr__", cls.__name__, name)
        if name == "__radd__":
            return radd
        raise AttributeError(name)
class L(list, metaclass=M):
    pass
L.__radd__ = radd
del L.__radd__
class R(L):
    pass
R.__radd__ = radd
print(L() + R())
