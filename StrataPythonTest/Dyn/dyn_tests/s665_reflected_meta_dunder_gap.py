# A list subclass whose __add__ was set and then deleted, with a metaclass that has __radd__ too:
# CPython's number slot stays generic, and it reads L's __radd__ from the metaclass. The model
# doesn't read attributes from the metaclass here: a gap.
def f(self, o):
    return "f"
class M(type):
    def __radd__(cls, o):
        print("M.__radd__")
        return "M+"
class L(list, metaclass=M):
    pass
L.__add__ = f
del L.__add__
class R(L):
    def __radd__(self, o):
        print("R.__radd__")
        return "R+"
print(L([1]) + R([2]))
