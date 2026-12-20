# The first dunder of a binary operator gives a base of the right operand's class a reflected
# dunder: CPython read the class's empty slot before, and raises TypeError; the model doesn't model
# the change yet: it stops with a gap.
class P:
    pass
class B(P):
    pass
class A:
    def __add__(self, o):
        print("A.__add__")
        P.__radd__ = lambda s, o: "P.__radd__ (new)"
        return NotImplemented
try:
    print(A() + B())
except TypeError as e:
    print("TypeError", e)
