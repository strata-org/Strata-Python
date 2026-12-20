# CPython's binary_op1 reads both classes' number slots before it calls a dunder. When the first
# dunder of a binary operator gives the other operand's class a Python dunder for that operator,
# CPython doesn't call it, and the model doesn't model the change yet: it stops with a gap.
class B:
    pass
class A:
    def __add__(self, o):
        print("A.__add__")
        B.__radd__ = lambda s, o: "B.__radd__ (new)"
        return NotImplemented
try:
    print(A() + B())
except TypeError as e:
    print("TypeError", e)
