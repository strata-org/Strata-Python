# CPython's binary_op1 reads both classes' number slots before it calls a dunder. Here the
# reflected dunder of the right operand gives the left operand's class a new __add__: CPython calls
# int's slot, which it read first, but the model doesn't model the change yet: it stops with a gap.
# Before it, a dunder that changes only an instance attribute agrees.
class B:
    def __radd__(self, o):
        return "B.__radd__"
class A:
    def __add__(self, o):
        o.seen = True
        return NotImplemented
print(A() + B())
class I(int):
    pass
class J(I):
    def __radd__(self, o):
        print("J.__radd__")
        I.__add__ = lambda s, o: "I.__add__ (new)"
        return NotImplemented
print(I(1) + J(2))
