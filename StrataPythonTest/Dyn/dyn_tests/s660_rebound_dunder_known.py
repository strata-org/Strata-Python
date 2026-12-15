# CPython's binary_op1 reads both classes' number slots before it calls a dunder, but the model
# looks up the second dunder only after the first one has run. When the first dunder of a binary
# operator gives the other operand's class a Python dunder for that operator, and that class's
# number slot was empty or built-in, the model calls the new dunder, and CPython doesn't: a known
# bug.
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
class I(int):
    pass
class J(I):
    def __radd__(self, o):
        print("J.__radd__")
        I.__add__ = lambda s, o: "I.__add__ (new)"
        return NotImplemented
print(I(1) + J(2))
