# The forward dunder of a binary operator is a descriptor whose __get__ gives the right operand's
# class a reflected dunder: CPython read that class's empty slot before, and raises TypeError; the
# model doesn't model the change yet: it stops with a gap.
class D:
    def __get__(self, obj, cls):
        print("D.__get__")
        B.__radd__ = lambda s, o: "B.__radd__ (new)"
        return lambda o: NotImplemented
class A:
    __add__ = D()
class B:
    pass
try:
    print(A() + B())
except TypeError as e:
    print("TypeError", e)
