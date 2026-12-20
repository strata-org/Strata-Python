# Binary operators whose dunders change a class, where CPython reads the change late, as the model
# does: the sequence slot after both dunders, a dunder found by a descriptor's __get__ during its
# own call, an __index__ for a repetition, and method_is_overloaded's reads of a subclass.
def t(f):
    try:
        print(f())
    except TypeError as e:
        print("TypeError", e)
class L(list):
    pass
class B1:
    def __radd__(self, o):
        print("B1.__radd__")
        L.__add__ = lambda s, o: "L.__add__ (new)"
        return NotImplemented
t(lambda: L([1]) + B1())
class D:
    def __get__(self, obj, cls):
        print("D.__get__", obj is None)
        A2.__add__ = lambda s, o: "A2.__add__ (new)"
        return lambda o: NotImplemented
class A2:
    def __add__(self, o):
        print("A2.__add__")
        return NotImplemented
class B2:
    __radd__ = D()
t(lambda: A2() + B2())
class B3:
    def __rmul__(self, o):
        print("B3.__rmul__")
        B3.__index__ = lambda s: 2
        return NotImplemented
t(lambda: [1] * B3())
class E:
    def __init__(self, tag):
        self.tag = tag
    def __ne__(self, o):
        print("E.__ne__", self.tag, o.tag)
        return True
    def __call__(self, o):
        return "E.call " + self.tag
class D4:
    def __init__(self, tag):
        self.tag = tag
    def __get__(self, obj, cls):
        print("D4.__get__", self.tag, obj is None)
        return E(self.tag)
class A4:
    def __add__(self, o):
        print("A4.__add__")
        return NotImplemented
    __radd__ = D4("A4")
class B4(A4):
    __radd__ = D4("B4")
t(lambda: A4() + B4())
