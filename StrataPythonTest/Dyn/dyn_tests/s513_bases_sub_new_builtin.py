# After K's base moves from B to A, whose __new__ is object.__new__, CPython keeps K's old tp_new,
# which calls object.__new__ with K(1)'s argument and raises. Dyn stops with a gap at the write.
class A:
    __new__ = object.__new__
class B:
    def __new__(cls, *args):
        return super().__new__(cls)
class K(B):
    def __init__(self, x):
        self.x = x
print(K(1).x)
K.__bases__ = (A,)
print([c.__name__ for c in K.__mro__])
try:
    print(K(1).x)
except TypeError as e:
    print("TypeError:", e)
class K2(A):
    def __init__(self, x):
        self.x = x
print(K2(1).x)
