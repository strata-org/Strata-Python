# A write after which a class's first __new__ is object.__new__ held by a user class, where it was a
# Python function, stops with a gap (CPython keeps the class's old tp_new).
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
