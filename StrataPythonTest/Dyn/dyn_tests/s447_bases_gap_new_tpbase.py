# A write that keeps a class's first __new__ (object.__new__, held by a user class) but changes the
# __new__ that its new best base gives stops with a gap (CPython keeps the class's old tp_new).
class S:
    __slots__ = ('a',)
class P:
    def __new__(cls, *args):
        return super().__new__(cls)
class B(S, P): pass
class B2(S): pass
class D:
    __new__ = object.__new__
class C(D, B):
    def __init__(self, x):
        self.x = x
print([k.__name__ for k in C.__mro__])
try:
    print(C(1).x)
except TypeError as e:
    print("TypeError:", e)
C.__bases__ = (D, B2)
print([k.__name__ for k in C.__mro__])
try:
    print(C(1).x)
except TypeError as e:
    print("TypeError:", e)
class C2(D, B2):
    def __init__(self, x):
        self.x = x
print(C2(1).x)
