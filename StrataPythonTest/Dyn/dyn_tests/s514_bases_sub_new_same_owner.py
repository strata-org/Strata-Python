# C's first __new__ is D's object.__new__ before and after a write that changes C's tp_base, and
# CPython keeps C's old tp_new, which its old tp_base gave. Dyn stops with a gap at the write.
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
