# An MRO conflict on a __bases__ write under a metaclass with its own __eq__ and object's __hash__:
# CPython's message puts the head classes into a dict, but their hashes differ, so it never runs
# that __eq__ and prints nothing from it. The model raises the same TypeError.
class M(type):
    def __eq__(cls, other):
        print("eq")
        return cls is other
    __hash__ = object.__hash__
class U(metaclass=M):
    foo = 1
class A(metaclass=M):
    pass
class B(A):
    pass
class K(U):
    pass
try:
    K.__bases__ = (A, B)
except TypeError as e:
    print("TypeError", e)
print(K.foo)
