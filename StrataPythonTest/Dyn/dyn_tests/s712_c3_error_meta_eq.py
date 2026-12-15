# Test: a metaclass with __eq__ and no __hash__ makes its classes unhashable, so CPython can't
# build the message of an MRO conflict and raises "unhashable type" instead
class M(type):
    def __eq__(cls, other):
        return cls is other
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
