# Test: an MRO conflict whose heads' metaclass takes int's __hash__, which raises on a class
class M(type):
    __hash__ = int.__hash__
class A(metaclass=M):
    pass
class B(A):
    pass
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
