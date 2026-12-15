# Test: an MRO conflict whose heads' metaclass takes another name's descriptor of object as its
# __hash__, so the heads' hashes are equal and CPython runs the metaclass's __eq__
class M(type):
    __hash__ = object.__sizeof__
    def __eq__(cls, other):
        print("eq")
        return cls is other
class A(metaclass=M):
    pass
class B(A):
    pass
print(M.__dict__["__hash__"] is object.__sizeof__)
try:
    class K(A, B):
        pass
except TypeError as e:
    print("TypeError", e)
