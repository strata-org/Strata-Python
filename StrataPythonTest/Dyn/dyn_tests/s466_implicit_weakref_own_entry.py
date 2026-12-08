# A class's own __weakref__ entry stays what CPython finds, since type.__new__ doesn't replace it:
# the reads and the write agree with CPython.
class A:
    __weakref__ = 5
print(A().__weakref__, A.__weakref__)
a = A()
a.__weakref__ = 1
print(a.__weakref__)
