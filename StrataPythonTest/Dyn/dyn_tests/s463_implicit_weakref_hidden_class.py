# A read of a class's __weakref__ stops with a gap when a plain __weakref__ entry of a base comes after
# the class, whose implicit __weakref__ descriptor CPython finds first.
class A:
    __slots__ = ()
    __weakref__ = 5
class B(A):
    pass
print(B.__weakref__ == 5)
