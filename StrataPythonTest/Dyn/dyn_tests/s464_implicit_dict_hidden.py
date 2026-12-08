# A read of an instance's __dict__ stops with a gap when a plain __dict__ entry of a base comes after a
# subclass, whose implicit __dict__ descriptor CPython finds first.
class A:
    __slots__ = ()
    __dict__ = 5
class B(A):
    pass
print(B().__dict__)
