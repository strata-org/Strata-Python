# super().__weakref__ stops with a gap when a plain __weakref__ entry of a base comes after a class
# that the lookup passes, whose implicit __weakref__ descriptor CPython finds first.
class A:
    __slots__ = ()
    __weakref__ = 5
class B(A):
    pass
class C(B):
    pass
print(super(C, C()).__weakref__)
