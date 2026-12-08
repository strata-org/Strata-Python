# A read of an instance's __weakref__ stops with a gap when a plain __weakref__ entry of a base comes
# after a subclass: type.__new__ puts a __weakref__ descriptor in the subclass's namespace, which
# CPython finds first and the model's namespace doesn't hold.
class A:
    __slots__ = ()
    __weakref__ = 5
class B(A):
    pass
print(B().__weakref__)
