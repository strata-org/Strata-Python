# A read of a class's __weakref__ stops with a gap when its metaclass's namespace holds a plain
# __weakref__ entry: type.__new__ puts a __weakref__ descriptor in the class's namespace, which CPython
# finds before the metaclass's entry and the model's namespace doesn't hold.
class M(type):
    __weakref__ = 3
class A(metaclass=M):
    pass
print(A.__weakref__ == 3)
