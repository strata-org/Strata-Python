# A read of a class's __dict__ stops with a gap when its metaclass's namespace holds a plain __dict__
# entry: type.__new__ puts a __dict__ descriptor in the class's namespace, which CPython finds before
# the metaclass's entry and the model's namespace doesn't hold.
class M(type):
    __dict__ = 3
class A(metaclass=M):
    pass
print(A.__dict__ == 3)
