# A read of a class's __weakref__ stops with a gap when a base of its metaclass is a user class that
# isn't a subclass of type: CPython finds the __weakref__ descriptor that type.__new__ put in that
# base's namespace, which the model's namespace doesn't hold.
class Mixin:
    pass
class M(Mixin, type):
    pass
class A(metaclass=M):
    __weakref__ = 5
print(A.__weakref__ is None, type(A.__weakref__).__name__)
