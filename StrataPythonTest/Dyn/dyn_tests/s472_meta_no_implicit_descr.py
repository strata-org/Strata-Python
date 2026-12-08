# A subclass of type gets no __dict__ or __weakref__ descriptor from type.__new__, because type's
# instances already have both, so these lookups on a metaclass agree with CPython.
class M(type):
    pass
try:
    print(M.__weakref__)
except AttributeError as e:
    print("AttributeError", e)
try:
    del M.__weakref__
except AttributeError as e:
    print("AttributeError", e)
try:
    M.__dict__["__dict__"]
except KeyError as e:
    print("KeyError", e)
class A(metaclass=M):
    __weakref__ = 5
print(A.__weakref__)
