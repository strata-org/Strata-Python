# A metaclass N3 whose __delattr__ is type's, over a metaclass N whose __setattr__ and __delattr__
# are both object's: CPython refuses a deletion from a class of N3 with a TypeError, and the model
# stops with a gap.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class N3(N):
    __delattr__ = type.__delattr__
class Y3(metaclass=N3):
    a = 1
print("start")
try:
    del Y3.a
    print("deleted")
except TypeError as e:
    print("TypeError", e)
