# A metaclass N3 whose __setattr__ is type's, over a metaclass N whose __setattr__ and __delattr__
# are both object's: CPython refuses a write to a class of N3 with a TypeError, and the model stops
# with a gap.
class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class N3(N):
    __setattr__ = type.__setattr__
class Y3(metaclass=N3):
    pass
print("start")
try:
    Y3.b = 1
    print("written", Y3.b)
except TypeError as e:
    print("TypeError", e)
