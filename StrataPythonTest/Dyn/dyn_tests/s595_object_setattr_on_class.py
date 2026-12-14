# A metaclass whose __setattr__ is object's: CPython refuses a write to a class of that metaclass
# with a TypeError, and the model stops with a gap.
class M(type):
    __setattr__ = object.__setattr__
class X(metaclass=M):
    pass
print("start")
try:
    X.a = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
