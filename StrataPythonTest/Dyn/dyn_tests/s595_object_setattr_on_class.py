# A metaclass whose __setattr__ is object's: CPython refuses a write to a class of that metaclass
# with a TypeError, but the model writes (a known bug, docs/PythonToDyn.md §13.5).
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
