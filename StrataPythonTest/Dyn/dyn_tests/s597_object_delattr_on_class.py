# A metaclass whose __delattr__ is object's: CPython refuses a deletion from a class of that
# metaclass with a TypeError, but the model deletes (a known bug, docs/PythonToDyn.md §13.5).
class M(type):
    __delattr__ = object.__delattr__
class X(metaclass=M):
    a = 1
print("start")
try:
    del X.a
    print("deleted")
except TypeError as e:
    print("TypeError", e)
