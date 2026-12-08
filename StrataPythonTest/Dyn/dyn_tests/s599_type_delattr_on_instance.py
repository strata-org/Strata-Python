# A class that isn't a metaclass and whose __delattr__ is type's: CPython refuses a deletion from
# its instance with a TypeError, but the model deletes (a known bug, docs/PythonToDyn.md §13.5).
class K:
    __delattr__ = type.__delattr__
k = K()
k.x = 1
print("start")
try:
    del k.x
    print("deleted")
except TypeError as e:
    print("TypeError", e)
