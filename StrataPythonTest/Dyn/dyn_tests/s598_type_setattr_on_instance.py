# A class that isn't a metaclass and whose __setattr__ is type's: CPython refuses a write to its
# instance with a TypeError, but the model writes (a known bug, docs/PythonToDyn.md §13.5).
class K:
    __setattr__ = type.__setattr__
k = K()
print("start")
try:
    k.x = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
