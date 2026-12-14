# A class that isn't a metaclass and whose __delattr__ is type's: CPython refuses a deletion from
# its instance with a TypeError, and the model stops with a gap.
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
