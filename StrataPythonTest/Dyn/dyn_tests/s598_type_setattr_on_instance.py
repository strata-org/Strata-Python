# A class that isn't a metaclass and whose __setattr__ is type's: CPython refuses a write to its
# instance with a TypeError, and the model stops with a gap.
class K:
    __setattr__ = type.__setattr__
k = K()
print("start")
try:
    k.x = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
