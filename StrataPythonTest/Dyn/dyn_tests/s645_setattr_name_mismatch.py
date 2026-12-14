# A __setattr__ that is object's __delattr__, and a __delattr__ that is object's __setattr__, on a
# class and on a metaclass: each write or deletion calls the hook that the class names, which
# raises a TypeError for its number of arguments, as in CPython.
class K:
    __setattr__ = object.__delattr__
    __delattr__ = object.__setattr__
k = K()
try:
    k.x = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
try:
    del k.x
    print("deleted")
except TypeError as e:
    print("TypeError", e)
class M(type):
    __setattr__ = object.__delattr__
class X(metaclass=M):
    pass
try:
    X.a = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
