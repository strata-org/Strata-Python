# MM's mro() puts object before type in X's MRO, and CPython accepts that MRO. X's lookups then
# find object's own hooks in object's namespace, so X's slot is object's write. Meta's __setattr__
# is type's, and CPython's hackcheck finds X's slot on Meta's chain of tp_bases and refuses the
# write C.x = 1 with a TypeError. The model doesn't follow an mro() result that reorders built-in
# types, and stops with a gap there, before the write.
class MM(type):
    def mro(cls):
        if cls.__name__ == "X":
            return [cls, object, type]
        return type.mro(cls)
class X(type, metaclass=MM):
    pass
print([k.__name__ for k in X.__mro__])
class Meta(X):
    __setattr__ = type.__setattr__
    def __delattr__(cls, n):
        print("Meta's __delattr__", n)
class C(metaclass=Meta):
    pass
try:
    C.x = 1
    print("written")
except TypeError as e:
    print("TypeError", e)
