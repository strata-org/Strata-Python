# Writes to classes whose metaclass has a custom MRO, from its own metaclass's mro(). CPython writes
# each of them with type's write, as the model does: Meta's lookups find type's __setattr__ and
# __delattr__; Meta2's MRO puts type before X, which holds object's; and Meta3's lookups find type's
# __setattr__ and Meta3's own __delattr__, a function that del C3.x calls.
class MM(type):
    def mro(cls):
        r = type.mro(cls)
        if cls.__name__ in ("Meta", "Meta3"):
            return [r[0], r[2], r[1]] + r[3:]
        if cls.__name__ == "Meta2":
            return [cls, type, X, object]
        return r
class MA(type):
    pass
class MB(type):
    pass
class Meta(MA, MB, metaclass=MM):
    pass
print([k.__name__ for k in Meta.__mro__])
class C(metaclass=Meta):
    pass
C.x = 1
print(C.x)
C.x = 2
print(C.x)
del C.x
print(hasattr(C, "x"))
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class Meta2(X, metaclass=MM):
    pass
print([k.__name__ for k in Meta2.__mro__])
class C2(metaclass=Meta2):
    pass
C2.x = 1
print(C2.x)
del C2.x
print(hasattr(C2, "x"))
C2.__init__ = lambda self: print("C2's new __init__")
C2()
class Meta3(MA, MB, metaclass=MM):
    def __delattr__(cls, n):
        print("Meta3's __delattr__", n)
print([k.__name__ for k in Meta3.__mro__])
class C3(metaclass=Meta3):
    pass
C3.x = 1
print(C3.x)
del C3.x
print(C3.x)
