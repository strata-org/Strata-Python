# A metaclass Meta over MA, which holds type's __setattr__ and __delattr__, and over X, which holds
# object's: Meta's lookups find MA's, so CPython writes and deletes an attribute of a class of Meta
# with type's write, as the model does.
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class MA(type):
    __setattr__ = type.__setattr__
    __delattr__ = type.__delattr__
class Meta(MA, X):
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
