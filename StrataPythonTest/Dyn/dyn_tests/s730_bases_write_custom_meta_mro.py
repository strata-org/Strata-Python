# A __bases__ write on a class whose metaclass has a custom MRO, which reorders MA and MB. Meta's
# lookups of __setattr__ and __delattr__ find type's own, so CPython writes with type's write, as the
# model does.
class MM(type):
    def mro(cls):
        r = type.mro(cls)
        if cls.__name__ == "Meta":
            return [r[0], r[2], r[1]] + r[3:]
        return r
class MA(type):
    pass
class MB(type):
    pass
class Meta(MA, MB, metaclass=MM):
    pass
print([k.__name__ for k in Meta.__mro__])
class A:
    x = 1
class B:
    x = 2
class C(A, metaclass=Meta):
    pass
class D(C):
    pass
print(D.x)
C.__bases__ = (B,)
print(D.x, [k.__name__ for k in D.__mro__])
