# A __bases__ write on a class whose metaclass Meta finds type's __setattr__ first, in MA, while X,
# later in Meta's MRO, holds object's. CPython writes with type's write, as the model does.
class X(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__
class MA(type):
    __setattr__ = type.__setattr__
    __delattr__ = type.__delattr__
class Meta(MA, X):
    pass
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
