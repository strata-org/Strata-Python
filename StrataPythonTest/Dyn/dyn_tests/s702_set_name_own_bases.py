# A __set_name__ that writes the new class's own __bases__ runs before type.__new__ calls the
# parent's __init_subclass__, which super(C, C) looks up along the class's MRO as it is then: C gets
# X's hook, and E, which starts under X, gets none.
class X:
    def __init_subclass__(cls):
        print("X hook", cls.__name__)
class Y:
    pass
class ToX:
    def __set_name__(self, owner, name):
        owner.__bases__ = (X,)
class ToY:
    def __set_name__(self, owner, name):
        owner.__bases__ = (Y,)
class C(Y):
    d = ToX()
print([k.__name__ for k in C.__mro__])
class E(X):
    d = ToY()
print([k.__name__ for k in E.__mro__])
