# Test: a metaclass's own mro() for bases that have no C3 order
class X:
    pass
class Y(X):
    pass
class Meta(type):
    def mro(cls):
        return (cls, Y, X, object)
print("before")
class C(X, Y, metaclass=Meta):
    pass
print([k.__name__ for k in C.__mro__])
