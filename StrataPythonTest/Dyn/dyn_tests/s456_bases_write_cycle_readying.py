# A write C.__bases__ = (X,) inside the mro() of X, a new subclass of C, causes an inheritance
# cycle.
class M(type):
    def mro(cls):
        if cls.__name__ == "X":
            try:
                C.__bases__ = (cls,)
            except TypeError as e:
                print("TypeError", e)
        return type.mro(cls)
class A: pass
class C(A, metaclass=M): pass
class X(C): pass
print([k.__name__ for k in X.__mro__], [k.__name__ for k in C.__mro__])
