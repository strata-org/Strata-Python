# A bound super object as a metaclass's mro entry after an install: binding it gives the object itself.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


a = A()
sup = super(A, a)


class Meta(type):
    def mro(cls):
        print("mro of", cls.__name__)
        Meta.mro = sup
        return type.mro(cls)


class C(metaclass=Meta):
    pass


print(C.__mro__)
print(Meta.__dict__["mro"] is sup)
