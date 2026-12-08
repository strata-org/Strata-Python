# An empty super object as a metaclass's mro entry after an install: binding it may run code, so the model stops with a gap.
e = super.__new__(super)


class Meta(type):
    def mro(cls):
        print("mro of", cls.__name__)
        Meta.mro = e
        return type.mro(cls)


try:
    class C(metaclass=Meta):
        pass
    print(C.__mro__)
except TypeError as x:
    print("TypeError", x)
