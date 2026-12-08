# Test: a deletion of a __next__ that the class doesn't have while the metaclass's mro() runs
class M(type):
    def mro(cls):
        try:
            del cls.__next__
        except AttributeError as e:
            print("AttributeError", e)
        return type.mro(cls)
class C(metaclass=M):
    pass
print(hasattr(C(), '__next__'))
