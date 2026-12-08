# Test: a deletion of the class body's __next__ while the metaclass's mro() runs, after which CPython's
# class still has a __next__
class M(type):
    def mro(cls):
        del cls.__next__
        return type.mro(cls)
class C(metaclass=M):
    def __next__(self):
        return 1
print(hasattr(C(), '__next__'))
