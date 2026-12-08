# Test: a write of __next__ and a write and deletion of __len__ while the metaclass's mro() runs, which
# end as on a finished class
class B:
    def __len__(self):
        return 3
class M(type):
    def mro(cls):
        cls.__next__ = lambda self: 7
        cls.__len__ = None
        del cls.__len__
        return type.mro(cls)
class C(B, metaclass=M):
    pass
print(next(C()), len(C()))
