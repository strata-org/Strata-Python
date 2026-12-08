# Test: a deletion of __next__ in the __iter__ of the list that the metaclass's mro() returns, before
# CPython installs the MRO
class B:
    def __iter__(self):
        return self
    def __next__(self):
        return 5
class L(list):
    def __iter__(self):
        del self[0].__next__
        return list.__iter__(self)
class M(type):
    def mro(cls):
        cls.__next__ = None
        return L(type.mro(cls))
class C(B, metaclass=M):
    pass
try:
    print(next(C()))
except TypeError as e:
    print("TypeError", e)
