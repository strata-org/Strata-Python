# Test: a deletion of a finished base's __next__ while the metaclass's mro() runs, which ends as on a
# finished class
class B:
    def __iter__(self): return self
    def __next__(self): return 5
class M(type):
    def mro(cls):
        del B.__next__
        return type.mro(cls)
class C(B, metaclass=M): pass
print(hasattr(C(), '__next__'), hasattr(B(), '__next__'))
try:
    print(next(C()))
except TypeError as e:
    print("TypeError", e)
