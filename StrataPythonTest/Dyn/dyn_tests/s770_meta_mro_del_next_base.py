# Test: a deletion of __next__ while the metaclass's mro() runs, where CPython's class then has its own
# __next__ slot wrapper that hides the base's __next__
class B:
    n = 0
    def __iter__(self):
        return self
    def __next__(self):
        B.n += 1
        if B.n > 2:
            raise StopIteration
        return B.n
class M(type):
    def mro(cls):
        cls.__next__ = None
        del cls.__next__
        return type.mro(cls)
class C(B, metaclass=M):
    pass
try:
    for v in C():
        print(v)
    print("done")
except TypeError as e:
    print("TypeError", e)
