# Test: C's mro() makes a class D, and D's mro() deletes C's __next__ while C's mro() runs
class B:
    def __iter__(self): return self
    def __next__(self): return 5
outer = []
class M2(type):
    def mro(cls):
        del outer[0].__next__
        return type.mro(cls)
class M(type):
    def mro(cls):
        cls.__next__ = None
        outer.append(cls)
        class D(metaclass=M2): pass
        return type.mro(cls)
class C(B, metaclass=M): pass
try:
    print(next(C()))
except TypeError as e:
    print("TypeError", e)
