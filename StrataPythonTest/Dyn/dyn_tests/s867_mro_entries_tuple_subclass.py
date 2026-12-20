# __mro_entries__ that returns an instance of a subclass of tuple: CPython takes its items with the
# subclass's __iter__. Without an __iter__ of its own, or with tuple's own, its items are the bases;
# with an __iter__ of its own, the model stops with a gap.
class B:
    pass
class T(tuple):
    def __len__(self):
        print("T.__len__")
        return 0
class U(tuple):
    __iter__ = tuple.__iter__
class E:
    def __init__(self, cls):
        self.cls = cls
    def __mro_entries__(self, bases):
        return self.cls((B,))
class C(E(T)):
    pass
print(C.__bases__, type(C.__bases__).__name__)
class D(E(U)):
    pass
print(D.__bases__)
class V(tuple):
    def __iter__(self):
        print("V.__iter__")
        return iter((int,))
class F(E(V)):
    pass
print(F.__bases__)
