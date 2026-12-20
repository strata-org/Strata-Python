# __slots__ that is an instance of a subclass of tuple: with tuple's own __iter__ and __len__, its
# items are the slots; with a __len__ of its own, which CPython calls for a length hint, the model
# stops with a gap.
class P(tuple):
    pass
class C:
    __slots__ = P(("a", "b"))
print(hasattr(C, "a"), hasattr(C, "b"))
c = C()
c.a = 1
print(c.a)
class T(tuple):
    def __len__(self):
        print("T.__len__")
        return 1
class D:
    __slots__ = T(("p", "q"))
print(hasattr(D, "p"), hasattr(D, "q"))
