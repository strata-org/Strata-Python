# __slots__ that is an instance of a subclass of list: CPython calls the subclass's __iter__, then
# its __len__ for a length hint. Without either of its own, or with list's own, its items are the
# slots; with an __iter__ of its own, the model stops with a gap.
class L(list):
    pass
class C:
    __slots__ = L(["x"])
print(hasattr(C, "x"))
class L2(list):
    __iter__ = list.__iter__
class D:
    __slots__ = L2(["y"])
print(hasattr(D, "y"))
class L3(list):
    def __iter__(self):
        print("L3.__iter__")
        return iter(["a", "b"])
class E:
    __slots__ = L3(["z"])
print(hasattr(E, "a"), hasattr(E, "z"))
