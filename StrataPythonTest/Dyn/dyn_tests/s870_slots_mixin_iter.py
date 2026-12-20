# __slots__ that is an instance of a subclass of list whose __iter__ comes from a mixin: CPython
# iterates it with the mixin's __iter__, which the model doesn't do yet: it stops with a gap.
class Mix:
    def __iter__(self):
        print("Mix.__iter__")
        return iter(["z"])
class L(Mix, list):
    pass
class C:
    __slots__ = L(["a"])
print(hasattr(C, "a"), hasattr(C, "z"))
