# A read in a class's own body of a name that the class binds may get the module's binding, as
# CPython 3.12 reads a class body's names: the default writes x into the module's class K before C
# binds K by a def, so the rigid-shapes rule rejects it, as in control.py, where the method has
# another name.
class K:
    pass


class C:
    def m(self, d=setattr(K, "x", 1)) -> None:
        pass

    def K(self) -> int:
        return 7


print(hasattr(K, "x"))
