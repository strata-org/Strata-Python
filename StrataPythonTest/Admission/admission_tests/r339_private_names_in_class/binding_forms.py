# One method per way that code inside class C binds a private name, which CPython renames to
# _C__x: the pass rejects each.

class C:
    def m1(self, __p: int) -> int:
        return 1

    def m2(self) -> int:
        f = lambda __q: 1
        return f(1)

    def m3(self) -> int:
        def __inner() -> int:
            return 1
        return 1

    def m4(self) -> int:
        import math as __mm
        return 1

    def m5(self) -> int:
        from math import sqrt as __sq
        return 1

    def m6(self) -> int:
        from math import __name__
        return 1

    def m7(self) -> int:
        try:
            pass
        except ValueError as __e:
            pass
        return 1

    def m8(self) -> int:
        __d = 1
        del __d
        return 1

    def m9(self) -> int:
        global __g
        return 1

    def m10(self) -> int:
        def _C__spelled() -> int:
            return 1
        return 1

    def m11(self, *__a: int, **__k: int) -> int:
        return 1

    def m12(self, *, __kw: int = 1) -> int:
        return 1

    def m13(self) -> int:
        for __i in [1]:
            pass
        with open("f") as __fh:
            pass
        return [__j for __j in [1]][0]

    def m14(self) -> int:
        import __mod_x.sub
        return 1
