# CPython 3.12's compiler puts True in place of every read of `__debug__` before it builds its
# symbol table, so a read of `__debug__` captures no variable, even where an enclosing function
# binds the name in an annotation that it never evaluates, and isn't a use before a `global`.
def h():
    x: (__debug__ := 1)
    y: [(__debug__ := 0) for _ in ()]
    def g():
        return __debug__
    return g


def k():
    x: (__debug__ := 1)
    def g():
        nonlocal __debug__
        return __debug__
    return g


def m():
    r = __debug__
    global __debug__
    return r


print(h()(), h().__closure__ is None, k()(), len(k().__closure__), m())
