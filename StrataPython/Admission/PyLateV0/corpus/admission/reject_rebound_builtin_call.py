"""`use-before-def`: a call of a rebound builtin's name reaches a later def.

`repr` holds `f`, which calls `g` before `g` is bound, so CPython raises NameError.
"""
def f(x: int) -> int:
    return g(x)


repr = f
y = repr(1)


def g(x: int) -> int:
    return x
