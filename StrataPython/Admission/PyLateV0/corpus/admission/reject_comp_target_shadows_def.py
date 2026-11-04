"""`use-before-def`: a comprehension variable named like a def hides an indirect call.

Inside the comprehension, `g` holds `k`, which calls a later def, so CPython raises NameError.
"""
def k() -> int:
    return later()


def g() -> int:
    return 1


fs = [k]
rs = [g() for g in fs]


def later() -> int:
    return 1
