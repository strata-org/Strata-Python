"""`duplicate-def`: a def's name bound again at module level.

CPython calls whatever the name holds when the call runs: here `f()` in `g` raises
TypeError. The analysis keeps the def.
"""
def f() -> int:
    return 1


def g() -> int:
    return f()


f = 2
x = g()
