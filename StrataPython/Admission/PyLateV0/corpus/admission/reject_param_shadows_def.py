"""`use-before-def`: a parameter named like a def hides an indirect call.

`run` calls its parameter `g`, which holds `k`, and `k` calls a later def, so CPython raises
NameError.
"""
def k() -> int:
    return later()


def g() -> int:
    return 1


def run(g) -> int:
    return g()


fs = [k]
r = run(fs[0])


def later() -> int:
    return 1
