"""`use-before-def`: the same, in the filter of a comprehension.
"""
def k() -> int:
    return later()


def g() -> int:
    return 1


fs = [k]
total = len([g for g in fs if g()])


def later() -> int:
    return 1
