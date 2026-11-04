"""`chained-assignment`: `a = b = [n]`, whose value is a display.

CPython stores the one list into both targets, so `a is b`; the lowering builds the list once
per target. A constant, or a name that no target binds, is admitted.
"""


def pair(n: int) -> list:
    a = b = [n]
    a.append(1)
    return b
