"""`nonliteral-default`: a default that is not a constant.

CPython evaluates the default once, when the `def` runs, and shares it
between calls.
"""


def append(x: int, acc: list = []) -> list:
    acc.append(x)
    return acc
