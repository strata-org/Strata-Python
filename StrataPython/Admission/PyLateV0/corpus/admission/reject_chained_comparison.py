"""`chained-comparison`: `a < len(xs) < c`, whose middle operand is a call.

CPython evaluates `len(xs)` once; the lowering, `a < len(xs) and len(xs) < c`, evaluates it
twice. A name or a constant in the middle is admitted: evaluating it twice gives the same value.
"""


def between(a: int, xs: list, c: int) -> bool:
    return a < len(xs) < c
