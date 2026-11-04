"""`global-read`: a function that reads a module variable.

CPython reads the variable's current value; the analysis gives a function
body only its parameters.
"""
limit = 10


def capped(n: int) -> int:
    if n > limit:
        return limit
    return n
