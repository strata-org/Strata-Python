"""`unmodelled-builtin`: a builtin that the analysis doesn't model.

CPython binds `abs`; the analysis would read it as unbound and report a
`NameError` that cannot happen.
"""


def size(n: int) -> int:
    return abs(n)
