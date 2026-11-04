"""`fstring-format`: a conversion (`!r`) or a format spec (`:>5`) in an f-string.

CPython calls `repr` or `format` on the value; either can raise.
"""


def show(x: int) -> str:
    return f"{x!r} {x:>5}"
