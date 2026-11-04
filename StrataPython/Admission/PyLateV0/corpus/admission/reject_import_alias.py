"""`import-alias`: `from typing import Optional as Opt`.

The analysis knows the typing names by their own names only.
"""
from typing import Optional as Opt


def first(x: Opt[int]) -> int:
    if x is None:
        return 0
    return x
