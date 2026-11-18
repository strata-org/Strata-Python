# Literal[-1] holds the int -1, so d[x] adds a key to d while the loop iterates d: CPython raises
# RuntimeError, and mutation-during-iteration must not be checked.
from typing import Literal


def f(x: Literal[-1]) -> None:
    d = {1: 1, 2: 2}
    for k in d:
        d[x] = k
