# Function-body annotations that read names of another program module: one that it binds twice,
# one that it binds only under an if, also through a string and an alias's string, and a declared
# name that nothing binds.
from typing import Optional

import prog2
from prog2 import Twice

W = Optional["prog2.Cond"]

X: int


def f() -> int:
    b: Twice = 0
    c: X = 0
    d: prog2.Cond = 0
    e: "prog2.Cond" = 0
    w: W = None
    print(w)
    return b + c + d + e
