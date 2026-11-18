# A root function's parameters are materialized as exactly their declared classes, so the
# analysis files the "param-exact-class" obligation: g(B()) returns 2 in CPython, and
# make(B(1)) builds a B. flag files none: bool can't be subclassed.
class A:
    def __init__(self, x: int) -> None:
        self.x = x

    def m(self) -> int:
        return 1


class B(A):
    def m(self) -> int:
        return 2


def g(a: A) -> int:
    return a.m()


def make(a: A) -> A:
    c = a.__class__
    return c(-1)


def flag(b: bool) -> bool:
    return not b
