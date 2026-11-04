"""`recursive-call`: recursion through methods, and a cycle of three functions.

`C.again` calls itself through `self`; `C.back` is reached again through `g`; `a`, `b` and `c`
call each other in a cycle. `entry` only reaches the cycle, so it is not recursive itself.
`g` is on the cycle through `C.back` too, but it is not reported: the check doesn't follow the
callee `c.back` to `C.back`, and reporting `C.back` already rejects the program.
"""


class C:
    def again(self, n: int) -> int:
        return self.again(n)

    def back(self, n: int) -> int:
        return g(self, n)


def g(c: C, n: int) -> int:
    return c.back(n)


def a(n: int) -> int:
    return b(n)


def b(n: int) -> int:
    return c(n)


def c(n: int) -> int:
    return a(n)


def entry(n: int) -> int:
    return a(n)
