# Parameter defaults that aren't constants, so the pass doesn't decide yet whether they are values of
# their annotations: CPython gives the parameter that value when a call omits it.
A = 1


def f(a: str = 1 + 1, b: str = +1, c: str = -True, d: str = A, e: str = len("ab")) -> str:
    return "x"


def g(t: tuple[int, int] = (0, 0)) -> int:
    return 0
