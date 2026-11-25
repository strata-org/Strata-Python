# global and nonlocal (BIND-1), assignment expressions (BIND-2), and lambdas with parameters
# other than plain ones (BIND-3).
g = 0


def set_g() -> None:
    global g
    g = 1


def outer() -> int:
    n = 0

    def inc() -> None:
        nonlocal n
        n = 1

    inc()
    return n


if (k := 3) > 2:
    pass

a = lambda x=1: x
b = lambda *xs: xs
c = lambda **kw: kw
d = lambda x, *, y: x
e = lambda x, /: x
