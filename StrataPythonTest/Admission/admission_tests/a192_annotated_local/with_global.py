# As in without_global, with a module-level x: f's read of x is still its own unbound local, not
# the module's x, so f() raises UnboundLocalError.
x = 1


def f() -> int:
    x: int
    return x


f()
