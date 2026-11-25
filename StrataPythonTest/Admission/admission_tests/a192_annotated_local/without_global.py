# x: int without a value makes x a local of f in CPython 3.12, so f() raises UnboundLocalError.
def f() -> int:
    x: int
    return x


f()
