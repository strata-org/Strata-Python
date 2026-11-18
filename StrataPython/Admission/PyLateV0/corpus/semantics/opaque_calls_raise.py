# Calls the analysis doesn't model may raise: a real but unmodelled builtin method, and
# object.__init__ through super() with arguments. CPython raises TypeError at both calls,
# and bits catches its error.
class A:
    def __init__(self, x: int) -> None:
        super().__init__(x)


def bits(n: int) -> int:
    try:
        return n.bit_length(1)
    except TypeError:
        return -1


def make() -> A:
    return A(1)
