# CPython folds +-1 into a constant, whose identity it leaves undefined.
def f(y: int) -> bool:
    return y is +-1


def g(y: int) -> bool:
    return y is not -(-(2))
