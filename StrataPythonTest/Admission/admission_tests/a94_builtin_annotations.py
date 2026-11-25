# Builtins that appear only in annotations, which the analysis reads as any value.
class C:
    pass


def f(x: map) -> int:
    n = 0
    for v in x:
        n = n + 1
    return n


def g(x: frozenset[int], k: type[C], z: zip) -> int:
    return len(x)
