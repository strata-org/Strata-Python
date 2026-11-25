# Facts at every expression go on no value of a loop invariant's region or of an old region, which
# compute their expressions at the loop's head and in the state at the function's entry.
from pyhard import loop_invariant, OLD


def f(n: int, xs: list, d: dict) -> int:
    i = 0
    loop_invariant(lambda: i * 2 >= 0)
    loop_invariant(lambda: n == OLD(n + 0))
    loop_invariant(lambda: all(OLD(n) <= x + 1 for x in xs))
    loop_invariant(lambda: any(a < b for a, b in d.items()) or isinstance(i, int))
    loop_invariant(lambda: len(OLD(xs)) == len(xs) + 0)
    while i < n:
        i = i + 1
    return i * 2
