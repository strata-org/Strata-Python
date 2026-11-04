# `-~x == x + 1`, so each round of the analysis's loop fixpoint adds a literal to x. Once x
# has more than `unaryLitBound` literals, the analysis treats x as an open int, and the
# fixpoint ends.
def f(c: bool) -> int:
    x = 0
    while c:
        x = -~x
    return x


r = f(False)
