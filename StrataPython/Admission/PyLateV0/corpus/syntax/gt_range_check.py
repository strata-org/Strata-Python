"""A chained comparison whose middle operand is a name: evaluating it twice gives the
same result.
"""
def inside(i: int, n: int) -> bool:
    return 0 <= i < n


b = inside(1, 3)
