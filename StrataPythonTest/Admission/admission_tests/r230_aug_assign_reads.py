# An augmented assignment reads its target before it writes it: `n.bit_length += 1` reads
# n.bit_length, as `n.bit_length + 1` does, which the list of builtins doesn't hold. CPython
# raises TypeError.
def f(n: int) -> None:
    n.bit_length += 1


f(5)
