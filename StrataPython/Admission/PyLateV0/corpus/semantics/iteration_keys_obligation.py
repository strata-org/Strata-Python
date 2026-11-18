# An iterator over a dict made outside a for loop or a comprehension: the analysis checks
# its keys only in for loops, comprehensions and next(), so each of these files the
# "iteration-keys" obligation. CPython raises RuntimeError in both functions.
def membership(d: dict) -> bool:
    it = iter(d)
    d["z"] = 1
    return "q" in it


def drained(d: dict) -> list:
    g = (k for k in d)
    d["z"] = 1
    return list(g)
