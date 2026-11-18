# Converting an int that isn't a known literal may raise ValueError, and hashing an int or a list
# may raise TypeError, but neither raise is certain, so no unchecked reason comes from the run.
def f(x) -> int:
    s = {x}
    return len(s)


xs = [1, 2]
n = len(xs)
v = f"{n}"
w = str(n)
r = f(n if n > 1 else xs)
