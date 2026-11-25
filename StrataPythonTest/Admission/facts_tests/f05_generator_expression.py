# PyLate v0 analyses a generator expression eagerly, so the module gets no facts but its verdict.
xs = [1, 2]
t = list(x + 1 for x in xs)
n = len(xs)
