# zip consumed by a for loop.
n = 0
for a, b in zip([1, 2], [3, 4]):
    n = n + a * b
