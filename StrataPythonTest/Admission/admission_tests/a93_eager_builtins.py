# Eager builtins and frozenset, called and used as values.
xs = [3, 1, 2]
print(sorted(xs), sum(xs), min(xs), max(1, 2), any(xs), all(xs), frozenset(xs))
lowest = sorted
print(lowest(xs))
