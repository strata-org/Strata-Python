# A list or set comprehension has one for clause over a name, and a dict comprehension's targets
# are names or flat tuples of distinct names (CMPR-1). A generator expression is only the sole
# argument of an eager builtin (CMPR-4).
xs = [1, 2]
pairs = [(a, b) for a in xs for b in xs]
sums = [a + b for (a, b) in [(1, 2)]]
g = (x for x in xs)
h = sorted((x for x in xs), key=abs)
k = len(x for x in xs)


class J:
    def join(self, g) -> int:
        return 0


j = J().join(x for x in xs)
ys = {a for a in xs for b in xs}
zs = {k: v for (k, v) in [(1, 2)]}
