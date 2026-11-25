# zip, enumerate and reversed where something consumes each one once: a for loop, a comprehension,
# or an eager builtin.
def second(p: tuple[int, int]) -> int:
    return p[1]


xs = [3, 1, 2]
ys = [6, 5, 4]
for i, x in enumerate(xs):
    print(i, x)
for a, b in zip(xs, ys):
    print(a + b)
pairs = sorted(zip(xs, ys), key=second)
total = sum(reversed(xs), 0)
kept = [v for v in reversed(xs)]
back = list(reversed(xs))
table = dict(zip(xs, ys))
top = max(zip(xs, ys))
print(pairs, total, kept, back, table, top, any(enumerate(xs)))
