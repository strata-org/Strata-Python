# Each kind of expression that gets py.hint.tags, a function whose sites join two contexts, and a
# call through a computed callee.
class P:
    def __init__(self, n: int) -> None:
        self.n = n


def h(v):
    return v * 2


def inc(x) -> int:
    return x + 1


p = P(1)
a = p.n
xs = [1, 2]
b = xs[0]
c = a + b
d = -a
e = a < b
f = a in xs
g = p is None
j = h([1])
k = h("s")
fs = [inc]
y = fs[0](1)
