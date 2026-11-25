# The first list that mk makes is still in use while the second call to mk runs, and it keeps
# its own contents: p[0] is an int, and xs[0][0] is an int or a str (a list's elements share
# one cell), never only a str.
def mk(v):
    return [v]


def first(p, q):
    return p[0]


xs = [mk(1), mk("s")]
a = xs[0][0]
r = first(mk(1), mk("s"))
