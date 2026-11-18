# A call that re-enters f leaves PyLate v0 with no summary of f: no rule is checked.
def h(g):
    return "s"


def f(g):
    return g(h)


h(None)
d = {"a": 1}
fs = [f]
try:
    r = fs[0](f)
    for k in d:
        d["b"] = 2
except RecursionError:
    pass
