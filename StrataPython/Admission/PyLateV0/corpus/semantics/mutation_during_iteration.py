# A dict or set whose keys change while it is iterated raises RuntimeError at the next step:
# a key added in a for loop, an element discarded, and a key added before a manual next().
# Writing a value for a key the dict may already have is not told apart from adding one, so
# update_values is also reported as possibly raising.
def grow(d: dict) -> int:
    for k in d:
        d["b"] = 2
    return 0


def shrink(s: set) -> int:
    for x in s:
        s.discard(x)
    return 0


def update_values(d: dict) -> int:
    for k in d:
        d[k] = 0
    return 0


def manual(d: dict) -> int:
    it = iter(d)
    d["z"] = 1
    next(it)
    return 0


a = grow({"a": 1})
b = shrink({1, 2})
c = update_values({"a": 1})
e = manual({"a": 1})
