# A list as a dict key raises TypeError, so the handler's loop runs and certainly adds a key.
def put(l, v):
    l[0] = v


put([1], "s")
d = {"a": 1}
try:
    l = {}
    l[[1]] = 3
except TypeError:
    for k in d:
        d["b"] = 2
