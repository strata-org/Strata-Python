# A stub's body never runs, so PyLate v0 assumes its declared return type: no rule is checked.
def f(x: int) -> int: ...


d = {"a": 1}
r = f(1)
if r is None:
    for k in d:
        d["b"] = 2
