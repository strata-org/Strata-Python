# As f36, inside a root function.
def g(c: bool, c2: bool) -> None:
    d = {"k": 1}
    f = {"k": 2}
    if c:
        pairs = d.items()
    else:
        d["k"] = "s"
        pairs = [("k", 0)]
    t = d if c2 else f
    t["k"] = "s"
    for p in pairs:
        out = p[1]


g(True, True)
