# d's "k" cell already holds 2.5 from the branch without pairs, so the write through t, which may be
# d or f, adds nothing to the cell; the pair of d.items() still gets 2.5.
c = "A".lower() == "a"
c2 = "B".lower() == "b"
d = {"k": 1}
f = {"k": 2}
if c:
    pairs = d.items()
else:
    d["k"] = 2.5
    pairs = [("k", 0)]
t = d if c2 else f
t["k"] = 2.5
for p in pairs:
    out = p[1]
