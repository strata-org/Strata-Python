# As f36, with the write through a key that isn't a literal.
c = len("ab") == 2
d = {"k": 1}
if c:
    pairs = d.items()
else:
    d["k"] = "s"
    pairs = [("k", 0)]
k = "A".lower()
d[k] = "s"
for p in pairs:
    out = p[1]
