# As f36, with the write made by update.
c = len("ab") == 2
c2 = len("abc") == 3
d = {"k": 1}
f = {"k": 2}
if c:
    pairs = d.items()
else:
    d["k"] = "s"
    pairs = [("k", 0)]
t = d if c2 else f
t.update({"k": "s"})
for p in pairs:
    out = p[1]
