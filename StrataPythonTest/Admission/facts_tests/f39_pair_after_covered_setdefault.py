# As f36, with setdefault adding a key that the other branch added.
c = len("ab") == 2
c2 = len("abc") == 3
d = {"k": 1}
f = {"k": 2}
if c:
    pairs = d.items()
else:
    d["j"] = "s"
    pairs = [("k", 0)]
t = d if c2 else f
t.setdefault("j", "s")
for p in pairs:
    out = p[1]
