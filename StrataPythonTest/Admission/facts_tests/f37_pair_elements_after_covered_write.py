# As f36, with the pair's elements read by a loop over it.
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
    for x in p:
        out = [x][0]
