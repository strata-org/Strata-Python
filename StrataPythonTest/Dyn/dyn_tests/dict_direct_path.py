# Dict lookups of built-in keys: 1 and 2**61 have the same hash, so a lookup of either compares
# both keys, also after a deletion; 0.0 and -0.0 are equal keys, and a write keeps the key that
# the dict holds.
d = {1: "a", 2**61: "b", 3: "c"}
del d[3]
print(d[1], d[2**61], 1 in d, 2**61 in d, 5 in d)
d[2**61] = "B"
print(len(d), d[2**61], list(d.items()))
del d[1]
print(1 in d, d.get(2**61), d.get(1, "none"))
z = {0.0: "zero"}
print(z[-0.0], -0.0 in z)
z[-0.0] = "neg"
print(list(z.items()))
s = {"x": 1, "y": 2}
del s["x"]
s["x"] = 3
print(list(s.items()), s["y"])
