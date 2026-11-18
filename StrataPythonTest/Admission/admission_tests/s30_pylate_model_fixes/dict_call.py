# dict(a=2) holds the key "a", so the loop certainly adds a key while it iterates.
d = dict(a=2)
for k in d:
    d["z"] = 1
