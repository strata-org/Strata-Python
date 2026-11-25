# A pair of d.items() is made when an iteration of the view gives it, from what the dict holds then:
# after a write into the dict, the loop's pairs hold the str.
d = {"a": 1}
pairs = d.items()
d["a"] = "s"
for p in pairs:
    out = p[1]
