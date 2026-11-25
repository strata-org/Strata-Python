# A pair copied out of d.items() keeps the values that it had when it was copied: after the dict is
# cleared and refilled, the copied pair still holds the int.
d = {"a": 1}
ps = list(d.items())
d.clear()
d["b"] = "s"
for k, v in ps:
    w = v * 2
