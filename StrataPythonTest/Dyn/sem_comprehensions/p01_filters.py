ps = [("a", ["x", "y"]), ("b", []), ("c", ["z"])]
d = {r + "/" + n: True for r, ns in ps if r != "b" for n in ns if n != "y"}
print(d)
