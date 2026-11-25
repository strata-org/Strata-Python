ps = [("a", [1, 2]), ("b", [3]), ("a", [4])]
d = {r: n for r, ns in ps for n in ns}
print(d)
print(list(d.keys()))
