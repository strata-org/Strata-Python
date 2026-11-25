ps = [("a", ["x"]), ("b", "c", ["y"])]
try:
    d = {r + n: 1 for r, ns in ps for n in ns}
    print(d)
except ValueError as e:
    print("ValueError", e)
