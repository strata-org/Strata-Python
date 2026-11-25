ps = [("a", ["x"]), ("b", 5)]
try:
    d = {r + n: 1 for r, ns in ps for n in ns}
    print(d)
except TypeError as e:
    print("TypeError", e)
