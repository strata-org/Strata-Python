r = "outer"
n = 99
ps = [("a", [1, 2]), ("b", [3])]
d = {r + str(n): n for r, ns in ps for n in ns}
print(d)
print(r, n)
