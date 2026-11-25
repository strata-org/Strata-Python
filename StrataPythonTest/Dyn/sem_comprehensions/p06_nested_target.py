ps = [(("a", 1), ["x", "y"]), (("b", 2), ["z"])]
d = {a + n: b for (a, b), ns in ps for n in ns}
print(d)
