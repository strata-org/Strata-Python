ps = [("a", 2), ("b", 0), ("c", 1)]
d = {k + str(i): i for k, c in ps for i in range(c)}
print(d)
