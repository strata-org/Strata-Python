# Three clauses and a three-name target, with filters in each clause.
def f():
    rows = [("a", 1, ["x", "y"]), ("b", 2, []), ("c", 3, ["z"])]
    d = {k + n + str(i): j for k, i, ns in rows if i != 2 for n in ns if n != "y" for j in range(i)}
    print(d)

f()
