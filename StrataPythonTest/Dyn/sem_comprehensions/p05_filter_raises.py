def check(n):
    if n == "y":
        raise KeyError(n)
    return True
ps = [("a", ["x", "y"]), ("b", ["z"])]
seen = []
def note(n):
    seen.append(n)
    return check(n)
try:
    d = {r + n: 1 for r, ns in ps for n in ns if note(n)}
    print(d)
except KeyError as e:
    print("KeyError", e, seen)
