log = []
def f(t):
    log.append(t)
    return t
d = {f("k" + a + b): f("v" + a + b) for a, bs in [("1", ["x"]), ("2", ["y", "z"])] for b in bs}
print(d)
print(log)
