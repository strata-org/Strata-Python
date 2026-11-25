calls = []
def src(r):
    calls.append(r)
    return [r * 2, r * 3]
d = {(r, v): r + v for r in [1, 2] if r > 0 for v in src(r) if v % 2 == 0}
print(d)
print(calls)
