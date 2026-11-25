# zip, enumerate, map, filter and reversed where nothing consumes them once.
xs = [3, 1, 2]
ys = [6, 5, 4]
e = zip(xs, ys)
print(list(e), list(e))
f = zip
print(sorted(xs, key=reversed))
for i, p in enumerate(zip(xs, ys)):
    print(i, p)
print(min(zip(xs, ys), zip(ys, xs)))
print(next(map(str, xs)))
for z in (w := zip(xs, ys)):
    print(z)
