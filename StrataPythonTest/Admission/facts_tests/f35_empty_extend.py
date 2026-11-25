# A list extended by an empty iterable stays empty, and so does a set that update gets nothing for:
# next on their iterators gives the default.
xs = [1]
xs.pop()
xs.extend([])
v = next(iter(xs), "d")
s = {1}
s.pop()
s.update()
u = next(iter(s), "d")
