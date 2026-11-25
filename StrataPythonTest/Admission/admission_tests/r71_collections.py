# No slices (COLL-1), and no ** in a dict display (COLL-2).
xs = [1, 2, 3]
ys = xs[1:2]
d = {"a": 1}
e = {**d, "b": 2}
