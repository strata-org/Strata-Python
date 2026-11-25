# Two obligations that start at one line and column, xs[i - 1] and xs[i - 1][i], have two sites,
# and so do the two subscripts of one sum.
xs = [[1, 2]]
i = len(xs)
v = xs[i - 1][i]
ys = [1, 2]
j = len(ys)
w = ys[j - 2] + ys[j - 1]
print(v, w)
