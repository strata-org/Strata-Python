# Each loop adds to the list it runs over, so x and t are later the str "s" or the float 0.5.
xs = [1]
n = 0
for x in xs:
    y = x * 2
    if n < 2:
        xs.append("s")
    n = n + 1
ys = [1]
m = 0
for t in ys:
    u = t * 2
    if m == 0:
        ys.extend(["s"])
    if m == 1:
        ys.insert(5, 0.5)
    m = m + 1
