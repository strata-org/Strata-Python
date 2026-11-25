# Starred assignment targets, whose sources a later stage must check are builtin containers.
a, *b = [1, 2, 3]
*c, d = (4, 5)
for e, *f in [[1, 2], [3, 4, 5]]:
    print(a, b, c, d, e, f)
