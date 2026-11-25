# A dict comprehension's target is a name or a flat tuple of two or more names, and the names of
# all its targets are distinct (CMPR-1).
xs = [(1, (2, 3))]


class O:
    def __init__(self) -> None:
        self.a = 0


o = O()
d = {0: 0}
a = {x: y for x, *y in xs}
b = {x: z for x, (y, z) in xs}
c = {x: y for [x, y] in xs}
e = {0: 1 for o.a in [1]}
f = {0: 1 for d[0] in [1]}
g = {x: 1 for (x,) in [(1,)]}
h = {x: 1 for x, x in xs}
i = {x: 1 for x in [1] for x in [2]}
j = {x: y for x, y in xs for y, z in [(1, 2)]}
