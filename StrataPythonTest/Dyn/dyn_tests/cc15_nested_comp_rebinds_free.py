# An inner comprehension rebinds a free variable that a lambda in it captures.
def outer():
    x = 0
    def f():
        before = x
        fss = [[lambda: x for x in range(3)] for y in range(2)]
        return before, x, fss[0][0]()
    r = f()
    return r, x
print(outer())
