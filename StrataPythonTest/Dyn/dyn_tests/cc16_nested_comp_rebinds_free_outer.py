# An inner comprehension rebinds a free variable, and the outer comprehension binds no name.
def outer():
    x = 7
    def g():
        r = [[lambda: x for x in range(2)] for _ in range(1)]
        return x, r[0][0]()
    return g(), x
print(outer())
