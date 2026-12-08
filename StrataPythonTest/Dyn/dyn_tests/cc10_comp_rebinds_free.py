# A comprehension rebinds a free variable that a lambda in it captures.
def outer():
    x = 0
    def f():
        before = x
        fs = [lambda: x for x in range(3)]
        return before, x, fs[0]()
    r = f()
    return r, x
print(outer())
