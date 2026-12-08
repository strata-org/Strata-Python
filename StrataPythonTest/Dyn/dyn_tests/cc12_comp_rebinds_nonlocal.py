# A comprehension rebinds a nonlocal variable that a lambda in it captures.
def outer():
    x = 0
    def f():
        nonlocal x
        fs = [lambda: x for x in range(3)]
        x = 100
        return fs[0]()
    r = f()
    return r, x
print(outer())
