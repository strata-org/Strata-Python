# A comprehension's inner for clause rebinds a free variable that a lambda in it captures.
def outer():
    x = 10
    def f():
        before = x
        r = [(lambda: x)() for _ in range(1) for x in [x]]
        return before, type(r[0]).__name__
    return f()
print(outer())
