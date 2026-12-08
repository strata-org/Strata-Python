# A comprehension in a class body rebinds a free variable that the body also reads. Nothing calls
# outer: CPython 3.12 crashes when it runs.
def outer():
    x = 0
    class C:
        y = x
        fs = [lambda: x for x in range(3)]
    return C.fs[0]()
