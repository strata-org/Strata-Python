# A comprehension in which a lambda captures a free variable that the comprehension rebinds:
# rejected, though CPython and the translation agree on this one.
def outer(x):
    def f():
        return x, [lambda: x for x in (1,)][0]()
    return f()

print(outer(5))
