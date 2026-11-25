# A lazy builtin as the inner iterable is made again for each outer element.
def f():
    d = {(a, b, c): 1 for a in [1, 2] for b, c in zip("xy", [a, a])}
    print(d)

f()
