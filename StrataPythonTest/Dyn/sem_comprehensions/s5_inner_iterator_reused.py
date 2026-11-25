# The second iterable is evaluated once per outer element; an iterator is used up after the first.
def f():
    it = iter([10, 20])
    d = {(a, b): 1 for a in [1, 2] for b in it}
    print(d)

f()
