# CPython succeeds where PyLate v0 has only a raising path: a store to an attribute of a class
# object, and iter(callable, sentinel). Each files unmodelled-success, which no later stage checks.
class K:
    def __init__(self):
        self.x = 0


def f(k):
    k.x = 1


def one():
    return 1


f(K())
f(K)
it = iter(one, 1)
