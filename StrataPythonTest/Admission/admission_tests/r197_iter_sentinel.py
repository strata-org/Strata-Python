# The list admits only iter(iterable), so iter(f, sentinel) is rejected (unmodelled-builtin).
def f():
    return 1


it = iter(f, 1)
