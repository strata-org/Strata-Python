# iter(f, sentinel) is a form that PyLate v0 doesn't model, so no rule is checked.
def f():
    return 1


it = iter(f, 1)
