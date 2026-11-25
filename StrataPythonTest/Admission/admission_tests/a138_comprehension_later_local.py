# A local read in a list comprehension, which CPython 3.12 inlines, before the function binds it
# raises UnboundLocalError, and PyLate v0 raises the same class: admitted.
def f() -> int:
    try:
        r = [y for _ in [0]]
    except UnboundLocalError:
        return 1
    except NameError:
        return 2
    y = 1
    return 0

print(f())
