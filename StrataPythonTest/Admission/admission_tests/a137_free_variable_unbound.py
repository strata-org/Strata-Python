# A free variable that its function binds only later raises NameError, and PyLate v0 raises the
# same class: admitted.
def f() -> int:
    def g() -> int:
        return x
    try:
        return g()
    except UnboundLocalError:
        return 1
    except NameError:
        return 2
    x = 5

print(f())
