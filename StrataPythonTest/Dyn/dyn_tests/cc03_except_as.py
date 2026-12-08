# A variable of an except clause's target that a lambda captures: the end of the clause and del
# empty its cell.
def f():
    g = None
    try:
        raise ValueError("v")
    except ValueError as e:
        g = lambda: e
        del e
    try:
        return g()
    except NameError as err:
        return "NameError", str(err)
print(f())
def h():
    try:
        raise ValueError("w")
    except ValueError as e:
        k = lambda: e
        r1 = k()
    try:
        r2 = k()
    except NameError as err:
        r2 = ("NameError", str(err))
    return type(r1).__name__, r2
print(h())
# The end of the clause also empties the cell of a nonlocal target, in a function and in a class
# body.
def outer():
    e = 1
    def f():
        nonlocal e
        try:
            raise ValueError("a")
        except ValueError as e:
            pass
    f()
    try:
        return e
    except NameError as err:
        return type(err).__name__, str(err)
print(outer())
def outer2():
    e = 1
    class C:
        nonlocal e
        try:
            raise ValueError("b")
        except ValueError as e:
            pass
    try:
        return e
    except NameError as err:
        return type(err).__name__, str(err)
print(outer2())
