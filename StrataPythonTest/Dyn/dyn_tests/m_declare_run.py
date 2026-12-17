# Annotations in function bodies, run: CPython never evaluates them, so an annotation that names
# an undefined variable runs too.  Each function stores through an annotated target (a local, a
# captured variable, an attribute, an item, a slice and a global), and the results are printed.
class Box:
    pass


g = 0


def locals_():
    n: int = 1
    n: int = n + 1
    return n


def captured():
    c: int = 7

    def bump():
        nonlocal c
        (c): int = c + 1
        return c

    return bump(), c


def attrs():
    b = Box()
    b.x: int = 2
    return b.x


def items():
    d = {}
    d["k"]: int = 3
    a = [0, 0, 0]
    a[0:1]: list = [4]
    return d["k"], a


def globals_():
    global g
    (g): int = 5
    return g


def never_evaluated():
    x: undefined_name = 6
    return x


print(locals_(), captured(), attrs(), items(), globals_(), never_evaluated())
