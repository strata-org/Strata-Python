# CPython 3.12's symbol table still visits the annotation of an annotated assignment in a function
# body, so its errors arise there, and its compiler still checks the assignment's target and
# value, and the annotations in a class body.
def f():
    x: (lambda a, a: 0)
    __debug__: dict(__debug__=1)
    y: dict(__debug__=1) = (__debug__ := 1)

    class K:
        k: dict(__debug__=1)
