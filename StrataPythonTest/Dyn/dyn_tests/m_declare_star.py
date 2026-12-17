# Without a value, CPython's compiler loads each element of an annotated subscript's key on its
# own, inside nested tuples too, so a starred element is a syntax error ("can't use starred
# expression here"), in a module, a class body or a function.  The scope pass reports the first.
def f(a, b):
    a[1, (*b,)]: int
    a[*b]: int
    return 1


a[*b]: int


class C:
    a[(*b, 1), 2]: int
