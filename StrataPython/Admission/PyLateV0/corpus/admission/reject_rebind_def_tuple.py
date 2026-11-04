"""`duplicate-def`: a def's name bound again by a tuple target.
"""
def f() -> int:
    return 1


def g() -> int:
    return f()


f, h = 2, 3
x = g()
