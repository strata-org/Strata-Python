"""`duplicate-def`: a def's name bound again by an annotated assignment.
"""
def f() -> int:
    return 1


def g() -> int:
    return f()


f: int = 2
x = g()
