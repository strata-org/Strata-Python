"""`duplicate-def`: a def's name bound again by a for target.
"""
def f() -> int:
    return 1


def g() -> int:
    return f()


for f in [1]:
    pass

x = g()
