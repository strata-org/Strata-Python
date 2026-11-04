"""`duplicate-def`: a name assigned before its def.

CPython calls the def, which raises ValueError. The analysis keeps the assigned value.
"""
def g() -> int:
    return 1


f = g


def f() -> int:
    raise ValueError("boom")


x = f()
