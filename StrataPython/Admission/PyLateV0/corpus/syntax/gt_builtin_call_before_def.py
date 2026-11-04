"""A modelled builtin's call before a later def that the module reads: the call can't
reach the def.
"""
n = len([1, 2])


def f() -> int:
    return 1


y = f()
