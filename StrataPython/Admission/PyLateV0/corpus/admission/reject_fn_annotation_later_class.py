"""`use-before-def`: a def's annotation names a later class.

CPython evaluates a def's annotations when the def runs, and raises NameError.
"""
def f(x: Foo) -> int:
    return 1


class Foo:
    pass


y = 1
