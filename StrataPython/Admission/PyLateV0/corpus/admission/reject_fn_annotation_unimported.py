"""`unbound-annotation`: a def's annotation names something never bound.

CPython raises NameError when the def runs.
"""
def f(x: Optional[int]) -> int:
    return 1


y = f(None)
