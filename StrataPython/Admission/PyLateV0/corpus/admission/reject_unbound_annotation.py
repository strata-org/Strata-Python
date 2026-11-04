"""`unbound-annotation`: a module-level annotation that names a later class.

CPython evaluates the annotation when the statement runs and raises
`NameError`; the analysis doesn't evaluate it.
"""
p: Point = None


class Point:
    pass
