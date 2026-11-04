"""`del-def`: `del` of a function's name.

CPython unbinds the name, so a later call raises `NameError`; the analysis
keeps the function bound.
"""


def f() -> int:
    return 1


del f
