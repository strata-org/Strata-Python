"""`use-before-def`: module-level code that reads a later `def` or `class`.

CPython raises `NameError`: a `def` binds its name only when it runs. The
analysis binds every `def` from the start. Both cases below are rejected: a
direct read, and a call to a function that reads the later name.
"""


def start() -> int:
    return helper()


handle = helper
result = start()


def helper() -> int:
    return 1
