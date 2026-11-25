# PyLate v0 doesn't analyse a module that uses frozenset at run time, so it gets only its verdict.
S = frozenset()
r = S is None
