# PyLate v0 doesn't analyse a module that uses object() at run time, so it gets only its verdict.
S = object()
r = S is None
