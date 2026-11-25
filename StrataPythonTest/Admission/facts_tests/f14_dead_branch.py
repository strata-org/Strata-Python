# PyLate v0 has no state in the if branch, which CPython never runs either, but the pass can't
# tell that from a branch that PyLate v0 wrongly finds dead: the module gets no facts.
b = 2
if b is None:
    z = -b
r = b + 1
